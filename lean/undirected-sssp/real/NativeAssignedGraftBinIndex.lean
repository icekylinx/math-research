import NativeGraftRanks
import NativeRetimePayment

/-! Index the old bin ordinal of each numerical leaf of a refined root.
One traversal follows the common outer branching. Within a bin the pass
writes one ordinal per physical leaf. -/
namespace UndirectedSSSP.NativeAssignedGraftBinIndex
open MarkTree (Site)
open OrderedCuts (rank)
open NativeCappedForest (ClockTree cap capSite graft inject)

inductive Division : ClockTree→ClockTree→Prop where
  | bin (b : Bool) (t : ClockTree) : Division (.vertex b) t
  | fork {l r L R : ClockTree} (w h : ℝ) : Division l L→Division r R→Division (.join l w r) (.join L h R)

theorem clipped {t u : ClockTree} (d : Division t u) (w : ℝ) : Division t (cap w u) := by
  induction d with
  | bin => exact .bin _ _
  | fork _ _ _ _ il ir => exact .fork _ _ il ir

theorem grafted (t : ClockTree) (inside : Site t→ClockTree) : Division t (graft t inside) := by
  induction t with
  | vertex => exact .bin _ _
  | join l w r il ir => exact .fork _ _ (clipped (il _) w) (clipped (ir _) w)

theorem aligned {t u v : ClockTree} (d : Division t u) (fit : NativeRetimePayment.Fits u v) : Division t v := by
  induction d generalizing v with
  | bin => exact .bin _ _
  | fork w h _ _ il ir => cases fit with | join _ _ left right => exact .fork _ _ (il left) (ir right)

structure Pass where
  next : Nat
  words : List Nat
  steps : Nat

def fill : ClockTree→Nat→List Nat→List Nat×Nat
  | .vertex _,k,acc => (k::acc,1)
  | .join l _ r,k,acc =>
    let a := fill l k acc
    let b := fill r k a.1
    (b.1,a.2+b.2+1)

def walk : ClockTree→ClockTree→Nat→List Nat→Pass
  | .vertex _,t,k,acc =>
    let block := fill t k acc
    ⟨k+1,block.1,block.2+1⟩
  | .join l _ r,.join L _ R,k,acc =>
    let a := walk l L k acc
    let b := walk r R a.next a.words
    ⟨b.next,b.words,a.steps+b.steps+1⟩
  | .join _ _ _,.vertex _,k,acc => ⟨k+1,k::acc,1⟩

def rows : ClockTree→ClockTree→Nat→List Nat
  | .vertex _,t,k => List.replicate (rank.lpack t) k
  | .join l _ r,.join L _ R,k => rows l L k++rows r R (k+rank.lpack l)
  | .join _ _ _,.vertex _,k => [k]

private theorem copies (t : ClockTree) (k : Nat) (acc : List Nat) :
    (fill t k acc).1=List.replicate (rank.lpack t) k++acc ∧ (fill t k acc).2+1=2*rank.lpack t := by
  induction t generalizing acc with
  | vertex => simp [fill,rank.lpack]
  | join l _ r il ir =>
    let a := fill l k acc
    have left := il acc
    have right := ir a.1
    change (fill r k a.1).1=_ ∧ a.2+(fill r k a.1).2+1+1=_
    constructor
    · rw [right.1,show a.1=_ from left.1,←List.append_assoc,←List.replicate_add,Nat.add_comm (rank.lpack r)]
      rfl
    · change a.2+(fill r k a.1).2+1+1=2*(rank.lpack l+rank.lpack r)
      have one : a.2+1=2*rank.lpack l := left.2
      omega

theorem size (t u : ClockTree) (k : Nat) : (rows t u k).length=rank.lpack u := by
  induction t generalizing u k with
  | vertex => simp [rows]
  | join l w r il ir => cases u <;> simp [rows,rank.lpack,il,ir]

theorem parsed {t u : ClockTree} (d : Division t u) (k : Nat) (acc : List Nat) :
    let p := walk t u k acc
    p.next=k+rank.lpack t ∧ p.words=(rows t u k).reverse++acc ∧ p.steps+1=2*rank.lpack u+rank.lpack t := by
  induction d generalizing k acc with
  | bin b t =>
    have ok := copies t k acc
    dsimp only [walk,rows,rank.lpack]
    simp only [List.reverse_replicate]
    exact ⟨by first | rfl | trivial,ok.1,by omega⟩
  | @fork l r L R w h _ _ il ir =>
    let a := walk l L k acc
    let b := walk r R a.next a.words
    have one : a.next=k+rank.lpack l ∧ a.words=(rows l L k).reverse++acc ∧ a.steps+1=2*rank.lpack L+rank.lpack l := il k acc
    have two : b.next=a.next+rank.lpack r ∧ b.words=(rows r R a.next).reverse++a.words ∧ b.steps+1=2*rank.lpack R+rank.lpack r := ir a.next a.words
    change b.next=k+(rank.lpack l+rank.lpack r) ∧ b.words=_ ∧ a.steps+b.steps+1+1=2*(rank.lpack L+rank.lpack R)+(rank.lpack l+rank.lpack r)
    refine ⟨by omega,?_,by omega⟩
    rw [two.2.1,one.1,one.2.1,rows,List.reverse_append,List.append_assoc]

def table (t u : ClockTree) := ((walk t u 0 []).words.reverse).toArray

theorem stored {t u : ClockTree} (d : Division t u) : table t u=(rows t u 0).toArray := by
  simp [table,(parsed d 0 []).2.1]

theorem work {t u : ClockTree} (d : Division t u) :
    (walk t u 0 []).steps+2*(table t u).size+1=4*rank.lpack u+rank.lpack t := by
  rw [stored d,List.size_toArray,size]
  have paid := (parsed d 0 []).2.2
  omega

theorem capped (t u : ClockTree) (h : ℝ) (k : Nat) : rows t (cap h u) k=rows t u k := by
  induction t generalizing u k with
  | vertex => simp [rows,NativeGraftRanks.cap_count]
  | join l w r il ir => cases u <;> simp only [cap,rows,il,ir]

theorem timed (t : ClockTree) {u v : ClockTree} (fit : NativeRetimePayment.Fits u v) (k : Nat) :
    rows t v k=rows t u k := by
  induction t generalizing u v k with
  | vertex => simp only [rows,NativeRetimePayment.size fit]
  | join l w r il ir => cases fit with
    | leaf => rfl
    | join _ _ left right => simp only [rows,il left,ir right]

theorem injected (t : ClockTree) (inside : Site t→ClockTree) (a : Site t) (z : Site (inside a)) (k : Nat) :
    (rows t (graft t inside) k)[rank (inject inside a z)]?=some (k+rank a) := by
  induction t generalizing k with
  | vertex b =>
    cases a
    change (List.replicate (rank.lpack (inside (.vertex b))) k)[rank z]?=some (k+0)
    simp [OrderedCuts.rank_lt z]
  | join l w r il ir =>
    cases a with
    | left x =>
      let fillL := fun j : Site l => inside (.left j)
      let fillR := fun j : Site r => inside (.right j)
      change (rows l (cap w (graft l fillL)) k++rows r (cap w (graft r fillR)) (k+rank.lpack l))[rank (capSite w (inject fillL x z))]?=_
      have compared : rank (capSite w (inject fillL x z))<(rows l (cap w (graft l fillL)) k).length := by
        rw [size]
        exact OrderedCuts.rank_lt _
      rw [List.getElem?_append_left compared,capped,NativeGraftRanks.cap_rank]
      exact il fillL x z k
    | right x =>
      let fillL := fun j : Site l => inside (.left j)
      let fillR := fun j : Site r => inside (.right j)
      change (rows l (cap w (graft l fillL)) k++rows r (cap w (graft r fillR)) (k+rank.lpack l))[rank.lpack (cap w (graft l fillL))+rank (capSite w (inject fillR x z))]?=some (k+(rank.lpack l+rank x))
      have compared : (rows l (cap w (graft l fillL)) k).length≤rank.lpack (cap w (graft l fillL))+rank (capSite w (inject fillR x z)) := by rw [size];omega
      rw [List.getElem?_append_right compared,size,Nat.add_sub_cancel_left,capped,NativeGraftRanks.cap_rank,ir fillR x z]
      rw [Nat.add_assoc]

end UndirectedSSSP.NativeAssignedGraftBinIndex
