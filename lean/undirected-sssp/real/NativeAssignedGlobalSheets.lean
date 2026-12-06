import NativeAssignedBatchRoads
import NativeRaggedOffsets

/-! One atom join covers all sheet transitions across the entire forest.
The query ID of a transition is its root's prefix offset plus its physical
ordinal. Each root retains its own prefix table and original graph legs. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1700000
namespace UndirectedSSSP.NativeAssignedGlobalSheets
open scoped NNReal
open NativeClockGaps (Anchors)
open NativeCertificateRouter (Quote)
open NativeRetimeMixedService (Sheet stops sheet)
open OriginalOutput (Graph)
variable {A V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors A V} {r : Nat}

def pairs (seed : A) (xs : List (Option A)) : List (A×A) :=
  let names := stops seed xs
  (List.finRange xs.length).map (fun i => (names.get i.castSucc,names.get i.succ))

def lines (seed : A) (pages : Vector (List (Option A)) r) := pages.toList.map (pairs seed)
def requests (seed : A) (pages : Vector (List (Option A)) r) : Vector (A×A) (lines seed pages).flatten.length :=
  ⟨(lines seed pages).flatten.toArray,by simp⟩

variable (seed : A) (pages : Vector (List (Option A)) r)
local notation "all" => lines seed pages
local notation "pool" => requests seed pages
local notation "xs" => fun i : Fin r => pages.get i

theorem located (i : Fin r) (j : Fin (xs i).length) :
    (all).flatten[NativeRaggedOffsets.atRow all i.val+j.val]?=
      some ((stops seed (xs i)).get j.castSucc,(stops seed (xs i)).get j.succ) := by
  apply NativeRaggedOffsets.read (row:=pairs seed (xs i))
  · rw [List.getElem?_eq_getElem (by simpa [lines] using i.isLt)]
    simp [lines,Vector.get]
  · rw [List.getElem?_eq_getElem (by simpa [pairs] using j.isLt)]
    simp [pairs]

/-- Both the start array and the flattened request vector are shared by
all roots. No prefix segment is enumerated by an individual lookup. -/
def number (i : Fin r) (j : Fin (xs i).length) : Fin (all).flatten.length :=
  ⟨NativeRaggedOffsets.atRow all i.val+j.val,(List.getElem?_eq_some_iff.mp (located seed pages i j)).1⟩

theorem at_pair (i : Fin r) (j : Fin (xs i).length) :
    (pool).get (number seed pages i j)=((stops seed (xs i)).get j.castSucc,(stops seed (xs i)).get j.succ) := by
  simpa [requests,number,Vector.get] using (List.getElem?_eq_some_iff.mp (located seed pages i j)).2

def assembly {k : Nat} (names : Vector A (k+1)) (leg : ∀i : Fin k,Quote G pts (names.get i.castSucc) (names.get i.succ)) :
    Sheet G pts :=
  let fees := Vector.ofFn (fun i => (leg i).amount)
  let tape := NativeMixedItineraryMetric.build fees
  ⟨k,names,tape.values,NativeMixedItineraryMetric.quote names leg tape,fun _ _ => rfl⟩

private def castPair {p q : A×A} (same : p=q) (leg : Quote G pts p.1 p.2) : Quote G pts q.1 q.2 := same ▸ leg

private theorem cost_cast {p q : A×A} (same : p=q) (leg : Quote G pts p.1 p.2) : (castPair same leg).amount=leg.amount := by
  cases same
  rfl

variable (batch : {k : Nat}→(ps : Vector (A×A) k)→(i : Fin k)→Quote G pts (ps.get i).1 (ps.get i).2)

private theorem quote_eq {x y : A} {p q : Quote G pts x y} (same : p.amount=q.amount) : p=q := by
  cases p with
  | mk a ha =>
    cases q with
    | mk b hb =>
      change a=b at same
      cases same
      rfl

structure Mounted (G : Graph V ℝ≥0 J) (pts : Anchors A V) (r : Nat) where
  direct : List (NativeRetimeMixedService.Offer G pts)
  sheets : Vector (Sheet G pts) r

variable (extra : List (A×A))
def full : Vector (A×A) (extra.length+(all).flatten.length) :=
  ⟨(extra++(all).flatten).toArray,by simp⟩

private def headID (i : Fin extra.length) : Fin (extra.length+(all).flatten.length) := Fin.castAdd _ i
private def tailID (i : Fin (all).flatten.length) : Fin (extra.length+(all).flatten.length) := Fin.natAdd extra.length i

private theorem saved {B : Type*} {k : Nat} (v : Vector B k) (j : Fin k) :
    v[j.val]?=some (v.get j) := Vector.getElem?_eq_getElem j.isLt

private theorem headAt (i : Fin extra.length) : (full seed pages extra).get (headID seed pages extra i)=extra.get i := by
  let v:=full seed pages extra
  let j:=headID seed pages extra i
  have hit : v[j.val]?=some (extra.get i) := by
    rw [←Vector.getElem?_toArray]
    change (extra++(all).flatten).toArray[i.val]?=some (extra.get i)
    rw [List.getElem?_toArray,List.getElem?_append_left i.isLt,List.getElem?_eq_getElem i.isLt] <;> rfl
  exact Option.some.inj ((saved v j).symm.trans hit)

private theorem tailAt (i : Fin (all).flatten.length) : (full seed pages extra).get (tailID seed pages extra i)=(pool).get i := by
  let v:=full seed pages extra
  let j:=tailID seed pages extra i
  have hit : v[j.val]?=(pool)[i.val]? := by
    simp only [←Vector.getElem?_toArray]
    change (extra++(all).flatten).toArray[extra.length+i.val]?=(all).flatten.toArray[i.val]?
    simp only [List.getElem?_toArray]
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact Option.some.inj ((saved v j).symm.trans (hit.trans (saved pool i)))

def mount : Mounted G pts r :=
  let segments := all
  let offsets := NativeRaggedOffsets.starts segments
  let global := full seed pages extra
  let read := batch global
  let direct := (List.finRange extra.length).map fun i =>
    let k := headID seed pages extra i
    let p := global.get k
    (⟨p.1,p.2,read k⟩ : NativeRetimeMixedService.Offer G pts)
  let sheets := Vector.ofFn fun i : Fin r =>
    let names := stops seed (xs i)
    let first := (offsets[i.val]?).getD 0
    assembly names fun j : Fin (xs i).length =>
      let localID : Fin segments.flatten.length := ⟨first+j.val,(number seed pages i j).isLt⟩
      let k := tailID seed pages extra localID
      castPair ((tailAt seed pages extra localID).trans (at_pair seed pages i j)) (read k)
  ⟨direct,sheets⟩

variable (model : ∀x y,Quote G pts x y)
  (agrees : ∀{k : Nat} (ps : Vector (A×A) k) (i : Fin k),(batch ps i).amount=(model (ps.get i).1 (ps.get i).2).amount)

private theorem at_offer (p : A×A) (a : Quote G pts p.1 p.2) (same : a.amount=(model p.1 p.2).amount) :
    (⟨p.1,p.2,a⟩ : NativeRetimeMixedService.Offer G pts)=⟨p.1,p.2,model p.1 p.2⟩ :=
  congrArg (fun w => (⟨p.1,p.2,w⟩ : NativeRetimeMixedService.Offer G pts)) (quote_eq same)

include agrees in
theorem bought (a b : A) (present : (a,b)∈extra) :
    (⟨a,b,model a b⟩ : NativeRetimeMixedService.Offer G pts)∈(mount seed pages batch extra).direct := by
  obtain ⟨j,within,read⟩ := List.mem_iff_getElem.mp present
  let i : Fin extra.length := ⟨j,within⟩
  let k := headID seed pages extra i
  let bank := full seed pages extra
  have same : bank.get k=(a,b) := (headAt seed pages extra i).trans read
  apply List.mem_map.mpr
  refine ⟨i,List.mem_finRange _,?_⟩
  calc
    _=(⟨(bank.get k).1,(bank.get k).2,model _ _⟩ : NativeRetimeMixedService.Offer G pts) :=
      at_offer model (bank.get k) _ (agrees bank k)
    _=_ := congrArg (fun p : A×A => (⟨p.1,p.2,model p.1 p.2⟩ : NativeRetimeMixedService.Offer G pts)) same

include agrees in
theorem mounted (i : Fin r) :
    ((mount seed pages batch extra).sheets.get i)=sheet seed (xs i) model := by
  let bank := full seed pages extra
  let names := stops seed (xs i)
  let local_ (j : Fin (xs i).length) := number seed pages i j
  let k (j : Fin (xs i).length) := tailID seed pages extra (local_ j)
  have pos (j : Fin (xs i).length) : bank.get (k j)=(names.get j.castSucc,names.get j.succ) :=
    (tailAt seed pages extra (local_ j)).trans (at_pair seed pages i j)
  let pieces (j : Fin (xs i).length) : Quote G pts (names.get j.castSucc) (names.get j.succ) :=
    castPair (pos j) (batch bank (k j))
  have eq : pieces=fun j : Fin (xs i).length => model (names.get j.castSucc) (names.get j.succ) := by
    funext j
    apply quote_eq
    change (castPair (pos j) (batch bank (k j))).amount=_
    rw [cost_cast,agrees,pos]
  have installed : ((mount seed pages batch extra).sheets.get i)=assembly names pieces :=
    Vector.getElem_ofFn _
  rw [installed,eq]
  rfl

theorem direct_count : (mount seed pages batch extra).direct.length=extra.length := by simp [mount]

/-- Number of separate original-graph bid requests, counting repeated
physical pairs and carried empty positions throughout the root vector. -/
theorem population : (all).flatten.length=(pages.toList.map List.length).sum := by
  rw [List.length_flatten]
  simp only [lines,List.map_map,Function.comp_def,pairs,List.length_map,List.length_finRange]

theorem directory : (NativeRaggedOffsets.starts all).size=r+1 := by simp [NativeRaggedOffsets.size,lines]

theorem prefix_work (i : Fin r) :
    let global := full seed pages extra
    let fees := Vector.ofFn fun j : Fin (xs i).length => (batch global (tailID seed pages extra (number seed pages i j))).amount
    (NativeMixedItineraryMetric.run fees).additions=(xs i).length ∧
      (NativeMixedItineraryMetric.run fees).writes=(xs i).length+1 := by
  exact NativeMixedItineraryMetric.work _

end UndirectedSSSP.NativeAssignedGlobalSheets
