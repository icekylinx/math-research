import NativeClippedBoundaryCoverage
import NativeMixedItineraryMetric
import NativeOrdinaryBoundaryWork

/-! Select the cheapest registered crossing for each adjacent position
of the rebuilt ordinary clock. Every such pair has a genuine receipt.
Its prefix array supplies the numeric reserve reader and exact packet leg. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryBoundaryMetric
open scoped NNReal
open NativeClockGaps (Anchors)
open NativeCertificateRouter (Quote)
open NativeClippedBoundaryTape (Row)
open NativeClippedBoundaryCoverage (Adjacent)
open NativeMergeHierarchy (Tree)
open OriginalOutput (Graph)
set_option quotPrecheck false
set_option maxHeartbeats 500000

variable {k : Nat} {V J : Type} {G : Graph V ℝ≥0 J} {P : Anchors (Fin k) V}

private def castRoad {x y a b : Fin k} (left : a=x) (right : b=y) (quote : Quote G P a b) : Quote G P x y :=
  ⟨quote.amount,by subst x;subst y;exact quote.realized⟩

private def insert {x y : Fin k} (z : Quote G P x y) : Option (Quote G P x y)→Quote G P x y
  | none => z
  | some old => if z.amount≤old.amount then z else old

private theorem new_le {x y : Fin k} (z : Quote G P x y) (old : Option (Quote G P x y)) :
    (insert z old).amount≤z.amount := by
  cases old with
  | none => rfl
  | some a =>
    simp only [insert]
    split <;> first | exact le_rfl | exact le_of_not_ge (by assumption)

private theorem old_le {x y : Fin k} (z old : Quote G P x y) :
    (insert z (some old)).amount≤old.amount := by
  simp only [insert]
  split <;> first | assumption | exact le_rfl

private def consider (x y : Fin k) (old : Option (Quote G P x y)) (e : Row G P) :=
  if u : e.src=x then if v : e.dst=y then some (insert (castRoad u v e.road) old) else old else old

def select (x y : Fin k) (xs : List (Row G P)) : Option (Quote G P x y) :=
  xs.foldl (consider x y) none

private theorem choice (x y : Fin k) (xs : List (Row G P)) (old : Option (Quote G P x y)) :
    let out := xs.foldl (fun old e => if u : e.src=x then if v : e.dst=y then some (insert (castRoad u v e.road) old)
      else old else old) old
    (∀a,old=some a → ∃b,out=some b ∧ b.amount≤a.amount) ∧
      (∀r∈xs,r.src=x → r.dst=y → ∃b,out=some b ∧ b.amount≤r.road.amount) := by
  induction xs generalizing old with
  | nil => exact ⟨fun a eq => ⟨a,eq,le_rfl⟩,by simp⟩
  | cons r rs ih =>
    let next := if u : r.src=x then if v : r.dst=y then some (insert (castRoad u v r.road) old) else old else old
    have passed := (ih next).1
    refine ⟨?_,?_⟩
    · intro a atA
      subst old
      by_cases u : r.src=x
      · by_cases v : r.dst=y
        · let z := castRoad u v r.road
          have set : next=some (insert z (some a)) := by simp [next,u,v,z]
          obtain ⟨b,result,low⟩ := passed _ set
          exact ⟨b,result,low.trans (old_le z a)⟩
        · exact passed a (by simp [next,u,v])
      · exact passed a (by simp [next,u])
    · intro r' saved u v
      rcases List.mem_cons.mp saved with rfl|rest
      · let z := castRoad u v r'.road
        obtain ⟨b,result,low⟩ := passed (insert z old) (by simp [next,u,v,z])
        exact ⟨b,result,low.trans (new_le z old)⟩
      · exact (ih next).2 r' rest u v

def buckets (xs : List (Row G P)) := BusinessIndex.bucketed (fun r : Row G P => some r.src) xs

theorem chosen (xs : List (Row G P)) (r : Row G P) (saved : r∈xs) :
    ∃z,select r.src r.dst ((buckets xs).get r.src)=some z ∧ z.amount≤r.road.amount := by
  apply (choice r.src r.dst ((buckets xs).get r.src) none).2 r _ rfl rfl
  simp only [buckets,BusinessIndex.bucketed_at,List.mem_filter]
  exact ⟨saved,by simp⟩

theorem funded (xs : List (Row G P)) (x y : Fin k) (found : ∃r∈xs,r.src=x ∧ r.dst=y) :
    (select x y ((buckets xs).get x)).isSome := by
  obtain ⟨r,mem,rfl,rfl⟩ := found
  obtain ⟨z,hit,_⟩ := chosen xs r mem
  rw [hit];rfl

structure Tape (G : Graph V ℝ≥0 J) (P : Anchors (Fin k) V) where
  length : Nat
  names : Vector (Fin k) (length+1)
  pos : Fin k→Fin (length+1)
  inverse : ∀a,names.get (pos a)=a
  located : ∀i,pos (names.get i)=i
  choices : List (Row G P)
  inspected : Vector Nat length
  visits : ∀i : Fin length,inspected.get i=((buckets choices).get (names.get i.castSucc)).length
  fees : Vector ℝ≥0 length
  quotes : ∀i : Fin length,Quote G P (names.get i.castSucc) (names.get i.succ)
  exact : ∀i,(quotes i).amount=fees.get i
  cheapest : ∀i : Fin length,∀r∈choices,r.src=names.get i.castSucc → r.dst=names.get i.succ → fees.get i≤r.road.amount
  sums : NativeMixedItineraryMetric.Table fees

theorem Tape.scan_bound (t : Tape G P) : (∑i,t.inspected.get i)≤t.choices.length := by
  simp_rw [t.visits]
  exact NativeOrdinaryBoundaryWork.visits Row.src t.choices t.names t.pos t.inverse t.located

def Tape.amount (t : Tape G P) (x y : Fin k) := NativeMixedItineraryMetric.amount t.sums (t.pos x) (t.pos y)

theorem Tape.triangle (t : Tape G P) (x y z : Fin k) : t.amount x z≤t.amount x y+t.amount y z :=
  NativeMixedItineraryMetric.triangle _ _ _ _

theorem Tape.adjacent (t : Tape G P) (i : Fin t.length) (r : Row G P) (stored : r∈t.choices)
    (src : r.src=t.names.get i.castSucc) (dst : r.dst=t.names.get i.succ) :
    t.amount r.src r.dst≤r.road.amount := by
  calc
    _ = t.amount (t.names.get i.castSucc) (t.names.get i.succ) := congrArg₂ t.amount src dst
    _ = t.fees.get i := by rw [Tape.amount,t.located,t.located,NativeMixedItineraryMetric.next]
    _ ≤ _ := t.cheapest i r stored src dst

def Tape.road (t : Tape G P) (x y : Fin k) : Quote G P x y := by
  have eq : (Vector.ofFn (fun i => (t.quotes i).amount))=t.fees := by
    apply Vector.ext
    intro i hi
    exact (Vector.getElem_ofFn _).trans (t.exact ⟨i,hi⟩)
  let table : NativeMixedItineraryMetric.Table (Vector.ofFn (fun i => (t.quotes i).amount)) :=
    ⟨t.sums.values,fun i => (by simpa only [eq] using t.sums.step i)⟩
  let path := NativeMixedItineraryMetric.quote t.names t.quotes table (t.pos x) (t.pos y)
  exact castRoad (t.inverse x) (t.inverse y) path

theorem Tape.priced (t : Tape G P) (x y : Fin k) : (t.road x y).amount=t.amount x y := rfl

def install (tree : Tree k Unit ℝ) (full : tree.leaves.Perm (List.finRange k)) (inv : List (Row G P))
    (funds : ∀x y,Adjacent tree.leaves x y → ∃r∈inv,r.src=x ∧ r.dst=y) : Tape G P := by
  let seq := NativeOrdinaryAddresses.emit tree []
  have order : seq=(tree).leaves := by simp [seq,NativeOrdinaryAddresses.emitted]
  have len : seq.length=k := order ▸ (full).length_eq.trans List.length_finRange
  have nonempty : 0<seq.length := order ▸ NativeAtomBlock.nonempty tree
  let n := seq.length-1
  have cap : seq.length=n+1 := by dsimp only [n];omega
  let names := NativeFinishTimeline.array seq cap
  let reverse := NativeOrdinaryAddresses.positions seq
  let position (x : Fin k) : Fin (n+1) := ⟨min ((reverse.get x).getD 0) n,by omega⟩
  have unique : seq.Nodup := order ▸ (full).nodup_iff.mpr (List.nodup_finRange _)
  have named (x : Fin k) : names.get (position x)=x := by
    have hit : x∈seq := order ▸ (full).mem_iff.mpr (List.mem_finRange _)
    obtain ⟨i,atI⟩ := List.mem_iff_get.mp hit
    have read := NativeOrdinaryAddresses.stored unique i
    rw [atI] at read
    have small := i.isLt
    have addr : (position x).val=i.val := by change min ((reverse.get x).getD 0) n=i.val;rw [read];exact min_eq_left (show i.val≤n by omega)
    rw [NativeFinishTimeline.array_get]
    simp only [addr]
    exact atI
  have located (i : Fin (n+1)) : position (names.get i)=i := by
    let j : Fin seq.length := ⟨i.val,by rw [cap];exact i.isLt⟩
    have get : names.get i=seq.get j := NativeFinishTimeline.array_get seq cap i
    have read := NativeOrdinaryAddresses.stored unique j
    rw [←get] at read
    apply Fin.ext
    change min ((reverse.get (names.get i)).getD 0) n=i.val
    rw [read]
    exact min_eq_left (Nat.lt_succ_iff.mp i.isLt)
  let grouped := buckets inv
  let lookup (i : Fin n) := select (names.get i.castSucc) (names.get i.succ) (grouped.get (names.get i.castSucc))
  have picked (i : Fin n) : (lookup i).isSome := by
    have index : i.val<(seq.zip seq.tail).length := by simp [cap]
    have edge : Adjacent seq (names.get i.castSucc) (names.get i.succ) := by
      simpa only [Adjacent,names,NativeFinishTimeline.array_get,List.getElem_zip,List.getElem_tail,Fin.val_castSucc,Fin.val_succ] using
        (List.getElem_mem (l:=seq.zip seq.tail) index)
    exact funded inv _ _ (funds _ _ (order ▸ edge))
  let read (i : Fin n) := NativeOrdinaryBoundaryWork.scan (consider (names.get i.castSucc) (names.get i.succ))
    (grouped.get (names.get i.castSucc)) (none,0)
  have actual (i : Fin n) : read i=(lookup i,(grouped.get (names.get i.castSucc)).length) := by
    simp only [read,NativeOrdinaryBoundaryWork.scanned,Nat.zero_add]
    rfl
  let entry (i : Fin n) : (a : Fin n) × Quote G P (names.get a.castSucc) (names.get a.succ) × Nat :=
    let result := read i
    ⟨i,result.1.get (by rw [show result= _ from actual i];exact picked i),result.2⟩
  let records := Vector.ofFn entry
  have item (i : Fin n) : records.get i=entry i := Vector.getElem_ofFn i.isLt
  have atI (i : Fin n) : (records.get i).1=i := by rw [item]
  let edge (i : Fin n) := castRoad (congrArg (fun j : Fin n => names.get j.castSucc) (atI i))
    (congrArg (fun j : Fin n => names.get j.succ) (atI i)) (records.get i).2.1
  let fees := records.map (fun z => z.2.1.amount)
  let scans := records.map (fun z => z.2.2)
  have visits (i : Fin n) : scans.get i=(grouped.get (names.get i.castSucc)).length := by
    change (records.map (fun z => z.2.2))[i.val]=_
    rw [Vector.getElem_map]
    change (records.get i).2.2=_
    rw [item]
    exact congrArg Prod.snd (actual i)
  have exactPrice (i : Fin n) : (edge i).amount=fees.get i := by
    exact (Vector.getElem_map (xs:=records) (fun z => z.2.1.amount) i.isLt).symm
  refine ⟨n,names,position,named,located,inv,scans,visits,fees,edge,exactPrice,?_,NativeMixedItineraryMetric.build fees⟩
  intro i r saved src dst
  have selected (x y) (c : Row G P) (mem : c∈inv) (hx : c.src=x) (hy : c.dst=y) :
      ∃z,select x y (grouped.get x)=some z ∧ z.amount≤c.road.amount := by
    subst x;subst y;exact chosen inv c mem
  obtain ⟨z,found,low⟩ := selected _ _ r saved src dst
  have result : (read i).1=some z := (congrArg Prod.fst (actual i)).trans found
  rw [←exactPrice]
  change (records.get i).2.1.amount≤_
  rw [item]
  change ((read i).1.get _).amount≤_
  simpa only [result,Option.get_some] using low

variable {n m : Nat} (es : OriginalSSSP.Edges n m) (q : ℝ≥0) (conn : TruncatedPrim.Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (qp : 0<q) (span : NativeOrdinarySpanningHeader.Spans es q)
local notation "tree" => NativeClippedDiscovery.tree es q conn s j C pos qp
local notation "full" => NativeClippedDiscovery.complete es q conn s j C pos qp
local notation "inv" => NativeClippedBoundaryTape.inventory es q conn s j C pos qp
local notation "N" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "net" => NativeOrdinaryWriters.graph (OriginalSSSP.Graph es) (pts).site (NativeSubatomBusinessRows.wires es conn s j)

def build : Tape net pts := install tree full inv (NativeClippedBoundaryCoverage.covers es q conn s j C pos qp span)

end UndirectedSSSP.NativeOrdinaryBoundaryMetric
