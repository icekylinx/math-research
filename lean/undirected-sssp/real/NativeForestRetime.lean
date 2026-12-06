import NativeMemoryForestData
import NativeRetimePayment

/-! Transport a named old forest through a shape-preserving scale pass.
The actual DFS emission, role bucket order and every source-cache index
are unchanged.  This pass precedes both address adjustments. -/

noncomputable section
namespace UndirectedSSSP.NativeForestRetime
open NativeCappedForest (ClockTree)
open NativeMemoryJobs (Forest)
open NativeMarkedFiberJobs (Anchors marks slots location)
open NativeOldFibers (leaves atRoot emitted fiber buckets)
open NativeRetimePayment (Fits forward backward)
open NativeRoles (Address)
open NativeCopiedRows (Copy)
open OrderedCuts (Location rank original)
open MarkTree (Site)
variable {n : Nat} {old fresh : Nat→ClockTree}

theorem leaves_at {x y : ClockTree} (fit : Fits x y) :
    leaves y=(leaves x).map (forward fit) := by
  induction fit with
  | leaf b => rfl
  | join _ _ _ _ il ir =>
    simp only [leaves,il,ir,List.map_append,List.map_map,Function.comp_def,forward]

def names (fit : ∀i,Fits (old i) (fresh i)) (A : Anchors n old) : Anchors n fresh :=
  fun i u => A i (backward (fit i) u)

def move (fit : ∀i,Fits (old i) (fresh i)) (x : Location old) : Location fresh :=
  ⟨x.tree,forward (fit x.tree) x.site⟩

theorem numbered (fit : ∀i,Fits (old i) (fresh i)) (x : Location old) :
    original (move fit x)=original x := by
  exact congrArg (Prod.mk x.tree) (NativeRetimePayment.ordinal (fit x.tree) x.site)

theorem rooted (fit : ∀i,Fits (old i) (fresh i)) (A : Anchors n old) (i : Nat) :
    atRoot (marks (names fit A)) i=
      (atRoot (marks A) i).map (fun e => (e.1,move fit e.2)) := by
  rw [atRoot,leaves_at (fit i),List.flatMap_map,atRoot,List.map_flatMap]
  congr 1
  funext u
  simp only [marks,names,Function.comp_def,NativeRetimePayment.inverse,List.map_map,move]

theorem stream (fit : ∀i,Fits (old i) (fresh i)) (A : Anchors n old) (count : Nat) :
    emitted count (marks (names fit A))=
      (emitted count (marks A)).map (fun e => (e.1,move fit e.2)) := by
  simp only [emitted,List.map_flatMap]
  congr 1
  funext i
  exact rooted fit A i

theorem bucket_at (fit : ∀i,Fits (old i) (fresh i)) (A : Anchors n old) (count : Nat) (i : Fin (8*n)) :
    (buckets count (marks (names fit A))).get i=
      ((buckets count (marks A)).get i).map (move fit) := by
  have read {ts : Nat→ClockTree} (B : Anchors n ts) :
      ((buckets count (marks B)).get i).toList=
        ((emitted count (marks B)).filter fun e => decide (e.1.index=i)).map Prod.snd := by
    have atIndex : (buckets count (marks B)).get i=
        (((BusinessIndex.bucketed (fun e : NativeOldFibers.Entry n ts => some e.1.index)
          (emitted count (marks B))).get i).map Prod.snd).toArray := Vector.getElem_map ..
    rw [atIndex,List.toList_toArray,BusinessIndex.bucketed_at]
    simp
  apply Array.toList_inj.mp
  rw [Array.toList_map,read,read,stream]
  simp only [List.filter_map,List.map_map,Function.comp_def]

theorem bucket (fit : ∀i,Fits (old i) (fresh i)) (A : Anchors n old) (count : Nat) (a : Address n) :
    fiber count (marks (names fit A)) a=(fiber count (marks A) a).map (move fit) := by
  exact bucket_at fit A count a.index

theorem bucket_size (fit : ∀i,Fits (old i) (fresh i)) (A : Anchors n old) (count : Nat) (a : Address n) :
    (fiber count (marks (names fit A)) a).size=(fiber count (marks A) a).size := by
  rw [bucket,Array.size_map]

theorem capacity (fit : ∀i,Fits (old i) (fresh i)) (A : Anchors n old) (count : Nat) :
    slots count (names fit A)=slots count A := by
  have sizes : (buckets count (marks (names fit A))).map Array.size=
      (buckets count (marks A)).map Array.size := by
    ext i
    simp only [Vector.getElem_map]
    have h := congrArg Array.size (bucket_at fit A count ⟨i,by assumption⟩)
    simpa [Vector.get] using h
  unfold slots NativeOldFibers.extra
  rw [←Vector.toList_map,←Vector.toList_map,sizes]

def copy (fit : ∀i,Fits (old i) (fresh i)) (A : Anchors n old) (count : Nat)
    (a : Copy n (slots count (names fit A))) : Copy n (slots count A) :=
  ⟨a.role,⟨a.slot.val,by rw [←capacity fit A count];exact a.slot.isLt⟩⟩

theorem located (fit : ∀i,Fits (old i) (fresh i)) (A : Anchors n old) (count : Nat)
    (fallback : Location old) (a : Copy n (slots count (names fit A))) :
    location count (names fit A) (move fit fallback) a=
      move fit (location count A fallback (copy fit A count a)) := by
  let xs := fiber count (marks A) (NativeOldRegistration.base a.role)
  change (if h : 0<(fiber count (marks (names fit A)) (NativeOldRegistration.base a.role)).size then
      (fiber count (marks (names fit A)) (NativeOldRegistration.base a.role))[
        min a.slot.val ((fiber count (marks (names fit A)) (NativeOldRegistration.base a.role)).size-1)]'(by omega)
      else move fit fallback)=move fit (if h : 0<xs.size then xs[min a.slot.val (xs.size-1)]'(by omega) else fallback)
  simp only [bucket,Array.size_map]
  split <;> simp_all only [Array.getElem_map,dite_true,dite_false] <;> rfl

variable (D : Forest n) (clocks : Nat→ClockTree) (fit : ∀i,Fits (D.trees i) (clocks i))
  (ordered : ∀i : Fin D.count,OrderedCuts.Hierarchy (clocks i.val))
  (positive : ∀i : Fin D.count,CompleteNativeGrid.PositiveWidths (clocks i.val))

def build : Forest n where
  count := D.count
  trees := clocks
  names := names fit D.names
  fallback := move fit D.fallback
  shapes := ordered
  positive := positive
  sourceLimit := D.sourceLimit
  sourceFactor := D.sourceFactor
  sourceCount := D.sourceCount
  source i u := D.sourceOrdinal i (rank u)
  sourceOrdinal := D.sourceOrdinal
  sourceNumbered := fun _ _ => rfl
  sourceCopies := D.sourceCopies
  sourceCopied := by
    intro a
    have old := D.sourceCopied (copy fit D.names D.count a)
    change D.sourceCopies a.role a.slot.val=_ at old
    rw [old,located]
    exact (D.sourceNumbered _ _).trans (congrArg (D.sourceOrdinal _)
      (NativeRetimePayment.ordinal _ _).symm)
  preorder := D.preorder
  complete := D.complete

theorem slots_kept : slots (build D clocks fit ordered positive).count
    (build D clocks fit ordered positive).names=slots D.count D.names := capacity fit D.names D.count

theorem source_at (i : Nat) (u : Site (D.trees i)) :
    (build D clocks fit ordered positive).source i (forward (fit i) u)=D.source i u := by
  change D.sourceOrdinal i (rank (forward (fit i) u))=D.source i u
  rw [NativeRetimePayment.ordinal,←D.sourceNumbered]

theorem permitted (price : ℝ) (x y : Location D.trees)
    (paid : NativeOldRegistration.test price x y=true) :
    NativeOldRegistration.test price (move fit x) (move fit y)=true := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases same : i=j
  · subst j
    have was : NativeOldRegistration.localTest price x y=true := by
      simpa [NativeOldRegistration.test] using paid
    have now := NativeRetimePayment.paid (fit i) price x y ((NativeOldRegistration.localTest_exact ..).mp was)
    simpa [move,NativeOldRegistration.test] using (NativeOldRegistration.localTest_exact ..).mpr now
  · have before : i<j := by simpa [NativeOldRegistration.test,same] using paid
    simp [move,NativeOldRegistration.test,same,before]

end UndirectedSSSP.NativeForestRetime
