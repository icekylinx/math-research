import NativeColdBuild

/-! Materialize parent packets from the actual cold geometry. The
child IDs, selected original names, reserve entries and adjacent route
endpoints all come from the same physical child vector. Shared wrappers
and silent subtrees do not manufacture additional parent packets. -/
noncomputable section
namespace UndirectedSSSP.NativePhysicalPackets
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeColdGeometry (Tree View)
open NativeColdFrontier (Head Child children)
open NativeColdBuild (Packet)
open OriginalOutput (Graph)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def anchor (read : Nat→Option A) (fallback : A) {t : Tree} (h : Head A t) : A :=
  (read h.segment.first).getD fallback

theorem named (read : Nat→Option A) (fallback : A) (reserve : Nat→ℝ) {t : Tree}
    (h : Head A t) {id lo} (valid : NativeColdRegistration.Valid read reserve id lo (h.view (p:=none))) :
    read h.segment.first=some (anchor read fallback h) := by
  have fits := NativeColdRegistration.bounds valid
  have exists_ : (read h.segment.first).isSome := by
    cases h with
    | real b slot row a => exact fits.2.2.2.1
    | clock w pos spare id band l r => exact fits.2.2.2.1
  cases got : read h.segment.first with
  | none => simp [got] at exists_
  | some a => simp [anchor,got]

def packet (read : Nat→Option A) (fallback : A) (spare : Nat→ℝ≥0)
    (paths : ∀a b,Leg G pts a b) {w : ℝ} {t : Tree} (head : Child A w t) (rest : List (Child A w t)) : Packet G pts :=
  let group : Vector (Child A w t) (rest.length+1) := ⟨(head::rest).toArray,by simp⟩
  let anchors := group.map (fun x => anchor read fallback x.head)
  let radius := group.map (fun x => (spare x.head.id:ℝ))
  ⟨rest.length,group.map (fun x => x.head.id),⟨anchors,radius,
    fun i => by rw [show radius.get i=(spare (group.get i).head.id:ℝ) from Vector.getElem_map _ i.isLt];exact NNReal.coe_nonneg _,
    fun e => paths (anchors.get e.castSucc) (anchors.get e.succ)⟩⟩

theorem ids (read : Nat→Option A) (fallback : A) (spare : Nat→ℝ≥0)
    (paths : ∀a b,Leg G pts a b) {w : ℝ} {t : Tree} (head : Child A w t) (rest : List (Child A w t)) :
    (packet read fallback spare paths head rest).ids.toList=(head::rest).map (fun x => x.head.id) := by
  simp [packet]

theorem original (read : Nat→Option A) (fallback : A) (spare : Nat→ℝ≥0)
    (paths : ∀a b,Leg G pts a b) {w : ℝ} {t : Tree} (head : Child A w t) (rest : List (Child A w t))
    (i : Fin (rest.length+1)) :
    (packet read fallback spare paths head rest).paths.anchor.get i=anchor read fallback (head::rest)[i].head :=
  Vector.getElem_map _ i.isLt

def emit (read : Nat→Option A) (fallback : A) (spare : Nat→ℝ≥0) (paths : ∀a b,Leg G pts a b) :
    {p : Option ℝ} → {t : Tree} → View A p t → List (Nat × Packet G pts) → List (Nat × Packet G pts)
  | _,_,.quiet _,tail => tail
  | _,_,.real ..,tail => tail
  | _,_,.share _ _ _ l r,tail => emit read fallback spare paths l (emit read fallback spare paths r tail)
  | _,_,.clock _ _ _ id _ l r,tail =>
    let later := emit read fallback spare paths l (emit read fallback spare paths r tail)
    match children l r with
    | [] => later
    | head::rest => (id,packet read fallback spare paths head rest)::later

theorem suffix (read : Nat→Option A) (fallback : A) (spare : Nat→ℝ≥0) (paths : ∀a b,Leg G pts a b)
    (v : View A p t) (xs ys : List (Nat × Packet G pts)) :
    emit read fallback spare paths v (xs++ys)=emit read fallback spare paths v xs++ys := by
  induction v generalizing xs with
  | quiet | real => rfl
  | share w id band l r il ir => rw [emit,emit,ir,il]
  | clock w pos radius id band l r il ir =>
    simp only [emit]
    cases children l r with
    | nil => rw [ir,il]
    | cons head rest => rw [ir,il,List.cons_append]

end UndirectedSSSP.NativePhysicalPackets
