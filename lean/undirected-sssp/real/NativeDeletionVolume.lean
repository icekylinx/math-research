import NativeAtomVolume
import ReferencePivotBlocks

/-! Relate the retained hard-host tree in the execution data to the
weighted postorder marks. A path avoiding all actual pivots stays in
one of the small groups certified by the sealing pass. -/
noncomputable section
namespace UndirectedSSSP.NativeDeletionVolume

open scoped NNReal
open TreeMarks (Forest)
open PostorderMarks (labels roots edge linked flags)
open GlobalCost (branch sealHosts)
open TruncatedPrim (Dart tail head)
open MSTTreeBuilder (Named Good)
open ReferenceDetours (Host)
open Bottleneck (Path)

private theorem seal_erase {A : Type*} (w : A → Nat) (k : Nat) (t : Forest A) :
    (sealHosts w k t).1.map Prod.fst=t := by
  induction t with
  | nil => rfl
  | node v c s ic is =>
    generalize ec : sealHosts w k c = cs at ic ⊢
    generalize es : sealHosts w k s = ss at is ⊢
    obtain ⟨c',a⟩ := cs
    obtain ⟨s',b⟩ := ss
    simp only [sealHosts,ec,es]
    split <;> simp [Forest.map,ic,is]

private theorem branch_erase {A : Type*} (t : Forest (A×Bool)) :
    (branch t).1.map Prod.fst=t.map Prod.fst := by
  induction t with
  | nil => rfl
  | node v c s ic is =>
    obtain ⟨v,b⟩ := v
    generalize ec : branch c=cs at ic ⊢
    generalize es : branch s=ss at is ⊢
    obtain ⟨c',a⟩ := cs
    obtain ⟨s',d⟩ := ss
    simp only [branch,ec,es]
    split <;> simp [Forest.map,ic,is]

private theorem roots_rename {A B : Type*} (f : A → B) (t : Forest A) :
    roots f t=(roots id t).map f := by
  induction t <;> simp_all [roots]

private theorem labels_rename {A B : Type*} (f : A → B) (t : Forest A) :
    labels f t=(labels id t).map f := by
  induction t <;> simp_all [labels]

private theorem edge_rename {A B : Type*} (f : A → B) (t : Forest A) {x y : A} (h : edge id t x y) :
    edge f t (f x) (f y) := by
  induction t with
  | nil => contradiction
  | node v c s ic is =>
    rcases h with link | lc | rs
    · apply Or.inl
      change (f x=f v ∧ f y∈roots f c) ∨ (f y=f v ∧ f x∈roots f c)
      rw [roots_rename]
      rcases link with ⟨xv,yr⟩ | ⟨yv,xr⟩
      · exact .inl ⟨congrArg f xv,List.mem_map_of_mem yr⟩
      · exact .inr ⟨congrArg f yv,List.mem_map_of_mem xr⟩
    · exact .inr (.inl (ic lc))
    · exact .inr (.inr (is rs))

private theorem from_dart {n m : Nat} {W : Type*} {net : TruncatedPrim.Graph n m W}
    {ls : List (Fin m)} {t : Named n m} (good : Good net ls t) (d : Dart m) (mem : d.1∈t.ids) :
    AutomaticMarkedMST.adjacent t (tail net d) (head net d) := by
  induction good with
  | vertex => contradiction
  | join gl gr edge seen atL atR apart il ir =>
    rcases List.mem_cons.mp mem with same | children
    · apply Or.inr; apply Or.inr
      obtain ⟨i,dir⟩ := d
      obtain ⟨j,way⟩ := edge
      obtain rfl := same
      cases dir <;> cases way <;> simp_all [tail,head]
    · rcases List.mem_append.mp children with lc | rc
      · exact .inl (il lc)
      · exact .inr (.inl (ir rc))

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ x,OriginalMarks.selected p x=true → g.stage.hard.get x=true}
set_option quotPrecheck false
variable (out : ReferencePivots.Result g included)
local notation "site" => HostReference.site out.reference.index
local notation "marked" => out.selection.marked
local notation "plain" => ReferencePivots.physicalShape out.reference.index out.tree.tree
local notation "ord" => AutomaticMarkedMST.shape out.tree.tree .nil .nil

theorem erase : (marked).map Prod.fst = plain := by
  rw [out.selection_exact]
  change (branch (sealHosts _ _ _).1).1.map Prod.fst=_
  rw [branch_erase,seal_erase]

private theorem physical_labels : labels Prod.fst (marked) = (labels id ord).map site := by
  have rewritef := PostorderMarks.labels_map id Prod.fst (marked)
  rw [erase] at rewritef
  rw [←show labels id plain=labels Prod.fst (marked) from rewritef]
  rw [ReferencePivots.physicalShape,PostorderMarks.labels_map]
  exact labels_rename site ord

theorem unique : (labels Prod.fst marked).Nodup := by
  rw [physical_labels]
  exact (AutomaticMarkedMST.shape_unique out.tree.valid).map (fun _ _ eq => out.reference.index.unique eq)

theorem present (x : Host out) : site x∈labels Prod.fst marked := by
  rw [physical_labels]
  exact List.mem_map_of_mem (AutomaticMarkedMST.shape_all out.tree x)

theorem clear {x : Host out} (free : ReferenceCorridors.pivotBits out x=false) : site x∉flags marked := by
  intro h
  have real : site x∈out.selection.pivots := by
    rw [out.selection_exact] at h ⊢
    apply (ReferencePivots.node_mem _ _ _).mpr
    exact .inr h
  exact Bool.noConfusion (free.symm.trans ((ReferenceCorridors.pivot_at out x).mpr real))

theorem projected {x y : Host out} (step : ReferencePivotBlocks.Step out x y) :
    edge Prod.fst marked (site x) (site y) ∧ site x∉flags marked ∧ site y∉flags marked := by
  obtain ⟨d,mem,l,r,cx,cy⟩ := step
  refine ⟨?_,clear out cx,clear out cy⟩
  have adj := from_dart out.tree.valid d (ReferenceGateRadii.named out mem)
  have physical := AutomaticMarkedMST.in_shape out.tree.tree .nil .nil _ _ (.inl adj)
  rw [l,r] at physical
  have transported := edge_rename site ord physical
  have raw : edge id plain (site x) (site y) :=
    (PostorderMarks.edge_map id site ord _ _).2 transported
  rw [←erase] at raw
  exact (PostorderMarks.edge_map id Prod.fst marked _ _).1 raw

def Reach (x y : Fin n) := Relation.ReflTransGen (fun a b =>
    edge Prod.fst marked a b ∧ a∉flags marked ∧ b∉flags marked ∧ True ∧ True) x y

theorem reach {x y : Host out} (path : Path (ReferencePivotBlocks.Step out) x y) :
    Reach out (site x) (site y) := by
  induction path with
  | nil => exact .refl
  | cons first _ ih =>
    obtain ⟨e,l,r⟩ := projected out first
    exact ih.head ⟨e,l,r,trivial,trivial⟩

end UndirectedSSSP.NativeDeletionVolume
