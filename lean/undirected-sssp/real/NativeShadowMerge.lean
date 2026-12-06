import NativeIntegerMerge
import NativeShadowBuckets

/-! Assemble the real provisional atoms and attained shadow links by
integer bucket. All physical role and shadow leaves stay distinct.
The resulting strict classes agree with the actual shadow quotient. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowMerge
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Link Class)
open NativeShadowQuotient (Node)
open NativeShadowBuckets (sources key bucket)
open NativeGateIndex (table)
open NativeShadowSeeds (seed back)
open NativeShadowGeometry (Price)
open Bottleneck (Path)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size
local notation "P" => H+V+V
abbrev Id := Sum (NativeVariableAtoms.Handle q) (NativeShadowBuckets.Row q)

def number : Node q → Fin P := Sum.elim (Fin.castAdd V) (Fin.natAdd (H+V))
def unnumber : Fin P → Node q := Fin.addCases Sum.inl Sum.inr

theorem unnumber_number (x : Node q) : unnumber q (number q x)=x := by
  cases x <;> simp [number,unnumber]

theorem number_unnumber (x : Fin P) : number q (unnumber q x)=x := by
  induction x using Fin.addCases <;> simp [number,unnumber]

def numbering : Node q ≃ Fin P := ⟨number q,unnumber q,unnumber_number q,number_unnumber q⟩

def ends : NativeShadowBuckets.Row q → Node q × Node q
  | .gate r => (.inr r.state,.inl r.shadow)
  | .corridor r => (.inl r.tail,.inl r.head)
  | .inherited r => (.inl r.child,.inl r.parent)

theorem tail_number (r : NativeShadowBuckets.Row q) : number q (ends q r).1=r.tail := by cases r <;> rfl
theorem head_number (r : NativeShadowBuckets.Row q) : number q (ends q r).2=r.head := by cases r <;> rfl

def atom (limit : Nat) (e : Link V (NativeVariableAtoms.Handle q) ℝ≥0) :
    Link P (Id q) (Fin ((table q limit).values.size+1)) :=
  ⟨e.tail.natAdd (H+V),e.head.natAdd (H+V),.inl e.id,0⟩

def shadow (limit : Nat) (r : {row // row∈sources q limit}) :
    Link P (Id q) (Fin ((table q limit).values.size+1)) :=
  ⟨r.val.tail,r.val.head,.inr r.val,bucket q limit r.val r.property⟩

def records (limit : Nat) : List (Link P (Id q) (Fin ((table q limit).values.size+1))) :=
  (NativeVariableAtoms.retained q (seed q limit) (back q limit)).map (atom q limit) ++
    (sources q limit).attach.map (shadow q limit)

def levels (limit : Nat) : Vector Nat ((table q limit).values.size+1) := Vector.ofFn Fin.val

theorem levels_at (limit : Nat) (i : Fin ((table q limit).values.size+1)) : (levels q limit).get i=i.val :=
  Vector.getElem_ofFn _

theorem levels_ascending (limit : Nat) (i j : Fin ((table q limit).values.size+1)) (before : i≤j) :
    (levels q limit).get i≤(levels q limit).get j := by
  rw [levels_at,levels_at]
  exact before

def build (limit : Nat) := NativeIntegerMerge.build (levels q limit) (records q limit)

theorem record_count (limit : Nat) : (records q limit).length≤98*N := by
  have atoms := NativeVariableAtoms.retained_count q (seed q limit) (back q limit)
  have shadows := NativeShadowBuckets.source_count q limit
  simp only [records,List.length_append,List.length_map,List.length_attach]
  omega

theorem emitted_count (limit : Nat) :
    (NativeIntegerMerge.ordered (levels q limit) (records q limit)).length≤98*N := by
  rw [NativeIntegerMerge.count]
  exact record_count q limit

def shadowPairs (limit : Nat) (cut : Price) :=
  ((sources q limit).filter (fun r => decide ((r.price:Price)<cut))).map (ends q)

theorem events_eq (limit : Nat) (cut : Price) : NativeShadowQuotient.events q limit cut=
    NativeShadowQuotient.atomEdges q limit++shadowPairs q limit cut := by
  simp only [NativeShadowQuotient.events,NativeShadowQuotient.gateEdges,NativeShadowQuotient.parentEdges,
    NativeShadowQuotient.corridorEdges,shadowPairs,sources,List.filter_append,List.filter_map,List.map_append,List.map_map,
    Function.comp_def,NativeBucketHierarchy.Source.price,ends]
  rfl

theorem oriented (limit : Nat) (cut : Price) (allow : Nat → Prop) (zero : allow 0)
    (bridge : ∀ r∈sources q limit,allow (key q limit r) ↔ (r.price:Price)<cut) (x y : Node q) :
    (∃ e∈records q limit,allow e.height.val ∧ e.tail=number q x ∧ e.head=number q y) ↔
      (x,y)∈NativeShadowQuotient.events q limit cut := by
  rw [events_eq]
  constructor
  · rintro ⟨e,mem,allowed,left,right⟩
    rcases List.mem_append.mp mem with atomRow | shadowRow
    · obtain ⟨raw,retained,rfl⟩ := List.mem_map.mp atomRow
      have hx : Sum.inr raw.tail=x := (numbering q).injective left
      have hy : Sum.inr raw.head=y := (numbering q).injective right
      exact List.mem_append_left _ (List.mem_map.mpr ⟨raw,retained,Prod.ext hx hy⟩)
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp shadowRow
      have opened := (bridge r.val r.property).mp allowed
      have hx : (ends q r.val).1=x := (numbering q).injective ((tail_number q r.val).trans left)
      have hy : (ends q r.val).2=y := (numbering q).injective ((head_number q r.val).trans right)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨r.val,List.mem_filter.mpr ⟨r.property,decide_eq_true opened⟩,Prod.ext hx hy⟩)
  · intro mem
    rcases List.mem_append.mp mem with atomRow | shadowRow
    · obtain ⟨raw,retained,eq⟩ := List.mem_map.mp atomRow
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨atom q limit raw,List.mem_append_left _ (List.mem_map.mpr ⟨raw,retained,rfl⟩),zero,rfl,rfl⟩
    · obtain ⟨r,atRow,eq⟩ := List.mem_map.mp shadowRow
      obtain ⟨present,cheap⟩ := List.mem_filter.mp atRow
      refine ⟨shadow q limit ⟨r,present⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨r,present⟩,by simp,rfl⟩),
        (bridge r present).mpr (of_decide_eq_true cheap),?_,?_⟩
      · exact (tail_number q r).symm.trans (congrArg (number q) (congrArg Prod.fst eq))
      · exact (head_number q r).symm.trans (congrArg (number q) (congrArg Prod.snd eq))

theorem step (limit : Nat) (cut : Price) (allow : Nat → Prop) (zero : allow 0)
    (bridge : ∀ r∈sources q limit,allow (key q limit r) ↔ (r.price:Price)<cut) (x y : Node q) :
    NativeIntegerMerge.Step (levels q limit) (records q limit) allow (number q x) (number q y) ↔
      NativeShadowQuotient.Arc q limit cut x y := by
  constructor
  · rintro ⟨e,mem,allowed,ends⟩
    rw [levels_at] at allowed
    rcases ends with ⟨l,r⟩|⟨l,r⟩
    · exact .inl ((oriented q limit cut allow zero bridge x y).mp ⟨e,mem,allowed,l,r⟩)
    · exact .inr ((oriented q limit cut allow zero bridge y x).mp ⟨e,mem,allowed,l,r⟩)
  · rintro (forward|reverse)
    · obtain ⟨e,mem,allowed,l,r⟩ := (oriented q limit cut allow zero bridge x y).mpr forward
      exact ⟨e,mem,(levels_at q limit e.height).symm ▸ allowed,.inl ⟨l,r⟩⟩
    · obtain ⟨e,mem,allowed,l,r⟩ := (oriented q limit cut allow zero bridge y x).mpr reverse
      exact ⟨e,mem,(levels_at q limit e.height).symm ▸ allowed,.inr ⟨l,r⟩⟩

private theorem path_equiv {A B : Type*} (e : A ≃ B) (r : A → A → Prop) (s : B → B → Prop)
    (step : ∀ x y,s (e x) (e y) ↔ r x y) (x y : A) : Path s (e x) (e y) ↔ Path r x y := by
  have pull {a b : B} (path : Path s a b) : Path r (e.symm a) (e.symm b) := by
    induction path with
    | nil => exact .nil _
    | cons edge _ ih => exact .cons ((step _ _).mp (by simpa using edge)) ih
  constructor
  · intro path
    simpa using pull path
  · intro path
    induction path with
    | nil => exact .nil _
    | cons edge _ ih => exact .cons ((step _ _).mpr edge) ih

theorem classes (limit : Nat) (cut : Price) (allow : Nat → Prop) (zero : allow 0)
    (down : ∀ {a b},a≤b → allow b → allow a)
    (bridge : ∀ r∈sources q limit,allow (key q limit r) ↔ (r.price:Price)<cut)
    (x y : NativeWideDefining.Vertex q) :
    Class (build q limit) allow (x.natAdd (H+V)) (y.natAdd (H+V)) ↔
      ShadowCompiler.identify (NativeShadowSeeds.input q limit) cut x=
        ShadowCompiler.identify (NativeShadowSeeds.input q limit) cut y := by
  rw [build,NativeIntegerMerge.exact _ _ (levels_ascending q limit) allow down]
  change Path _ (number q (.inr x)) (number q (.inr y)) ↔ _
  exact (path_equiv (numbering q) _ _ (step q limit cut allow zero bridge) (.inr x) (.inr y)).trans
    (NativeShadowQuotient.connected_iff q limit cut x y)

def cutIndex (limit : Nat) (j : Fin (table q limit).values.size) :=
  NativeMergeIndex.cutIndex (build q limit) (NativeMergeHierarchy.build_valid _)
    (fun height => decide (height<j.val+1))

theorem cut_classes (limit : Nat) (j : Fin (table q limit).values.size)
    (x y : NativeWideDefining.Vertex q) :
    NativeMergeIndex.roleClass (cutIndex q limit j) x=NativeMergeIndex.roleClass (cutIndex q limit j) y ↔
      ShadowCompiler.identify (NativeShadowSeeds.input q limit) ((table q limit).value j.val:Price) x=
        ShadowCompiler.identify (NativeShadowSeeds.input q limit) ((table q limit).value j.val:Price) y := by
  have indexed := NativeMergeIndex.cutIndex_same (build q limit) (NativeMergeHierarchy.build_valid _)
    (fun height => decide (height<j.val+1)) (x.natAdd (H+V)) (y.natAdd (H+V))
  have predicate : (fun h : Nat => decide (h<j.val+1)=true)=(fun h => h<j.val+1) :=
    funext (fun _ => decide_eq_true_eq)
  rw [predicate] at indexed
  exact indexed.trans (classes q limit ((table q limit).value j.val) (fun h => h<j.val+1)
    (Nat.zero_lt_succ _) (fun a b => a.trans_lt b) (fun row present => by
      simpa only [WithTop.coe_lt_coe] using NativeShadowBuckets.key_cut q limit row present j) x y)

theorem cut_acyclic (limit : Nat) (j : Fin (table q limit).values.size) :
    NativeMergeHierarchy.Acyclic (NativeCheapSiblingOrder.indexed
      (NativeMergeIndex.shadowRows (cutIndex q limit j) (NativeShadowSeeds.input q limit)
        ((table q limit).value j.val:Price)) false) :=
  NativeMergeIndex.shadowRows_acyclic _ _ (NativeShadowGeometry.geometry q (seed q limit) (back q limit)) _
    (cut_classes q limit j)

def cutOrder (limit : Nat) (j : Fin (table q limit).values.size) :=
  NativeMergeIndex.shadowOrder (cutIndex q limit j) (NativeShadowSeeds.input q limit)
    (NativeShadowGeometry.geometry q (seed q limit) (back q limit)) ((table q limit).value j.val:Price)
    (cut_classes q limit j)

theorem cut_forward (limit : Nat) (j : Fin (table q limit).values.size)
    {i k : Fin (cutIndex q limit j).count}
    (row : NativeCheapSiblingOrder.CheapRow V (cutIndex q limit j).count Price)
    (present : row∈NativeMergeIndex.shadowRows (cutIndex q limit j) (NativeShadowSeeds.input q limit)
      ((table q limit).value j.val:Price))
    (tail : row.tail=(cutOrder q limit j).get i) (head : row.head=(cutOrder q limit j).get k) : i<k :=
  NativeMergeIndex.shadowOrder_forward _ _ (NativeShadowGeometry.geometry q (seed q limit) (back q limit)) _
    (cut_classes q limit j) row present tail head

def rootIndex (limit : Nat) :=
  NativeMergeIndex.cutIndex (build q limit) (NativeMergeHierarchy.build_valid _) (fun _ => true)

theorem root_classes (limit : Nat) (x y : NativeWideDefining.Vertex q) :
    NativeMergeIndex.roleClass (rootIndex q limit) x=NativeMergeIndex.roleClass (rootIndex q limit) y ↔
      ShadowCompiler.identify (NativeShadowSeeds.input q limit) ⊤ x=
        ShadowCompiler.identify (NativeShadowSeeds.input q limit) ⊤ y := by
  have indexed := NativeMergeIndex.cutIndex_same (build q limit) (NativeMergeHierarchy.build_valid _)
    (fun _ => true) (x.natAdd (H+V)) (y.natAdd (H+V))
  exact indexed.trans (classes q limit ⊤ (fun _ => true=true) rfl (fun _ h => h)
    (fun _ _ => by simp) x y)

theorem root_acyclic (limit : Nat) :
    NativeMergeHierarchy.Acyclic (NativeCheapSiblingOrder.indexed
      (NativeMergeIndex.shadowRows (rootIndex q limit) (NativeShadowSeeds.input q limit) (⊤:Price)) false) :=
  NativeMergeIndex.shadowRows_acyclic _ _ (NativeShadowGeometry.geometry q (seed q limit) (back q limit)) _
    (root_classes q limit)

def rootOrder (limit : Nat) := NativeMergeIndex.shadowOrder (rootIndex q limit) (NativeShadowSeeds.input q limit)
  (NativeShadowGeometry.geometry q (seed q limit) (back q limit)) (⊤:Price) (root_classes q limit)

theorem root_forward (limit : Nat) {i k : Fin (rootIndex q limit).count}
    (row : NativeCheapSiblingOrder.CheapRow V (rootIndex q limit).count Price)
    (present : row∈NativeMergeIndex.shadowRows (rootIndex q limit) (NativeShadowSeeds.input q limit) (⊤:Price))
    (tail : row.tail=(rootOrder q limit).get i) (head : row.head=(rootOrder q limit).get k) : i<k :=
  NativeMergeIndex.shadowOrder_forward _ _ (NativeShadowGeometry.geometry q (seed q limit) (back q limit)) _
    (root_classes q limit) row present tail head

end UndirectedSSSP.NativeShadowMerge
