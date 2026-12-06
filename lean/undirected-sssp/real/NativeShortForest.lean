import NativeShortProgram

/-! Traverse the positive short-ratio comparison forest. The only
same-layer edges are original parent pointers from the measured old
traversal, where depths strictly decrease. Every positive envelope
reaches an actual paid root. The emitted stream has at most five rows
per original positive-quotient site. -/
noncomputable section
namespace UndirectedSSSP.NativeShortForest
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRadialCompiler (parameters referenceGraph)
open NativeShortProgram (Node price origins Close)
open ReferenceDetours (Host)
open Bottleneck (Path)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
set_option maxHeartbeats 950000
local notation "N" => q.addresses.size
local notation "O" => referenceGraph q
abbrev Edge := Node q × Node q

def oldRows : List (Edge q) :=
  (NativeBoughtForest.trace q).records.filterMap (fun r => r.parent.map (fun p => (.old r.site,.old p.1)))

private theorem old_at {x : Edge q} : x∈oldRows q ↔ ∃r∈(NativeBoughtForest.trace q).records,∃a : Fin N,
    r.parent=some (a,()) ∧ x=(.old r.site,.old a) := by
  constructor
  · intro h
    obtain ⟨r,found,entry⟩ := List.mem_filterMap.mp h
    obtain ⟨⟨a,tag⟩,atA,same⟩ := Option.map_eq_some_iff.mp entry
    cases tag
    exact ⟨r,found,a,atA,same.symm⟩
  · rintro ⟨r,found,a,atA,rfl⟩
    exact List.mem_filterMap.mpr ⟨r,found,by rw [atA]; rfl⟩

def layer {v : Nat} (child : Fin v → Node q) (parent : Fin v → Option (Node q)) : List (Edge q) :=
  (List.finRange v).filterMap (fun x => if 0<price q (child x) then (parent x).map (fun a => (child x,a)) else none)

theorem in_layer {v : Nat} (child : Fin v → Node q) (parent : Fin v → Option (Node q)) (e : Edge q) :
    e∈layer q child parent ↔ ∃x : Fin v,0<price q (child x) ∧ parent x=some e.2 ∧ e.1=child x := by
  constructor
  · intro h
    obtain ⟨x,_,row⟩ := List.mem_filterMap.mp h
    split at row
    · obtain ⟨a,atA,same⟩ := Option.map_eq_some_iff.mp row
      subst e
      exact ⟨x,by assumption,atA,rfl⟩
    · contradiction
  · rintro ⟨x,live,read,atX⟩
    apply List.mem_filterMap.mpr
    exact ⟨x,List.mem_finRange _,by rw [ite_eq_left live,read]; cases e; simp_all⟩

abbrev coarseRows := layer q .coarse (NativeShortProgram.coarseParents q).get
abbrev armRows := layer q .arm (fun x => some ((NativeShortProgram.armParents q).get x))
abbrev fixedRows := layer q .fixed (NativeShortProgram.fixedParents q).get
abbrev wideRows := layer q .wide (fun x => some ((NativeShortProgram.wideParents q).get x))

def rows := oldRows q++coarseRows q++armRows q++fixedRows q++wideRows q
abbrev Step (a b : Node q) := (a,b)∈rows q
abbrev Reaches (a : Node q) := ∃b∈origins q,Path (Step q) a b

private theorem prior {a : Node q} (h : a∈origins q) : Reaches q a := ⟨a,h,.nil _⟩
private theorem next {a b : Node q} (edge : Step q a b) (known : Reaches q b) : Reaches q a := by
  obtain ⟨c,starts,p⟩ := known
  exact ⟨c,starts,.cons edge p⟩
private theorem pos_step {a b : Node q} (close : Close q a b) (h : 0<price q a) : 0<price q b := by
  by_contra! zero
  have le := close.1
  rw [zero.antisymm zero_le,mul_zero] at le
  exact h.not_ge le

theorem old_connected {x : Fin N} (seen : NativeShortProgram.OldKnown q x) : Reaches q (.old x) := by
  obtain ⟨r,logged,atX⟩ := List.mem_map.mp seen
  rw [←atX]
  suffices all : ∀d : Nat,∀a∈(NativeBoughtForest.trace q).records,a.depth=d → Reaches q (.old a.site) from all _ r logged rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a listed depth
    rcases NativeBoughtForest.parent q a listed with ⟨started,_,_⟩|⟨p,was,ptr,level,_,_⟩
    · apply prior
      have present : Node.old (q:=q) a.site∈(NativeBoughtForest.roots q).map .old := List.mem_map.mpr ⟨a.site,started,rfl⟩
      simp only [origins,List.mem_append]
      tauto
    · have row : (Node.old a.site,Node.old p.site)∈oldRows q := (old_at q).mpr ⟨a,listed,p.site,ptr,rfl⟩
      exact next q (a:=.old a.site) (b:=.old p.site) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ row)))) (ih _ (by omega) p was rfl)

theorem coarse_connected (x : Host (O)) (pos : 0<NativeShellLinks.radius q x) : Reaches q (.coarse x) := by
  obtain ⟨a,read,_,paid⟩ := NativeShortProgram.coarse_parent q x pos
  have row : (Node.coarse x,a)∈coarseRows q := (in_layer q _ _ _).mpr ⟨x,pos,read,rfl⟩
  apply next q (a:=.coarse x) (b:=a) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ row))))
  rcases paid with root|⟨v,rfl,past⟩
  · exact prior q root
  · exact old_connected q past

theorem arm_connected (x : Host (O)) (pos : 0<NativeShellLinks.upper q x) : Reaches q (.arm x) := by
  let a := (NativeShortProgram.armParents q).get x
  obtain ⟨close,paid⟩ := NativeShortProgram.arm_parent q x
  have row : (Node.arm x,a)∈armRows q := (in_layer q _ _ _).mpr ⟨x,pos,rfl,rfl⟩
  apply next q (a:=.arm x) (b:=a) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ row)))
  have positive : 0<price q a := pos_step q close pos
  rcases paid with root|⟨v,was⟩
  · exact prior q root
  · change a=.coarse v at was
    rw [was] at positive ⊢
    exact coarse_connected q v positive

theorem fixed_connected (x : Fin N) (pos : 0<NativeShellLinks.stem q x) : Reaches q (.fixed x) := by
  obtain ⟨a,read,_,funded⟩ := NativeShortProgram.fixed_parent q x pos
  have row : (Node.fixed x,a)∈fixedRows q := (in_layer q _ _ _).mpr ⟨x,pos,read,rfl⟩
  exact next q (a:=.fixed x) (b:=a) (List.mem_append_left _ (List.mem_append_right _ row)) (prior q funded)

theorem envelope_connected (x : Fin N) (pos : 0<NativeShellLinks.envelope q x) : Reaches q (.wide x) := by
  let a := (NativeShortProgram.wideParents q).get x
  obtain ⟨close,paid⟩ := NativeShortProgram.wide_parent q x
  have row : (Node.wide x,a)∈wideRows q := (in_layer q _ _ _).mpr ⟨x,pos,rfl,rfl⟩
  apply next q (a:=.wide x) (b:=a) (List.mem_append_right _ row)
  have positive : 0<price q a := pos_step q close pos
  rcases paid with ⟨v,was⟩|⟨v,was⟩
  · change a=.arm v at was
    rw [was] at positive ⊢
    exact arm_connected q v positive
  · change a=.fixed v at was
    rw [was] at positive ⊢
    exact fixed_connected q v positive

theorem short {a b : Node q} (row : Step q a b) : Close q a b := by
  simp only [Step,rows,List.mem_append] at row
  rcases row with (((old|coarse)|arm)|fixed)|wide
  · obtain ⟨r,found,x,ptr,same⟩ := (old_at q).mp old
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    rcases NativeBoughtForest.parent q r found with no|⟨p,_,read,_,low,high⟩
    · rw [no.2.1] at ptr; contradiction
    · obtain rfl : p.site=x := congrArg Prod.fst (Option.some.inj (read.symm.trans ptr))
      have cap (x : ℝ≥0) : 4194304*x≤NativeShortProgram.factor N*x := mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le
      exact ⟨high.trans (cap _),low.trans (cap _)⟩
  · obtain ⟨x,live,slot,rfl⟩ := (in_layer q _ _ _).mp coarse
    obtain ⟨c,real,close,_⟩ := NativeShortProgram.coarse_parent q x live
    have same : c=b := Option.some.inj (real.symm.trans slot)
    exact same ▸ close
  · obtain ⟨x,_,slot,rfl⟩ := (in_layer q _ _ _).mp arm
    have same : (NativeShortProgram.armParents q).get x=b := Option.some.inj slot
    exact same ▸ (NativeShortProgram.arm_parent q x).1
  · obtain ⟨x,live,slot,rfl⟩ := (in_layer q _ _ _).mp fixed
    obtain ⟨c,real,close,_⟩ := NativeShortProgram.fixed_parent q x live
    have same : c=b := Option.some.inj (real.symm.trans slot)
    exact same ▸ close
  · obtain ⟨x,_,slot,rfl⟩ := (in_layer q _ _ _).mp wide
    have same : (NativeShortProgram.wideParents q).get x=b := Option.some.inj slot
    exact same ▸ (NativeShortProgram.wide_parent q x).1

theorem source_connected {a b : Node q} (row : Step q a b) (pos : 0<price q a) : Reaches q a := by
  simp only [Step,rows,List.mem_append] at row
  rcases row with (((old|coarse)|arm)|fixed)|wide
  · obtain ⟨r,found,x,_,same⟩ := (old_at q).mp old
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact old_connected q (List.mem_map.mpr ⟨r,found,rfl⟩)
  · obtain ⟨x,_,_,rfl⟩ := (in_layer q _ _ _).mp coarse
    exact coarse_connected q x pos
  · obtain ⟨x,_,_,rfl⟩ := (in_layer q _ _ _).mp arm
    exact arm_connected q x pos
  · obtain ⟨x,_,_,rfl⟩ := (in_layer q _ _ _).mp fixed
    exact fixed_connected q x pos
  · obtain ⟨x,_,_,rfl⟩ := (in_layer q _ _ _).mp wide
    exact envelope_connected q x pos

private theorem layer_count {v : Nat} (child : Fin v → Node q) (parent : Fin v → Option (Node q)) :
    (layer q child parent).length≤v := (List.length_filterMap_le _ _).trans_eq List.length_finRange

theorem size : (rows q).length≤5*N := by
  have list := (NativeBoughtForest.once q).length_le_card
  change (List.map _ (NativeBoughtForest.trace q).records).length≤_ at list
  rw [List.length_map,Fintype.card_fin] at list
  have old : (oldRows q).length≤N := (List.length_filterMap_le _ _).trans list
  have coarse := (layer_count q Node.coarse (NativeShortProgram.coarseParents q).get).trans (O).reference.index.size_le
  have arm := (layer_count q Node.arm (fun x => some ((NativeShortProgram.armParents q).get x))).trans (O).reference.index.size_le
  have fixed := layer_count q Node.fixed (NativeShortProgram.fixedParents q).get
  have wide := layer_count q Node.wide (fun x => some ((NativeShortProgram.wideParents q).get x))
  simp only [rows,List.length_append]
  change (coarseRows q).length≤N at coarse
  change (armRows q).length≤N at arm
  change (fixedRows q).length≤N at fixed
  change (wideRows q).length≤N at wide
  omega

end UndirectedSSSP.NativeShortForest
