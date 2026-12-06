import NativeLocalArmBounds

/-! Contract the connected owner arms on the local atom's real minimum
spanning tree. One linear filter retains only the genuine crossing row
IDs. All strict and inclusive pivot bottleneck queries are preserved.
Every nonpivot accounts for a different internal tree ID, bounding the
number of rows in the compressed pivot graph. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalCorridorRows

open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLocalArmBounds (owner forest)
open LocalArms (Uses)
open Bottleneck (Path)
open NativeMergeHierarchy (Link Arc)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)

def cross (i : Fin m) : Prop := owner es conn s (es.get i).left≠owner es conn s (es.get i).right
instance (i : Fin m) : Decidable (cross es conn s i) := inferInstanceAs (Decidable (_≠_))

def ids :=
  (List.finRange m).filter (fun i => (NativeLocalEntrance.keep es conn).get i && decide (cross es conn s i))

theorem listed (i : Fin m) : i∈ids es conn s ↔ i∈NativeTwoPass.selected es ∧ cross es conn s i := by
  simp only [ids,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_left' (NativeLocalArmBounds.member es conn i)

def link (i : Fin m) : Link n (Fin m) ℝ :=
  ⟨owner es conn s (es.get i).left,owner es conn s (es.get i).right,i,(es.get i).weight⟩

def rows := (ids es conn s).map (link es conn s)
def Raw (allow : ℝ→Prop) (u v : Fin n) : Prop := ∃ i,Uses es u i v ∧ allow ((es.get i).weight:ℝ)

private theorem ends {u v : Fin n} {i : Fin m} (inc : Uses es u i v) :
    (u=(es.get i).left ∧ v=(es.get i).right) ∨ (v=(es.get i).left ∧ u=(es.get i).right) := by
  obtain ⟨e,read,_,ways⟩ := inc
  obtain rfl := Option.some.inj read
  exact ways.elim (fun ⟨l,r⟩ => .inl ⟨l.symm,r.symm⟩) (fun ⟨l,r⟩ => .inr ⟨l.symm,r.symm⟩)

private theorem flip (allow : ℝ→Prop) {u v : Fin n} (r : Raw es allow u v) : Raw es allow v u := by
  obtain ⟨i,inc,ok⟩ := r
  exact ⟨i,inc.reverse,ok⟩

private theorem arm_route (allow : ℝ→Prop) (down : ∀ {a b},a≤b → allow b → allow a) (x : Fin n)
    (ok : allow (LocalArms.data es (forest es conn s) x).radius) : Path (Raw es allow) x (owner es conn s x) := by
  apply (LocalAdmission.arm_below (LocalArms.computed (forest es conn s) x)).mono
  rintro u v ⟨w,⟨i,inc,eq⟩,le⟩
  exact ⟨i,inc,down (eq.le.trans le) ok⟩

private theorem expands (allow : ℝ→Prop) (down : ∀ {a b},a≤b → allow b → allow a) {u v : Fin n}
    (arc : Arc (rows es conn s) allow u v) : Path (Raw es allow) u v := by
  obtain ⟨row,mem,ok,ways⟩ := arc
  obtain ⟨i,marked,rfl⟩ := List.mem_map.mp mem
  let l := (es.get i).left
  let r := (es.get i).right
  have inc : Uses es l i r := ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  have covers : OwnerForest.Covers es (NativeLocalEntrance.keep es conn).get := by
    rw [NativeLocalEntrance.keep_exact]
    exact OriginalLocal.covered _
  have paid := OwnerForest.different_pays covers (NativeLocalPivots.bits es conn s).get inc ((listed es conn s i).mp marked).2
  have lp := arm_route es conn s allow down l (down ((le_max_left ..).trans paid) ok)
  have rp := arm_route es conn s allow down r (down ((le_max_right ..).trans paid) ok)
  have direct : Path (Raw es allow) (owner es conn s l) (owner es conn s r) :=
    (Kruskal.reverse_path (fun e => flip es allow e) lp).append (.cons ⟨i,inc,ok⟩ rp)
  rcases ways with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact direct
  · exact Kruskal.reverse_path (fun e => flip es allow e) direct

private theorem projects (allow : ℝ→Prop) {u v : Fin n}
    (arc : HandledSpanningForest.Step es (fun w => allow (w:ℝ)) u v) :
    Path (Arc (rows es conn s) allow) (owner es conn s u) (owner es conn s v) := by
  obtain ⟨i,selected,inc,ok⟩ := arc
  by_cases eq : owner es conn s u=owner es conn s v
  · rw [eq]; exact .nil _
  · have endpoints := ends es inc
    have retained : i∈ids es conn s := by
      apply (listed es conn s i).mpr
      refine ⟨NativeTwoPass.same_handles es ▸ selected,?_⟩
      rcases endpoints with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact eq
      · exact Ne.symm eq
    refine .cons ⟨link es conn s i,List.mem_map.mpr ⟨i,retained,rfl⟩,ok,?_⟩ (.nil _)
    rcases endpoints with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩

theorem threshold (allow : ℝ→Prop) (down : ∀ {a b},a≤b → allow b → allow a) (x y : Fin n)
    (xm : (NativeLocalPivots.bits es conn s).get x=true) (ym : (NativeLocalPivots.bits es conn s).get y=true) :
    Path (Arc (rows es conn s) allow) x y ↔ Path (Raw es allow) x y := by
  constructor
  · intro p
    clear xm ym
    induction p with
    | nil => exact .nil _
    | cons e _ ih => exact (expands es conn s allow down e).append ih
  · intro p
    have full := (HandledSpanningForest.threshold es (fun w => allow (w:ℝ))
      (fun h ok => down (by exact_mod_cast h) ok)).mpr p
    have track {a b : Fin n} (path : Path (HandledSpanningForest.Step es (fun w => allow (w:ℝ))) a b) :
        Path (Arc (rows es conn s) allow) (owner es conn s a) (owner es conn s b) := by
      induction path with
      | nil => exact .nil _
      | cons e _ ih => exact (projects es conn s allow e).append ih
    simpa only [NativeLocalArmBounds.owner_fixed es conn s xm,NativeLocalArmBounds.owner_fixed es conn s ym] using track full

private theorem parent_unique {u v x y : Fin n} {i : Fin m}
    (a : (forest es conn s).parent.get u=some (x,i)) (b : (forest es conn s).parent.get v=some (y,i)) :
    u=v := by
  have first := ends es ((forest es conn s).incidence a)
  have last := ends es ((forest es conn s).incidence b)
  have lu := (forest es conn s).earlier a
  have lv := (forest es conn s).earlier b
  rcases first with ⟨hu,hx⟩ | ⟨hx,hu⟩ <;> rcases last with ⟨hv,hy⟩ | ⟨hy,hv⟩
  · exact hu.trans hv.symm
  · rw [hu,hx] at lu
    rw [hv,hy] at lv
    exact False.elim ((not_lt_of_gt lu) lv)
  · rw [hu,hx] at lu
    rw [hv,hy] at lv
    exact False.elim ((not_lt_of_gt lu) lv)
  · exact hu.trans hv.symm

theorem size : (ids es conn s).length≤(NativeLocalPivots.pivots es conn s).length := by
  classical
  let inside := (NativeTwoPass.selected es).toFinset.filter (fun i => ¬ cross es conn s i)
  let nonPivots := Finset.univ.filter (fun x : Fin n => ¬ (NativeLocalPivots.bits es conn s).get x=true)
  let f := forest es conn s
  have present (x : ↥nonPivots) : (f.parent.get x.val).isSome=true := by
    cases eq : f.parent.get x.val with
    | none => exact False.elim ((Finset.mem_filter.mp x.property).2 ((NativeLocalArmBounds.rooted es conn s _).mp eq))
    | some => rfl
  let entry (x : ↥nonPivots) := (f.parent.get x.val).get (present x)
  have read (x : ↥nonPivots) : f.parent.get x.val=some (entry x) := (Option.some_get (present x)).symm
  have pairs (x : ↥nonPivots) : (entry x).2∈inside := by
    have eq := NativeLocalArmBounds.parent_owner es conn s (read x)
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (NativeLocalArmBounds.chosen es conn s (read x)),?_⟩
    rcases ends es (f.incidence (read x)) with ⟨u,v⟩|⟨v,u⟩
    · exact fun h => h ((congrArg (owner es conn s) u.symm).trans (eq.trans (congrArg (owner es conn s) v)))
    · exact fun h => h ((congrArg (owner es conn s) v.symm).trans (eq.symm.trans (congrArg (owner es conn s) u)))
  let addr (x : ↥nonPivots) : ↥inside := ⟨(entry x).2,pairs x⟩
  have injection : Function.Injective addr := by
    intro x y eq
    have id : (entry x).2=(entry y).2 := congrArg Subtype.val eq
    apply Subtype.ext
    apply parent_unique es conn s (y:=(entry y).1) (read x)
    exact (read y).trans (congrArg some (Prod.ext rfl id.symm))
  have bound : nonPivots.card≤inside.card := by simpa using Fintype.card_le_of_injective addr injection
  have markedSet : Finset.univ.filter (fun x : Fin n => (NativeLocalPivots.bits es conn s).get x=true)=
      (NativeLocalPivots.pivots es conn s).toFinset := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset]
    exact MSTTreeBuilder.flagged _ _
  have crossSet : (NativeTwoPass.selected es).toFinset.filter (cross es conn s)=(ids es conn s).toFinset := by
    ext i
    simpa only [Finset.mem_filter,List.mem_toFinset] using (listed es conn s i).symm
  have vs := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun x : Fin n => (NativeLocalPivots.bits es conn s).get x=true)
  have ls := Finset.card_filter_add_card_filter_not (s:=(NativeTwoPass.selected es).toFinset) (cross es conn s)
  rw [markedSet,Finset.card_univ,Fintype.card_fin] at vs
  rw [crossSet] at ls
  have rowsUniq : (ids es conn s).Nodup := (List.nodup_finRange _).filter _
  rw [List.toFinset_card_of_nodup rowsUniq] at ls
  have forestSize := (List.toFinset_card_le (NativeTwoPass.selected es)).trans (NativeLocalBase.size es)
  have markedSize := List.toFinset_card_le (NativeLocalPivots.pivots es conn s)
  change _+nonPivots.card=n at vs
  change _+inside.card=_ at ls
  omega

theorem local_size : (ids es conn s).length≤1+2*(n/NativeLocalPivots.limit n) :=
  (size es conn s).trans (NativeLocalPivots.pivot_count es conn s)

end UndirectedSSSP.NativeLocalCorridorRows
