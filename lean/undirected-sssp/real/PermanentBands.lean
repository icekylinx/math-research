import SupportNames
import TruncatedPrim

/-! Permanent bottlenecks and scale bands for the distance dictionary. The
permanent edge handles come from a fixed minimum forest with original-ID
tie breaking. Strict and closed threshold paths are distinguished. -/
namespace UndirectedSSSP.PermanentBands
open scoped NNReal
open Finset
open OriginalSSSP (Edges)
open OriginalOutput (Incident)
open Bottleneck (Path)
variable {n m : Nat}

def record (es : Edges n m) (i : Fin m) : Kruskal.Edge (Fin n) ℝ≥0 :=
  ⟨(es.get i).left,(es.get i).weight,(es.get i).right⟩
def tagged (es : Edges n m) := TruncatedPrim.tagged (record es)
noncomputable def forest (es : Edges n m) := Kruskal.forest (TruncatedPrim.input (tagged es))
noncomputable def handles (es : Edges n m) := (forest es).map (fun e => (ofLex e.cost).2)

def closed (G : OriginalOutput.Graph (Fin n) ℝ≥0 (Fin m)) (a : ℝ≥0) (x y : Fin n) :=
  ∃ i w, Incident G i x w y ∧ w≤a

theorem tree_edge (es : Edges n m) (e : Fin m) : Path (closed (PhysicalSpanner.mask es (handles es).toFinset) (es.get e).weight)
    (es.get e).left (es.get e).right := by
  let g := tagged es
  have p := Kruskal.path_for_edge (TruncatedPrim.input g) (TruncatedPrim.in_input g e)
  apply p.mono
  rintro x y ⟨key,⟨f,mem,eq,ends⟩,le⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (Kruskal.forest_in_input _ mem)
  let r := es.get j
  have inTree : j∈handles es := List.mem_map.mpr ⟨g.edge j,mem,rfl⟩
  have price : (es.get j).weight≤(es.get e).weight := Prod.Lex.monotone_fst_ofLex (eq ▸ le)
  refine ⟨j,r.weight,⟨r,if_pos (List.mem_toFinset.mpr inTree),rfl,?_⟩,price⟩
  rcases ends with ⟨l,r⟩ | ⟨l,r⟩
  · exact .inl ⟨l.symm,r.symm⟩
  · exact .inr ⟨r.symm,l.symm⟩

theorem tree_threshold (es : Edges n m) (a : ℝ≥0) {x y : Fin n}
    (p : Path (closed (OriginalSSSP.Graph es) a) x y) :
    Path (closed (PhysicalSpanner.mask es (handles es).toFinset) a) x y := by
  apply p.replace
  rintro u v ⟨i,w,⟨r,found,hw,ends⟩,price⟩
  have er := Option.some.inj found
  replace er : es.get i=r := er
  subst r
  have bound : (es.get i).weight≤a := hw ▸ price
  have arm : Path (closed (PhysicalSpanner.mask es (handles es).toFinset) a) (es.get i).left (es.get i).right := (tree_edge es i).mono (fun ⟨j,k,ed,b⟩ => ⟨j,k,ed,b.trans bound⟩)
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact arm
  · exact Kruskal.reverse_path (fun ⟨j,k,ed,b⟩ => ⟨j,k,ed.reverse,b⟩) arm

def connected (es : Edges n m) (a : ℝ≥0) (x y : Fin n) : Prop :=
  Path (closed (PhysicalSpanner.mask es (handles es).toFinset) a) x y

noncomputable def candidates (es : Edges n m) (x y : Fin n) : Finset ℝ≥0 := by
  classical
  exact (((handles es).map fun i => (es.get i).weight).toFinset).filter (fun a => connected es a x y)

/-- A nonempty finite path has its maximum on a traversed edge. -/
theorem pathMaximum {G : OriginalOutput.Graph (Fin n) ℝ≥0 (Fin m)} {x y : Fin n}
    {allowed : ℝ≥0 → Prop} (p : Path (fun u v => ∃ i w, Incident G i u w v ∧ allowed w) x y) :
    x=y ∨ ∃ i w u v, Incident G i u w v ∧ allowed w ∧ Path (closed G w) x y := by
  induction p with
  | nil => exact .inl rfl
  | @cons x z y step _ ih =>
    obtain ⟨i,w,edge,ok⟩ := step
    have own : closed G w x z := ⟨i,w,edge,le_rfl⟩
    rcases ih with rfl | ⟨j,c,u,v,d,good,tail⟩
    · exact .inr ⟨i,w,x,z,edge,ok,.cons own (.nil _)⟩
    · by_cases h : w≤c
      · exact .inr ⟨j,c,u,v,d,good,.cons ⟨i,w,edge,h⟩ tail⟩
      · exact .inr ⟨i,w,x,z,edge,ok,.cons own (tail.mono (fun ⟨a,b,e,le⟩ => ⟨a,b,e,le.trans (le_of_not_ge h)⟩))⟩

theorem member_weight {es : Edges n m} {i x y w}
    (inc : Incident (PhysicalSpanner.mask es (handles es).toFinset) i x w y) :
    w∈((handles es).map fun j => (es.get j).weight).toFinset := by
  obtain ⟨e,found,p,_⟩ := inc
  by_cases h : i∈handles es
  · have same : es.get i=e := by simpa [PhysicalSpanner.mask,h] using found
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,h,same ▸ p⟩)
  · simp [PhysicalSpanner.mask,h] at found

theorem has (es : Edges n m) (e : Fin m) (diff : (es.get e).left≠(es.get e).right) :
    (candidates es (es.get e).left (es.get e).right).Nonempty := by
  classical
  obtain bad | ⟨j,w,u,v,inc,_,path⟩ := pathMaximum (tree_edge es e)
  · contradiction
  · exact ⟨w,mem_filter.mpr ⟨member_weight inc,path⟩⟩

noncomputable def critical (es : Edges n m) (e : Fin m) (diff : (es.get e).left≠(es.get e).right) :=
  (candidates es (es.get e).left (es.get e).right).min' (has es e diff)

theorem critical_spec (es : Edges n m) (e : Fin m) (diff : (es.get e).left≠(es.get e).right) :
    let c := critical es e diff
    c ∈ ((handles es).map fun j => (es.get j).weight).toFinset ∧
    connected es c (es.get e).left (es.get e).right ∧
    ¬Path (ThresholdComponents.strictEdge (OriginalSSSP.Graph es) c) (es.get e).left (es.get e).right := by
  classical
  let s := candidates es (es.get e).left (es.get e).right
  have chosen : critical es e diff∈s := min'_mem _ _
  have both := mem_filter.mp chosen
  refine ⟨both.1,both.2,?_⟩
  intro p
  rcases pathMaximum p with bad | ⟨j,w,u,v,_,strict,path⟩
  · contradiction
  · obtain bad | ⟨i,k,u,v,inc,le,tree⟩ := pathMaximum (tree_threshold es w path)
    · contradiction
    · have member : k∈s := mem_filter.mpr ⟨member_weight inc,tree⟩
      exact (not_lt_of_ge (s.min'_le k member)) (le.trans_lt strict)

/-- Scan sorted forest weights and retain the first price of each band. -/
noncomputable def starts (gamma : ℝ≥0) (old : Option ℝ≥0) : List ℝ≥0 → List ℝ≥0
  | [] => []
  | x::xs =>
    match old with
    | none => x::starts gamma (some x) xs
    | some a => if x<gamma*a then starts gamma (some a) xs else x::starts gamma (some x) xs

theorem starts_sub (gamma : ℝ≥0) (xs : List ℝ≥0) (old : Option ℝ≥0) :
    starts gamma old xs ⊆ xs := by
  induction xs generalizing old with
  | nil => simp [starts]
  | cons x xs ih =>
    cases old <;> simp only [starts]
    · exact List.cons_subset_cons _ (ih _)
    · split
      · intro a ha
        exact List.mem_cons_of_mem _ (ih _ ha)
      · exact List.cons_subset_cons _ (ih _)

theorem starts_above (gamma a : ℝ≥0) (one : 1≤gamma) (xs : List ℝ≥0)
    {b : ℝ≥0} (hit : b∈starts gamma (some a) xs) : gamma*a≤b := by
  induction xs generalizing a with
  | nil => simp [starts] at hit
  | cons x xs ih =>
    simp only [starts] at hit
    split at hit
    · exact ih _ hit
    · rename_i h
      rcases List.mem_cons.mp hit with rfl | tail
      · exact le_of_not_gt h
      · exact (le_of_not_gt h).trans ((le_mul_of_one_le_left zero_le one).trans (ih x tail))

theorem separation (gamma : ℝ≥0) (one : 1≤gamma) (xs : List ℝ≥0) (old : Option ℝ≥0) :
    (starts gamma old xs).Pairwise (fun a b => gamma*a≤b) := by
  induction xs generalizing old with
  | nil => simp [starts]
  | cons x xs ih =>
    have cons : (x::starts gamma (some x) xs).Pairwise (fun a b => gamma*a≤b) :=
      List.pairwise_cons.mpr ⟨fun _ h => starts_above _ _ one _ h,ih _⟩
    cases old <;> simp only [starts]
    · exact cons
    · split <;> first | exact cons | exact ih _

theorem covered (gamma : ℝ≥0) (large : 1<gamma) (xs : List ℝ≥0) (ordered : xs.Pairwise (·≤·))
    (positive : ∀ x∈xs, 0<x) (old : Option ℝ≥0) (past : ∀ a∈old, ∀ x∈xs, a≤x)
    (w : ℝ≥0) (member : w∈xs) : ∃ a, (a∈old ∨ a∈starts gamma old xs) ∧ a≤w ∧ w<gamma*a := by
  induction xs generalizing old with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    have pos : 0<x := positive _ (List.mem_cons_self ..)
    have later : ∀ z∈xs, 0<z := fun z h => positive z (List.mem_cons_of_mem _ h)
    have own : x<gamma*x := lt_mul_of_one_lt_left pos large
    have consume {extra : Option ℝ≥0} (inserts : starts gamma extra (x::xs)=x::starts gamma (some x) xs) :
        ∃ a, (a∈extra ∨ a∈starts gamma extra (x::xs)) ∧ a≤w ∧ w<gamma*a := by
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨w,.inr (inserts ▸ List.mem_cons_self ..),le_rfl,own⟩
      · obtain ⟨a,h,lo,hi⟩ := ih rest later (some x) (by simpa using first) tail
        rw [inserts]
        exact ⟨a,.inr (List.mem_cons.mpr (by simpa [eq_comm] using h)),lo,hi⟩
    cases old with
    | none => exact consume rfl
    | some a =>
      by_cases h : x<gamma*a
      · rcases List.mem_cons.mp member with rfl | tail
        · exact ⟨a,.inl rfl,past _ rfl _ (List.mem_cons_self ..),h⟩
        · obtain ⟨b,hit,lo,hi⟩ := ih rest later (some a) (fun q hq z hz => past q hq z (List.mem_cons_of_mem _ hz)) tail
          exact ⟨b,by simpa [starts,h] using hit,lo,hi⟩
      · exact consume (by simp [starts,h])

noncomputable def weights (es : Edges n m) :=
  ((handles es).map (fun i => (es.get i).weight)).mergeSort (fun a b => decide (a≤b))

theorem sorted (es : Edges n m) : (weights es).Pairwise (·≤·) := by
  let xs := (handles es).map (fun i => (es.get i).weight)
  have h := List.pairwise_mergeSort (le := fun a b : ℝ≥0 => decide (a≤b))
    (fun a b c h k => by simpa using (of_decide_eq_true h).trans (of_decide_eq_true k))
    (fun a b => by simp [le_total]) xs
  simpa [weights,xs] using h

noncomputable def bottoms (es : Edges n m) (gamma : ℝ≥0) := starts gamma none (weights es)

theorem covered_price (es : Edges n m) (e : Fin m) (diff : (es.get e).left≠(es.get e).right)
    (positive : ∀ i, 0<(es.get i).weight) {gamma : ℝ≥0} (large : 1<gamma) :
    ∃ a∈bottoms es gamma, a≤critical es e diff ∧ critical es e diff<gamma*a := by
  have mem : critical es e diff ∈weights es := List.mem_mergeSort.mpr (List.mem_toFinset.mp (critical_spec es e diff).1)
  have pos (x : ℝ≥0) (h : x∈weights es) : 0<x := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp h)
    exact positive i
  obtain ⟨a,h,lo,hi⟩ := covered gamma large _ (sorted es) pos none (by simp) _ mem
  exact ⟨a,by simpa [bottoms] using h,lo,hi⟩

noncomputable def locate (es : Edges n m) (gamma : ℝ≥0) (w : ℝ≥0) :=
  (bottoms es gamma).find? (fun a => decide (a≤w ∧ w<gamma*a))

theorem locate_spec (es : Edges n m) (e : Fin m) (diff : (es.get e).left≠(es.get e).right)
    (positive : ∀ i, 0<(es.get i).weight) {gamma : ℝ≥0} (large : 1<gamma) :
    ∃ a, locate es gamma (critical es e diff)=some a ∧ a∈bottoms es gamma ∧
      a≤critical es e diff ∧ critical es e diff<gamma*a := by
  obtain ⟨x,hit,bounds⟩ := covered_price es e diff positive large
  cases res : locate es gamma (critical es e diff) with
  | some a => exact ⟨a,rfl,List.mem_of_find?_eq_some res,of_decide_eq_true (List.find?_some (p := fun t => decide (t≤critical es e diff ∧ critical es e diff<gamma*t)) res)⟩
  | none => exact False.elim ((List.find?_eq_none.mp res) x hit (decide_eq_true bounds))

noncomputable def bandOf (gamma a : ℝ≥0) : SupportNames.Band := ⟨a,a/gamma,gamma*a⟩

theorem geometry (es : Edges n m) (e : Fin m) (diff : (es.get e).left≠(es.get e).right)
    (positive : ∀ i, 0<(es.get i).weight) {d : Nat} {gamma : ℝ≥0}
    (dyadic : gamma=2^d) (large : 1<gamma) (size : (n:ℝ≥0)≤gamma)
    {a : ℝ≥0} (slot : locate es gamma (critical es e diff)=some a) :
    SupportNames.Geometry es (handles es).toFinset (bandOf gamma a) (d+d) e := by
  have hit := List.mem_of_find?_eq_some slot
  obtain ⟨lo,hi⟩ := of_decide_eq_true (List.find?_some (p := fun t => decide (t≤critical es e diff ∧ critical es e diff<gamma*t)) slot)
  have onList := starts_sub gamma (weights es) none hit
  obtain ⟨i,_,wgt⟩ := List.mem_map.mp (List.mem_mergeSort.mp onList)
  have apos : 0<a := wgt ▸ positive i
  have gpos : 0<gamma := zero_lt_one.trans large
  have core := critical_spec es e diff
  constructor
  · exact apos
  · exact div_lt_self apos large
  · change (n:ℝ≥0)*(a/gamma)≤a
    rw [←mul_div_assoc]
    exact (div_le_iff₀ gpos).mpr (by simpa [mul_comm] using mul_le_mul_of_nonneg_right size (show 0 ≤ a from zero_le))
  · change (n:ℝ≥0)*(gamma*a)≤a*2^(d+d)
    rw [pow_add,←dyadic]
    simpa [mul_comm,mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_right size (show 0 ≤ (gamma*a) from zero_le)
  · intro p
    apply core.2.2
    exact p.mono (fun ⟨id,w,h,lt⟩ => ⟨id,w,h,lt.trans_le lo⟩)
  · exact core.2.1.mono (fun ⟨id,w,h,l⟩ => ⟨id,w,h,l.trans_lt hi⟩)

def exponent (n : Nat) := (4*n).log2+1
noncomputable def ratio (n : Nat) : ℝ≥0 := 2^exponent n

theorem ratio_large (n : Nat) : 1<ratio n := by
  unfold ratio exponent
  exact one_lt_pow₀ (by norm_num) (by omega)

theorem ratio_size (n : Nat) : (n:ℝ≥0)≤ratio n := by
  have big := Nat.lt_log2_self (n := 4*n)
  have bound : n≤2^(exponent n) := by unfold exponent;omega
  unfold ratio
  exact_mod_cast bound

noncomputable def selected (es : Edges n m) := bottoms es (ratio n)
noncomputable def selectedBand (es : Edges n m) (i : Fin (selected es).length) :=
  bandOf (ratio n) ((selected es).get i)

noncomputable def key (es : Edges n m) (positive : ∀ i, 0<(es.get i).weight)
    (loopless : ∀ i, (es.get i).left≠(es.get i).right) (e : Fin m) : Fin (selected es).length := by
  let xs := selected es
  let code := locate es (ratio n) (critical es e (loopless e))
  have h := locate_spec es e (loopless e) positive (ratio_large n)
  let price := code.getD 0
  have inside : price∈xs := by
    obtain ⟨a,r,hin,_⟩ := h
    simpa [price,code,r,xs,selected] using hin
  exact ⟨xs.idxOf price,List.idxOf_lt_length_iff.mpr inside⟩

theorem actual_geometry (es : Edges n m) (positive : ∀ i, 0<(es.get i).weight)
    (loopless : ∀ i, (es.get i).left≠(es.get i).right) (e : Fin m) :
    SupportNames.Geometry es (handles es).toFinset (selectedBand es (key es positive loopless e))
      (exponent n+exponent n) e := by
  let xs := selected es
  let w := critical es e (loopless e)
  obtain ⟨a,r,ha,_⟩ := locate_spec es e (loopless e) positive (ratio_large n)
  have place : (xs.get (key es positive loopless e))=a := by
    simp only [xs,key,List.get_eq_getElem,List.getElem_idxOf]
    simpa [w] using congrArg (fun o : Option ℝ≥0 => o.getD 0) r
  change SupportNames.Geometry es (handles es).toFinset (bandOf _ (xs.get _)) _ _
  rw [place]
  exact geometry es e (loopless e) positive rfl (ratio_large n) (ratio_size n) r

end UndirectedSSSP.PermanentBands
