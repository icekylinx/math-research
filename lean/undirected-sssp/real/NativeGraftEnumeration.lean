import NativeMemoryGraft

/-! Exact occurrence inventories for the capped graft. Padding leaves do
not create names, and every stored name contributes exactly one callback.
The statements count occurrences, so repeated semantic names remain visible. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftEnumeration
open NativeCappedForest (ClockTree cap capSite)
open NativeZeroGraft (Shell plain item put groups)
open NativePocketOrigin (undo back find)
open NativeCallbackLeaves (Slot)
open NativeOldFibers (leaves)
open MarkTree (Site)
open OrderedCuts (rank)

theorem leaf_ranks (t : ClockTree) : (leaves t).map (fun u => rank u)=List.range (rank.lpack t) := by
  induction t with
  | vertex b => rfl
  | join l h r il ir =>
    simp only [leaves,List.map_append,List.map_map,rank,rank.lpack,Function.comp_def]
    rw [il,show (List.map (fun u => rank.lpack l+rank u) (leaves r))=
      (List.map (fun k => rank.lpack l+k) (List.map (fun u => rank u) (leaves r))) from (List.map_map ..).symm,ir]
    exact List.range_add.symm

theorem cap_leaves (h : ℝ) (t : ClockTree) : leaves (cap h t)=(leaves t).map (capSite h) := by
  induction t with
  | vertex b => rfl
  | join l w r il ir =>
    change (leaves (cap h l)).map Site.left ++ (leaves (cap h r)).map Site.right = _
    rw [il,ir]
    simp only [leaves,List.map_append,List.map_map]
    rfl

theorem undo_leaves (h : ℝ) (t : ClockTree) : (leaves (cap h t)).map (undo h t)=leaves t := by
  rw [cap_leaves,List.map_map]
  simp only [Function.comp_def,NativePocketOrigin.undo_at,List.map_id_fun']
  rfl

theorem back_leaves (b : Option ℝ) (t : ClockTree) :
    (leaves (NativeZeroGraft.clip b t)).map (back b t)=leaves t := by
  cases b with
  | none => exact List.map_id _
  | some h => exact undo_leaves h t

theorem read_range {X : Type*} (xs : List X) (k : Nat) (enough : xs.length≤k) :
    (List.range k).filterMap (fun i => xs[i]?)=xs := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp at enough
    | succ k =>
      rw [List.range_succ_eq_map]
      simpa only [List.filterMap_cons,List.getElem?_cons_zero,List.filterMap_map,
        List.getElem?_cons_succ,Option.toList_some,List.singleton_append,Function.comp_def] using
        congrArg (List.cons x) (ih k (by simpa using enough))

variable {n : Nat}
def names (s : Shell (Slot n)) (b : Option ℝ) (u : Site (put Slot.tree s b)) : Option (NativeRoles.Address n) :=
  let p := find Slot.tree s b u
  (item s p.1).names[rank p.2]?

theorem callback_names (s : Shell (Slot n)) (b : Option ℝ) :
    (leaves (put Slot.tree s b)).filterMap (names s b)=
      (groups s).flatMap (fun a => a.names.toList) := by
  induction s generalizing b with
  | pocket a =>
    simp only [groups,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (leaves (NativeZeroGraft.clip b a.tree)).filterMap
      (fun u => a.names[rank (back b a.tree u)]?)=a.names.toList
    rw [show (leaves (NativeZeroGraft.clip b a.tree)).filterMap
      (fun u => a.names[rank (back b a.tree u)]?)=
      ((leaves (NativeZeroGraft.clip b a.tree)).map (back b a.tree)).filterMap
        (fun u => a.names[rank u]?) from by
          simpa only [Function.comp_def] using (List.filterMap_map
            (f:=back b a.tree) (g:=fun u => a.names[rank u]?)
            (l:=leaves (NativeZeroGraft.clip b a.tree))).symm,back_leaves]
    rw [show (leaves a.tree).filterMap (fun u => a.names[rank u]?)=
      ((leaves a.tree).map (fun u => rank u)).filterMap (fun i => a.names[i]?) from by
        simpa only [Function.comp_def] using (List.filterMap_map
          (f:=fun u : Site a.tree => rank u) (g:=fun i => a.names[i]?) (l:=leaves a.tree)).symm,
      leaf_ranks,Slot.tree,NativeFiberRefinement.leaves]
    simpa only [Array.getElem?_toList] using read_range a.names.toList _
      (by simpa using (NativeFiberRefinement.depth_size a.names.size).1)
  | branch l h r il ir =>
    let c := some (NativeZeroGraft.roof b h)
    let left := leaves (put Slot.tree l c)
    let right := leaves (put Slot.tree r c)
    rw [show groups (l.branch h r)=groups l++groups r from rfl,List.flatMap_append]
    change (left.map Site.left ++ right.map Site.right).filterMap (names (l.branch h r) b)=_
    have split : (left.map Site.left ++ right.map Site.right).filterMap (names (l.branch h r) b)=
        left.filterMap (names l c) ++ right.filterMap (names r c) := by
      exact (List.filterMap_append ..).trans
        (congrArg₂ List.append (List.filterMap_map ..) (List.filterMap_map ..))
    exact split.trans (congrArg₂ List.append (il c) (ir c))

theorem named_output (s : Shell (Slot n)) :
    (leaves (NativeCallbackLeaves.output s)).filterMap (NativeCallbackLeaves.name s)=
      (groups s).flatMap (fun a => a.names.toList) := callback_names s none

theorem numbered (data : Nat→Slot n) (t : ClockTree) (lo : Nat) :
    (groups (NativeCallbackLeaves.number data t lo).2).flatMap (fun a => a.names.toList)=
      (leaves t).flatMap (fun u => (data (lo+rank u)).names.toList) := by
  induction t generalizing lo with
  | vertex b => simp [NativeCallbackLeaves.number,groups,leaves,rank]
  | join l h r il ir =>
    simp only [NativeCallbackLeaves.number,groups,List.flatMap_append,il,ir,
      NativeCallbackLeaves.extent,leaves,List.flatMap_map,rank,Nat.add_assoc]

theorem scan_inventory {A X : Type*} (patch : A→ClockTree) (labels : A→List X)
    (index : (a : A)→X→Site (patch a)) (s : Shell A) (lo : Nat) (tail : List (X×Nat)) :
    ((NativeGraftRanks.scan patch labels index s lo tail).2.map Prod.fst).Perm
      ((groups s).flatMap labels ++ tail.map Prod.fst) := by
  induction s generalizing lo tail with
  | pocket a =>
    simp only [NativeGraftRanks.scan,NativeGraftRanks.emitted,List.map_append,List.map_map,
      Function.comp_def,List.map_id_fun',id_eq,groups,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact .refl _
  | branch l h r il ir =>
    let mid := NativeGraftRanks.scan patch labels index l lo tail
    have right := ir mid.1 mid.2
    have left := (il lo tail).append_left ((groups r).flatMap labels)
    have turn : ((groups r).flatMap labels ++ ((groups l).flatMap labels ++ tail.map Prod.fst)).Perm
        (((groups l).flatMap labels ++ (groups r).flatMap labels) ++ tail.map Prod.fst) := by
      rw [←List.append_assoc]
      exact List.perm_append_comm.append_right _
    simpa only [NativeGraftRanks.scan,groups,List.flatMap_append] using right.trans (left.trans turn)

theorem singleton_bucket {X : Type*} {h : Nat} (k : Fin h) (x : X) :
    ((List.finRange h).flatMap fun i => if k=i then [x] else [])=[x] := by
  have all (xs : List (Fin h)) :
      (xs.flatMap fun i => if k=i then [x] else [])=
        ((xs.filter fun i => decide (k=i)).map fun _ => x) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases same : k=a
      · simp only [List.flatMap_cons,List.filter_cons,decide_eq_true_eq,ite_eq_left same,
          List.map_cons,List.singleton_append,ih]
      · simp only [List.flatMap_cons,List.filter_cons,decide_eq_true_eq,ite_eq_right same,
          List.nil_append,ih]
  rw [all]
  have symm : (fun i : Fin h => decide (k=i))=(fun i => decide (i=k)) := by
    funext i
    simp only [eq_comm]
  rw [symm,List.filter_eq,List.count_eq_one_of_mem (List.nodup_finRange h) (List.mem_finRange k)]
  rfl

theorem bucket_inventory {X : Type*} {h : Nat} (key : X→Option (Fin h)) (xs : List X)
    (total : ∀x∈xs,∃i,key x=some i) :
    ((List.finRange h).flatMap fun i => (BusinessIndex.bucketed key xs).get i).Perm xs := by
  simp_rw [BusinessIndex.bucketed_at]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k,atK⟩ := total x List.mem_cons_self
    have rest := ih (fun y hy => total y (List.mem_cons_of_mem _ hy))
    let first : Fin h→List X := fun i => if k=i then [x] else []
    let later : Fin h→List X := fun i => xs.filter fun y => decide (key y=some i)
    have one (i : Fin h) : (x::xs).filter (fun y => decide (key y=some i))=first i++later i := by
      by_cases same : k=i <;> simp [first,later,atK,same]
    simp_rw [one]
    have split := (List.flatMap_append_perm (List.finRange h) first later).symm
    have single : (List.finRange h).flatMap first=[x] := singleton_bucket k x
    rw [single] at split
    exact split.trans (.cons x rest)

theorem scan_bound {A X : Type*} (patch : A→ClockTree) (labels : A→List X)
    (index : (a : A)→X→Site (patch a)) (s : Shell A) (lo : Nat) (tail : List (X×Nat))
    (prior : ∀e∈tail,e.2<lo) :
    ∀e∈(NativeGraftRanks.scan patch labels index s lo tail).2,
      e.2<lo+NativeGraftRanks.size patch s := by
  induction s generalizing lo tail with
  | pocket a =>
    intro e he
    rw [NativeGraftRanks.scan,NativeGraftRanks.emitted] at he
    rcases List.mem_append.mp he with fresh|old
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp fresh
      exact Nat.add_lt_add_left (OrderedCuts.rank_lt (index a x)) lo
    · exact (prior e old).trans_le (Nat.le_add_right _ _)
  | branch l h r il ir =>
    let mid := NativeGraftRanks.scan patch labels index l lo tail
    have valid : ∀e∈mid.2,e.2<mid.1 := by
      simpa only [mid,NativeGraftRanks.extent] using il lo tail prior
    have right := ir mid.1 mid.2 valid
    simpa only [mid,NativeGraftRanks.scan,NativeGraftRanks.extent,NativeGraftRanks.size,Nat.add_assoc] using right

theorem leaf_indices (t : ClockTree) :
    (leaves t).map (fun u => (⟨rank u,OrderedCuts.rank_lt u⟩ : Fin (rank.lpack t)))=
      List.finRange (rank.lpack t) := by
  apply (List.map_injective_iff.mpr Fin.val_injective)
  have vals : (List.finRange (rank.lpack t)).map Fin.val=List.range (rank.lpack t) := by
    apply List.ext_getElem <;> simp
  simpa only [List.map_map,Function.comp_def,vals] using leaf_ranks t

theorem vector_indices {X : Type*} {h : Nat} (xs : Vector X h) :
    (List.finRange h).map xs.get=xs.toList := by
  rw [←List.ofFn_eq_map,←Vector.toList_ofFn]
  exact congrArg Vector.toList Vector.ofFn_getElem

end UndirectedSSSP.NativeGraftEnumeration
