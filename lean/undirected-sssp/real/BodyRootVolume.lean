import HardeningPipeline
import BusinessIndex
import SSSP.GroupingCosts

/-! Materialize only occupied body--root pairs. The first pass buckets active
role IDs by their actual dense soft body. Each small body is sorted by its
root IDs and compacted into nonempty runs. There is no body-by-root array. -/
noncomputable section

namespace UndirectedSSSP.BodyRootVolume

open scoped NNReal
open SSSP.OrderedGrouping.Costs (sort sort_correct sort_comparisons)

abbrev RoleId (n c : Nat) := Fin n × Fin c

structure Ticket (n c b r : Nat) where
  id : RoleId n c
  body : Fin b
  root : Fin r

variable {n c b r : Nat}

def ids (n c : Nat) : List (RoleId n c) :=
  (List.finRange n) ×ˢ (List.finRange c)

def register (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r))
    (id : RoleId n c) : Option (Ticket n c b r) :=
  match owner.get id.1 with
  | none => none
  | some i => (root id).map (fun j => ⟨id,i,j⟩)

def tickets (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r)) :
    List (Ticket n c b r) :=
  (ids n c).filterMap (register owner root)

theorem ticket_registration (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r))
    {ticket : Ticket n c b r} (found : ticket∈tickets owner root) :
    owner.get ticket.id.1=some ticket.body ∧ root ticket.id=some ticket.root := by
  obtain ⟨id,_,eq⟩ := List.mem_filterMap.mp found
  cases hb : owner.get id.1 with
  | none => simp [register,hb] at eq
  | some i =>
    cases hr : root id with
    | none => simp [register,hb,hr] at eq
    | some j =>
      have named : (⟨id,i,j⟩ : Ticket n c b r) = ticket := by simpa [register,hb,hr] using eq
      cases named
      exact ⟨hb,hr⟩

theorem ticket_ids (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r)) :
    ((tickets owner root).map Ticket.id).Nodup := by
  have unique : (ids n c).Nodup := (List.nodup_finRange n).product (List.nodup_finRange c)
  unfold tickets
  rw [List.map_filterMap]
  have reads : (fun id => (register owner root id).map (Ticket.id : Ticket n c b r → RoleId n c)) =
      Option.guard (fun id => (register owner root id).isSome) := by
    funext id
    cases body : owner.get id.1 <;> cases placed : root id <;> simp [register,body,placed,Option.guard]
  rw [reads, List.filterMap_eq_filter]
  exact unique.filter _

theorem tickets_bound (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r)) :
    (tickets owner root).length≤c*n := by
  have h := List.length_filterMap_le (register owner root) (ids n c)
  have count : (ids n c).length=c*n := by
    rw [ids,List.length_product,List.length_finRange,List.length_finRange,Nat.mul_comm]
  exact h.trans_eq count

structure Run (E : Type*) where
  first : E
  rest : List E

def Run.members {E : Type*} (group : Run E) : List E := group.first::group.rest

private def prepend {E R : Type*} [DecidableEq R] (key : E → R) (next : E) : List (Run E) → List (Run E)
  | [] => [⟨next,[]⟩]
  | head::tail =>
    if key next=key head.first then ⟨next,head.members⟩::tail
    else ⟨next,[]⟩::head::tail

/-- Each run is nonempty. Sorting by root makes each root appear in one run. -/
def runs {E R : Type*} [DecidableEq R] (key : E → R) (xs : List E) : List (Run E) :=
  xs.foldr (prepend key) []

theorem runs_flatten {E R : Type*} [DecidableEq R] (key : E → R) (xs : List E) :
    (runs key xs).flatMap Run.members = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (prepend key x (runs key xs)).flatMap Run.members = x::xs
    calc
      _ = x::(runs key xs).flatMap Run.members := by
        cases group : runs key xs with
        | nil => rfl
        | cons g gs =>
          by_cases eq : key x=key g.first <;> simp [prepend,eq,Run.members,List.flatMap_cons]
      _ = _ := congrArg (List.cons x) ih

theorem run_homogeneous {E R : Type*} [DecidableEq R] (key : E → R) (xs : List E)
    {run : Run E} (present : run∈runs key xs) (x : E) (member : x∈run.members) :
    key x=key run.first := by
  induction xs generalizing run x with
  | nil => cases present
  | cons head rest ih =>
    change run∈prepend key head (runs key rest) at present
    cases group : runs key rest with
    | nil =>
      simp only [group,prepend,List.mem_singleton] at present
      subst run
      simpa [Run.members] using congrArg key (List.mem_singleton.mp member)
    | cons g gs =>
      rw [group] at ih
      by_cases eq : key head=key g.first
      · simp only [group,prepend,eq,ite_true,List.mem_cons] at present
        rcases present with rfl | tail
        · rcases List.mem_cons.mp member with rfl | old
          · rfl
          · exact (ih List.mem_cons_self x old).trans eq.symm
        · exact ih (List.mem_cons_of_mem _ tail) x member
      · simp only [group,prepend,ite_eq_right eq,List.mem_cons] at present
        rcases present with rfl | tail
        · simpa [Run.members] using congrArg key (List.mem_singleton.mp member)
        · exact ih (List.mem_cons.mpr tail) x member

theorem run_separation {E R : Type*} [LinearOrder R] (key : E → R) (xs : List E)
    (ordered : xs.Pairwise (fun x y => key x≤key y)) :
    (runs key xs).Pairwise (fun a b => key a.first<key b.first) := by
  induction xs with
  | nil => simp [runs]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
    have later := ih tail
    change (prepend key x (runs key xs)).Pairwise _
    cases found : runs key xs with
    | nil => simp [prepend]
    | cons first rest =>
      rw [found] at later
      obtain ⟨all,nd⟩ := List.pairwise_cons.mp later
      have member : first.first ∈ xs := by
        rw [← runs_flatten key xs,found]
        exact List.mem_flatMap.mpr ⟨first,List.mem_cons_self,List.mem_cons_self⟩
      by_cases same : key x=key first.first
      · simpa [prepend,same,List.pairwise_cons,nd] using all
      · have before : key x < key first.first := lt_of_le_of_ne (head _ member) same
        simp only [prepend,ite_eq_right same,List.pairwise_cons]
        refine ⟨?_,all,nd⟩
        intro group hgroup
        rcases List.mem_cons.mp hgroup with rfl | restMember
        · exact before
        · exact before.trans (all group restMember)

private def rootLE (x y : Ticket n c b r) : Bool := decide (x.root≤y.root)

private theorem ordered_sort (xs : List (Ticket n c b r)) :
    (sort rootLE xs).1.Pairwise (fun x y => x.root≤y.root) := by
  rw [sort_correct]
  have := List.pairwise_mergeSort (le := rootLE)
    (fun _ _ _ h k => decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true k)))
    (fun x y => by simp [rootLE, le_total]) xs
  simpa [rootLE] using this

private def byBody (xs : List (Ticket n c b r)) : Vector (List (Ticket n c b r)) b :=
  BusinessIndex.bucketed (fun ticket => some ticket.body) xs

theorem body_at (xs : List (Ticket n c b r)) (i : Fin b) :
    (byBody xs).get i = xs.filter (fun ticket => decide (ticket.body=i)) := by
  simp only [byBody,BusinessIndex.bucketed_at,Option.some.injEq]

structure Volume (n c b r : Nat) where
  groups : List (Run (Ticket n c b r))
  rootComparisons : Nat

/-- Construct the sparse pair groups, including the measured comparisons made
by the within-body root sorts. -/
def collect (xs : List (Ticket n c b r)) : Volume n c b r :=
  let table := byBody xs
  let sorted := (List.finRange b).map fun i => sort rootLE (table.get i)
  ⟨sorted.flatMap (fun body => runs Ticket.root body.1), (sorted.map Prod.snd).sum⟩

def fromOwners (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r)) :
    Volume n c b r := collect (tickets owner root)

private theorem sorted_body_perm (xs : List (Ticket n c b r)) (i : Fin b) :
    (sort rootLE ((byBody xs).get i)).1.Perm ((byBody xs).get i) := by
  rw [sort_correct]
  exact List.mergeSort_perm _ _

private theorem dense_partition (xs : List (Ticket n c b r)) (distinct : xs.Nodup) :
    ((List.finRange b).flatMap (byBody xs).get).Perm xs := by
  have identify (i : Fin b) (x : Ticket n c b r) : x ∈ (byBody xs).get i ↔ x∈xs ∧ x.body=i := by
    simp [body_at]
  have again : ((List.finRange b).flatMap (byBody xs).get).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => body_at xs i ▸ distinct.filter _, ?_⟩
    apply (List.nodup_finRange b).imp
    intro i j neq x hi hj
    exact neq (((identify i x).mp hi).2.symm.trans ((identify j x).mp hj).2)
  apply (List.perm_ext_iff_of_nodup again distinct).mpr
  intro x
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    exact ((identify i x).mp hi).1
  · intro h
    exact List.mem_flatMap.mpr ⟨x.body,List.mem_finRange _, (identify x.body x).mpr ⟨h,rfl⟩⟩

theorem collect_permutation (xs : List (Ticket n c b r)) (distinct : xs.Nodup) :
    ((collect xs).groups.flatMap Run.members).Perm xs := by
  have partition := dense_partition xs distinct
  have preserved := List.Perm.flatMap_left (List.finRange b) (fun i _ => sorted_body_perm xs i)
  simpa only [collect,List.flatMap_assoc,List.flatMap_map,Function.comp_def,runs_flatten] using
    preserved.trans partition

def keyOf (part : Run (Ticket n c b r)) : Fin b × Fin r := (part.first.body,part.first.root)

private theorem local_member {xs : List (Ticket n c b r)} {i : Fin b}
    {part : Run (Ticket n c b r)} (belongs : part ∈ runs Ticket.root (sort rootLE ((byBody xs).get i)).1)
    {t : Ticket n c b r} (inPart : t ∈ part.members) : t∈(byBody xs).get i := by
  have inSort : t ∈ (sort rootLE ((byBody xs).get i)).1 := by
    rw [← runs_flatten Ticket.root (sort rootLE ((byBody xs).get i)).1]
    exact List.mem_flatMap.mpr ⟨part,belongs,inPart⟩
  exact (sorted_body_perm xs i).mem_iff.mp inSort

private theorem occupied_body {xs : List (Ticket n c b r)} {i : Fin b}
    {part : Run (Ticket n c b r)} (belongs : part ∈ runs Ticket.root (sort rootLE ((byBody xs).get i)).1) :
    part.first.body=i := by
  have inBody := local_member belongs (List.mem_cons_self (a := part.first))
  rw [body_at] at inBody
  exact of_decide_eq_true (List.mem_filter.mp inBody).2

theorem collect_keys_unique (xs : List (Ticket n c b r)) : ((collect xs).groups.map keyOf).Nodup := by
  unfold collect
  simp only [List.flatMap_map]
  apply List.pairwise_map.mpr
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact (run_separation Ticket.root _ (ordered_sort ((byBody xs).get i))).imp
      (fun h equal => (ne_of_lt h) (congrArg Prod.snd equal))
  · apply (List.nodup_finRange b).imp
    intro a b apart part hx next hy same
    have first := occupied_body hx
    have second := occupied_body hy
    exact apart (first.symm.trans ((congrArg Prod.fst same).trans second))

/-- A materialized pair contains only tickets with its actual body and root. -/
theorem collect_group_identifies (xs : List (Ticket n c b r)) {part : Run (Ticket n c b r)}
    (belongs : part∈(collect xs).groups) {t : Ticket n c b r} (inPart : t ∈ part.members) :
    (t.body,t.root) = keyOf part := by
  simp only [collect,List.flatMap_map] at belongs
  obtain ⟨i,_,found⟩ := List.mem_flatMap.mp belongs
  have root := run_homogeneous Ticket.root _ found t inPart
  have row := local_member found inPart
  rw [body_at] at row
  exact Prod.ext ((of_decide_eq_true (List.mem_filter.mp row).2).trans (occupied_body found).symm) root

theorem collect_group_subset (xs : List (Ticket n c b r)) {part : Run (Ticket n c b r)}
    (belongs : part∈(collect xs).groups) : part.members ⊆ (byBody xs).get part.first.body := by
  simp only [collect,List.flatMap_map] at belongs
  obtain ⟨i,_,found⟩ := List.mem_flatMap.mp belongs
  rw [occupied_body found]
  intro t h
  exact local_member found h

private theorem tickets_nodup (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r)) :
    (tickets owner root).Nodup := (ticket_ids owner root).of_map _

theorem volume_partition (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r)) :
    ((fromOwners owner root).groups.flatMap Run.members).Perm (tickets owner root) :=
  collect_permutation _ (tickets_nodup owner root)

theorem volume_ids (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r)) :
    (((fromOwners owner root).groups.flatMap Run.members).map Ticket.id).Nodup :=
  ((volume_partition owner root).map Ticket.id).nodup_iff.mpr (ticket_ids owner root)

theorem volume_sum (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r)) :
    ((fromOwners owner root).groups.map (fun e => e.members.length)).sum ≤ c*n := by
  rw [←List.length_flatMap, (volume_partition owner root).length_eq]
  exact tickets_bound owner root

def vertices (owner : Vector (Option (Fin b)) n) (body : Fin b) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (owner.get v=some body))

theorem body_population (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r))
    (body : Fin b) : ((byBody (tickets owner root)).get body).length ≤ c*(vertices owner body).length := by
  let active := (byBody (tickets owner root)).get body
  let domain := (vertices owner body) ×ˢ (List.finRange c)
  have unique : (active.map Ticket.id).Nodup := by
    unfold active
    rw [body_at]
    exact (List.filter_sublist.map _).nodup (ticket_ids owner root)
  have subset : active.map Ticket.id ⊆ domain := by
    intro id hi
    obtain ⟨t, found,rfl⟩ := List.mem_map.mp hi
    unfold active at found
    rw [body_at] at found
    have hb := (List.mem_filter.mp found)
    have actual := (ticket_registration owner root hb.1).1
    rw [of_decide_eq_true hb.2] at actual
    exact List.mem_product.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true actual⟩,List.mem_finRange _⟩
  have bound := (unique.subperm subset).length_le
  dsimp only [domain] at bound
  rw [List.length_map,List.length_product,List.length_finRange,Nat.mul_comm] at bound
  exact bound

theorem group_population (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r))
    {part : Run (Ticket n c b r)} (belongs : part ∈ (fromOwners owner root).groups) :
    part.members.length ≤ c*(vertices owner part.first.body).length := by
  have unique : part.members.Nodup := by
    have global := (volume_ids owner root).of_map Ticket.id
    exact (List.nodup_flatMap.mp global).1 part belongs
  have within := collect_group_subset (tickets owner root) belongs
  exact ((unique.subperm within).length_le).trans (body_population owner root part.first.body)

theorem occupied_pair_cap (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r))
    (d : Nat) (bodyCap : ∀ i, (vertices owner i).length < 2*d)
    {part : Run (Ticket n c b r)} (belongs : part ∈ (fromOwners owner root).groups) :
    part.members.length < c*(2*d) := by
  have positive : 0<c := (Nat.zero_le _).trans_lt part.first.id.2.isLt
  exact (group_population owner root belongs).trans_lt (Nat.mul_lt_mul_of_pos_left (bodyCap _) positive)

theorem occupied_pairs_count (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r)) :
    (fromOwners owner root).groups.length≤c*n := by
  have count (groups : List (Run (Ticket n c b r))) :
      groups.length ≤ (groups.map (fun g => g.members.length)).sum := by
    induction groups with
    | nil => simp
    | cons part rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Run.members] at ih ⊢
      omega
  exact (count _).trans (volume_sum owner root)

/-- Only the cached roles of a single body participate in its comparison
sort. A common local bit length pays the root grouping for all bodies. -/
theorem root_comparisons_bound (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r))
    (d : Nat) (bodyCap : ∀ i, (vertices owner i).length < 2*d) :
    (fromOwners owner root).rootComparisons ≤ (c*n)*Accounting.bits (c*(2*d)) := by
  let xs := tickets owner root
  let table := byBody xs
  let depth := Accounting.bits (c*(2*d))
  have enough (i : Fin b) : (table.get i).length≤2^depth :=
    ((body_population owner root i).trans (Nat.mul_le_mul_left c (bodyCap i).le)).trans Nat.lt_log2_self.le
  have subtotal (bodies : List (Fin b)) :
      (bodies.map (fun i => (sort rootLE (table.get i)).2)).sum ≤
        (bodies.map (fun i => (table.get i).length)).sum * depth := by
    induction bodies with
    | nil => simp
    | cons i rest ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add (sort_comparisons rootLE depth (table.get i) (enough i)) ih
  have counts := subtotal (List.finRange b)
  have mass := (dense_partition xs (tickets_nodup owner root)).length_eq
  rw [List.length_flatMap] at mass
  change (List.map (fun i => (table.get i).length) (List.finRange b)).sum = xs.length at mass
  rw [mass] at counts
  simpa only [fromOwners,collect,List.map_map,Function.comp_def,xs,table,depth] using
    counts.trans (Nat.mul_le_mul_right depth (tickets_bound owner root))

theorem root_comparisons_fourth (owner : Vector (Option (Fin b)) n) (root : RoleId n c → Option (Fin r))
    (d : Nat) (bodyCap : ∀ i, (vertices owner i).length<2*d) (width : 2*d=Accounting.blockSize n) :
    (fromOwners owner root).rootComparisons ≤
      c*(1+Accounting.bits (c+2))*(n*Accounting.L n) := by
  let extra := Accounting.bits (c+2)
  have log : Accounting.bits (c*(2*d))≤Accounting.L n+extra := by
    rw [width]
    exact (LocalCosts.bits_mono (show c*Accounting.blockSize n≤2+c*Accounting.blockSize n by omega)).trans
      (SSSP.OrderedGrouping.Costs.multiplicity_bits n c)
  have enough : 1≤Accounting.L n := Accounting.iter_pos 4 n
  have extra_work : Accounting.L n+extra≤(1+extra)*Accounting.L n := by
    have paid : extra≤extra*Accounting.L n := by simpa using Nat.mul_le_mul_left extra enough
    rw [Nat.add_mul,Nat.one_mul]
    omega
  calc
    _ ≤ (c*n)*Accounting.bits (c*(2*d)) := root_comparisons_bound owner root d bodyCap
    _ ≤ (c*n)*((1+extra)*Accounting.L n) := Nat.mul_le_mul_left _ (log.trans extra_work)
    _ = _ := by ac_rfl

section Geometry
variable {m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}

/-- The actual geometry's dense owner vector fixes the body membership of
every active role. Root placement remains a single optional integer slot. -/
def fromGeometry {p : OriginalMarks.Prepared es s k} (geometry : HardeningPipeline.Geometry es p)
    (root : RoleId n c → Option (Fin r)) : Volume n c geometry.bodyCount r :=
  fromOwners geometry.owner root

theorem geometry_body_slots (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) (scale : ℝ≥0 → ℝ≥0) :
    (HardeningPipeline.geometry p pos hk d hd G A multiplier scale).bodyCount≤n := by
  let stage := HardeningPipeline.run p pos hk d hd G A multiplier
  let input := stage.marking
  let labels := NativeBodies.labels (HardeningPipeline.edges es) input.keep input.hard input.tags
  exact (NativeBodies.dense (NativeBodies.sparse labels input.hard input.tags)).size_le

theorem geometry_volume (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) (H₀ : ℝ)
    (scale : ℝ≥0 → ℝ≥0) (root : RoleId n c → Option (Fin r)) :
    let geometry := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
    let volume := fromGeometry geometry root
    (volume.groups.map keyOf).Nodup ∧
      ((volume.groups.flatMap Run.members).map Ticket.id).Nodup ∧
      (volume.groups.map (fun pair => pair.members.length)).sum ≤ c*n ∧
      (∀ pair ∈ volume.groups, pair.members.length<c*(2*d)) ∧
      volume.rootComparisons ≤ (c*n)*Accounting.bits (c*(2*d)) := by
  let geometry := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
  have limit : ∀ body, (vertices geometry.owner body).length < 2*d :=
    HardeningPipeline.geometry_body_size p pos hk d hd G A multiplier H₀ scale
  exact ⟨collect_keys_unique _, volume_ids geometry.owner root, volume_sum geometry.owner root,
    fun _ h => occupied_pair_cap geometry.owner root d limit h,
    root_comparisons_bound geometry.owner root d limit⟩

theorem geometry_fourth_log (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A multiplier : ℝ≥0) (H₀ : ℝ)
    (scale : ℝ≥0 → ℝ≥0) (root : RoleId n c → Option (Fin r)) (width : 2*d=Accounting.blockSize n) :
    let geometry := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
    (fromGeometry geometry root).rootComparisons ≤ c*(1+Accounting.bits (c+2))*(n*Accounting.L n) :=
  root_comparisons_fourth _ root d (HardeningPipeline.geometry_body_size p pos hk d hd G A multiplier H₀ scale) width

end Geometry
end UndirectedSSSP.BodyRootVolume
