import DictionaryProbe
import MatchingSlots

/-! A support batch queries each submitted original handle on one snapshot.
Only failures enter the octave search. The two integer indices select the
bucket of each failed handle. A sparse physical spanner is built per bucket. -/
namespace UndirectedSSSP.DictionaryRun
open scoped NNReal
open Finset
open OriginalSSSP (Edges)
open OriginalOutput (OriginalWalk)
variable {n m : Nat}

structure Input (n m : Nat) where
  edges : Edges n m
  positive : ∀ e, 0<(edges.get e).weight
  nonloop : ∀ e, (edges.get e).left≠(edges.get e).right

noncomputable section

def top (_G : Input n m) := PermanentBands.exponent n+PermanentBands.exponent n
def core (G : Input n m) := (PermanentBands.handles G.edges).toFinset
def count (G : Input n m) := (PermanentBands.selected G.edges).length
def bandId (G : Input n m) (i : Fin m) : Fin (count G) :=
  PermanentBands.key G.edges G.positive G.nonloop i
def profile (G : Input n m) (i : Fin (count G)) := PermanentBands.selectedBand G.edges i
def classBand (G : Input n m) (i : Fin m) := profile G (bandId G i)

theorem geom (G : Input n m) (e : Fin m) :
    SupportNames.Geometry G.edges (core G) (classBand G e) (top G) e :=
  PermanentBands.actual_geometry G.edges G.positive G.nonloop e

theorem floor_le (G : Input n m) (e : Fin m) : (classBand G e).bottom≤(G.edges.get e).weight := by
  by_contra! bad
  exact (geom G e).lower (.cons ⟨e,_,⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩,bad⟩ (.nil _))

def depth (a w : ℝ≥0) : Nat → Nat
  | 0 => 0
  | k+1 => if BandOracle.step a (k+1)≤w then k+1 else depth a w k

theorem depth_bound (a w : ℝ≥0) (k : Nat) : depth a w k≤k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [depth];split <;> omega

theorem depth_spec {a w : ℝ≥0} (k : Nat) (lo : a≤w)
    (hi : w<2*BandOracle.step a k) :
    BandOracle.step a (depth a w k)≤w ∧ w<2*BandOracle.step a (depth a w k) := by
  induction k with
  | zero => simpa [depth,BandOracle.step] using And.intro lo hi
  | succ k ih =>
    simp only [depth]
    split
    · exact ⟨by assumption,hi⟩
    · rename_i bad
      apply ih
      simpa [BandOracle.step,pow_succ,mul_comm,mul_left_comm,mul_assoc] using lt_of_not_ge bad

def requestLevel (G : Input n m) (ids : List (Fin m)) (e : Fin m) :=
  DictionaryProbe.common G.edges ids (classBand G e) (top G) e

def failed (G : Input n m) (ids : List (Fin m)) (h : Nat) (e : Fin m) : Bool :=
  DictionaryProbe.fails (classBand G e).bottom (G.edges.get e).weight (requestLevel G ids e) h

abbrev Key (G : Input n m) := Fin (count G) × Fin (top G+1)

def group (G : Input n m) (i : Fin m) : Key G :=
  let a := (classBand G i).bottom
  let w := (G.edges.get i).weight
  (bandId G i,⟨depth a w (top G),Nat.lt_succ_of_le (depth_bound ..)⟩)

def octave (G : Input n m) (key : Key G) := BandOracle.step (profile G key.1).bottom key.2.val

theorem failed_window (G : Input n m) {ids : List (Fin m)} (keeps : core G⊆ids.toFinset)
    {h : Nat} {i : Fin m} (miss : failed G ids h i=true) :
    octave G (group G i)≤(G.edges.get i).weight ∧ (G.edges.get i).weight≤2*octave G (group G i) := by
  have test := (DictionaryProbe.fails_iff (floor_le G i) (requestLevel G ids i) h).mp miss
  obtain ⟨_,_,_,_,lev⟩ := DictionaryProbe.actual G.edges ids keeps (geom G i)
  have above : (G.edges.get i).weight ≤ 2^h*(G.edges.get i).weight :=
    le_mul_of_one_le_left zero_le (one_le_pow₀ (by norm_num))
  have bound : BandOracle.step (classBand G i).bottom (requestLevel G ids i)≤
      BandOracle.step (classBand G i).bottom (top G) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) lev) zero_le
  have cap := test.trans_le bound
  have low : (G.edges.get i).weight<BandOracle.step (classBand G i).bottom (top G) := above.trans_lt cap
  obtain ⟨l,u⟩ := depth_spec (top G) (floor_le G i) (low.trans_le (by simp [two_mul]))
  exact ⟨l,u.le⟩

abbrev Bins (G : Input n m) := Vector (List (Fin m)) (count G*(top G+1))

def index (G : Input n m) (k : Key G) : Fin (count G*(top G+1)) :=
  ⟨(top G+1)*k.1.val+k.2.val,calc
    _ < (top G+1)*(k.1.val+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left k.2.isLt _
    _ ≤ _ := by rw [Nat.mul_comm (count G)]; exact Nat.mul_le_mul_left _ k.1.isLt⟩

theorem address_injective (G : Input n m) : Function.Injective (index G) := by
  intro x y eq
  have code : (top G+1)*x.1.val+x.2.val=(top G+1)*y.1.val+y.2.val := congrArg Fin.val eq
  apply Prod.ext
  · apply Fin.ext
    simpa [Nat.mul_add_div (Nat.zero_lt_succ _),Nat.div_eq_of_lt x.2.isLt,Nat.div_eq_of_lt y.2.isLt] using congrArg (·/(top G+1)) code
  · apply Fin.ext
    simpa [Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt,Nat.mod_eq_of_lt y.2.isLt] using congrArg (·%(top G+1)) code

def place (G : Input n m) (ids : List (Fin m)) (h : Nat) (v : Bins G) (i : Fin m) :=
  if failed G ids h i then
    let ix := index G (group G i)
    v.set ix.val (i::v.get ix) ix.isLt
  else v

theorem place_spec (G : Input n m) (ids : List (Fin m)) (h : Nat) (v : Bins G) (i : Fin m) (k : Key G) :
    (place G ids h v i).get (index G k)=if failed G ids h i && decide (group G i=k)
      then i::v.get (index G k) else v.get (index G k) := by
  cases hit : failed G ids h i with
  | false => simp [place,hit]
  | true =>
    by_cases eq : group G i=k
    · have read : (v.set (index G k).val (i :: v.get (index G k))).get (index G k) =
          i :: v.get (index G k) := Vector.getElem_set_self (index G k).isLt
      simp [place, hit, eq, read]
    · let ix := index G (group G i)
      have diff : ix.val ≠ (index G k).val := fun z => eq (address_injective G (Fin.ext z))
      have read : (v.set ix.val (i :: v.get ix)).get (index G k) = v.get (index G k) :=
        Vector.getElem_set_ne ix.isLt (index G k).isLt diff
      simpa [place, hit, eq, ix] using read

def bins (G : Input n m) (ids : List (Fin m)) (h : Nat) (batch : List (Fin m)) : Bins G :=
  batch.foldl (place G ids h) (Vector.replicate _ [])

theorem bin_members (G : Input n m) (ids : List (Fin m)) (h : Nat) (batch : List (Fin m)) (k : Key G) (i : Fin m) :
    i∈(bins G ids h batch).get (index G k) ↔ i∈batch ∧ failed G ids h i=true ∧ group G i=k := by
  have loop (xs : List (Fin m)) (v : Bins G) :
      i∈(xs.foldl (place G ids h) v).get (index G k) ↔
      (i∈xs ∧ failed G ids h i=true ∧ group G i=k) ∨ i∈v.get (index G k) := by
    induction xs generalizing v with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,place_spec]
      by_cases emp : failed G ids h x=true ∧ group G x=k
      · simp [emp.1,emp.2];aesop
      · have nope : (failed G ids h x && decide (group G x=k))=false := by simpa using emp
        simp [nope];aesop
  have blank : (Vector.replicate _ ([] : List (Fin m))).get (index G k) = [] :=
    Vector.getElem_replicate (index G k).isLt
  simpa [bins, blank] using loop batch (Vector.replicate _ [])

def coords (G : Input n m) (k : Key G) := SparseBands.qmap G.edges (profile G k.1).threshold

def images (G : Input n m) (k : Key G) (xs : Finset (Fin m)) :=
  xs.image (PhysicalSpanner.left G.edges (coords G k)) ∪ xs.image (PhysicalSpanner.right G.edges (coords G k))

def selected (G : Input n m) (k : Key G) (xs : Finset (Fin m)) :=
  PhysicalSpanner.selected G.edges (core G) xs (profile G k.1).threshold (images G k xs)

def allKeys (G : Input n m) : List (Key G) :=
  (List.finRange (count G)).flatMap (fun b => (List.finRange (top G+1)).map (fun j => (b,j)))

theorem contains (G : Input n m) (k : Key G) : k∈allKeys G := by
  exact List.mem_flatMap.mpr ⟨k.1,FiniteMetric.member_range _,List.mem_map.mpr ⟨k.2,FiniteMetric.member_range _,rfl⟩⟩

def fresh (G : Input n m) (k : Key G) (v : Bins G) :=
  let xs := v.get (index G k)
  let keep := selected G k xs.toFinset
  xs.filter (fun i => decide (i∈keep))

def next (G : Input n m) (ids : List (Fin m)) (h : Nat) (batch : List (Fin m)) :=
  let v := bins G ids h batch
  (allKeys G).flatMap (fun k => fresh G k v) ++ ids

theorem retained (G : Input n m) (ids : List (Fin m)) (h : Nat) (batch : List (Fin m)) :
    ids.toFinset⊆(next G ids h batch).toFinset := by simp [next]

def detour (_G : Input n m) : ℝ≥0 := (6*(n.log2+1)+1 : Nat)

def allowance (G : Input n m) (ids : List (Fin m)) (h : Nat) (batch : List (Fin m)) :=
  max (detour G) (FiniteMetric.maxOf 0 (batch.map (fun i =>
    2*DictionaryProbe.factor G.edges ids (classBand G i) (top G)*(2^h))))

def Routed (G : Input n m) (ids : List (Fin m)) (K : ℝ≥0) (i : Fin m) :=
  ∃ w, OriginalWalk (PhysicalSpanner.mask G.edges ids.toFinset) (G.edges.get i).left (G.edges.get i).right w ∧
    w≤K*(G.edges.get i).weight

theorem upgrade (G : Input n m) {ids later : List (Fin m)} {a b : ℝ≥0} {i}
    (inc : ids.toFinset⊆later.toFinset) (le : a≤b) (good : Routed G ids a i) : Routed G later b i := by
  obtain ⟨w,path,low⟩ := good
  exact ⟨w,SupportNames.extend G.edges inc path,low.trans (mul_le_mul_of_nonneg_right le zero_le)⟩

theorem spanned (G : Input n m) (ids : List (Fin m)) (inc : core G⊆ids.toFinset)
    (h : Nat) (batch : List (Fin m)) {i} (hit : i∈batch) (miss : failed G ids h i=true) :
    Routed G (next G ids h batch) (detour G) i := by
  have old := retained G ids h batch
  let key := group G i
  let list := (bins G ids h batch).get (index G key)
  let xs := list.toFinset
  let vs := images G key xs
  let chosen := selected G key xs
  have membership {e} (inside : e∈xs) := (bin_members G ids h batch key e).mp (List.mem_toFinset.mp inside)
  have ranges {e} (inside : e∈xs) : octave G key≤(G.edges.get e).weight ∧ (G.edges.get e).weight≤2*octave G key := by
    obtain ⟨_,fail,loc⟩ := membership inside
    simpa only [loc] using failed_window G inc fail
  have own : i∈xs := List.mem_toFinset.mpr ((bin_members G ids h batch key i).mpr ⟨hit,miss,rfl⟩)
  have mass : n*(profile G key.1).threshold≤octave G key := by
    have step : (1:ℝ≥0)≤2^key.2.val := one_le_pow₀ (by norm_num)
    exact (geom G i).mass.trans (le_mul_of_one_le_right zero_le step)
  obtain ⟨isRaw,sparse,routes⟩ := PhysicalSpanner.octave G.edges (core G) xs vs mass (fun e eh => (ranges eh).2)
  have locs : i∈MatchingBatches.inside xs (PhysicalSpanner.left G.edges (coords G key))
      (PhysicalSpanner.right G.edges (coords G key)) vs :=
    mem_filter.mpr ⟨own,mem_union_left _ (mem_image_of_mem _ own),mem_union_right _ (mem_image_of_mem _ own)⟩
  obtain ⟨w,path,cap⟩ := routes i locs
  have inFinal : chosen⊆(next G ids h batch).toFinset := by
    intro e he
    apply List.mem_toFinset.mpr
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨key,contains G key,List.mem_filter.mpr ⟨List.mem_toFinset.mp (isRaw he),decide_eq_true he⟩⟩
  have cardinal : vs.card≤n := by simpa using card_le_univ vs
  have lg := Nat.le_of_succ_le_succ (LocalCosts.bits_mono cardinal)
  have coeff : ((6*(vs.card.log2+1)+1:Nat):ℝ≥0)≤detour G := by unfold detour;exact_mod_cast (show 6*(vs.card.log2+1)+1≤6*(n.log2+1)+1 by omega)
  exact ⟨w,SupportNames.extend G.edges (union_subset (inc.trans old) inFinal) path,
    cap.trans (mul_le_mul' coeff (ranges own).1)⟩

theorem acquired (G : Input n m) (ids : List (Fin m)) (inc : core G⊆ids.toFinset)
    (h : Nat) (batch : List (Fin m)) {i} (hit : i∈batch) :
    Routed G (next G ids h batch) (allowance G ids h batch) i := by
  let r := G.edges.get i
  let B := classBand G i
  let K : ℝ≥0 := 2^h
  have old := retained G ids h batch
  by_cases miss : failed G ids h i=true
  · exact upgrade G Subset.rfl (le_max_left ..) (spanned G ids inc h batch hit miss)
  · have ok : DictionaryProbe.radius G.edges ids B (top G) i≤K*r.weight := by
      apply le_of_not_gt
      intro violates
      exact miss ((DictionaryProbe.fails_iff (floor_le G i) (requestLevel G ids i) h).mpr violates)
    obtain ⟨w,path,low,_,_⟩ := DictionaryProbe.actual G.edges ids inc (geom G i)
    have available : 2*DictionaryProbe.factor G.edges ids B (top G)*K≤allowance G ids h batch := by
      let f (j : Fin m) := 2*DictionaryProbe.factor G.edges ids (classBand G j) (top G)*(2:ℝ≥0)^h
      have atSlot : f i≤FiniteMetric.maxOf 0 (batch.map f) := FiniteMetric.item_le _ (List.mem_map.mpr ⟨i,hit,rfl⟩)
      exact atSlot.trans (le_max_right (detour G) _)
    refine ⟨w,SupportNames.extend G.edges old path,low.trans ?_⟩
    calc
      2*DictionaryProbe.factor G.edges ids B (top G)*DictionaryProbe.radius G.edges ids B (top G) i ≤
          2*DictionaryProbe.factor G.edges ids B (top G)*(K*r.weight) := mul_le_mul_of_nonneg_left ok zero_le
      _ = (2*DictionaryProbe.factor G.edges ids B (top G)*K)*r.weight := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right available zero_le

structure Stage (m : Nat) where
  ids : List (Fin m)
  bound : ℝ≥0

def step (G : Input n m) (h : Nat) (s : Stage m) (batch : List (Fin m)) : Stage m :=
  ⟨next G s.ids h batch,max s.bound (allowance G s.ids h batch)⟩

def execute (G : Input n m) (h : Nat) (s : Stage m) (batches : List (List (Fin m))) :=
  batches.foldl (step G h) s

theorem trace (G : Input n m) (h : Nat) (s : Stage m) (safe : core G⊆s.ids.toFinset) (batches : List (List (Fin m))) :
    let out := execute G h s batches
    s.ids.toFinset⊆out.ids.toFinset ∧ s.bound≤out.bound ∧
      ∀ b∈batches, ∀ i∈b, Routed G out.ids out.bound i := by
  induction batches generalizing s with
  | nil => simp [execute]
  | cons b bs ih =>
    have keep := retained G s.ids h b
    let middle := step G h s b
    obtain ⟨sub,rate,all⟩ := ih middle (safe.trans keep)
    refine ⟨keep.trans sub,(le_max_left ..).trans rate,?_⟩
    intro job hj i hi
    rcases List.mem_cons.mp hj with rfl | later
    · exact upgrade G sub ((le_max_right ..).trans rate) (acquired G s.ids safe h _ hi)
    · exact all job later i hi

end
end UndirectedSSSP.DictionaryRun
