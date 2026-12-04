import NativeBranchSchedule

/-! Chronology of the actual small-branch dispatch. A site has a
registered first tick covering its distance. Strictly earlier services
suffice for exterior relaxations. The distance and tick below are
proof witnesses; constructing the calendar does not use either. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchServiceOrder
open scoped NNReal
open LocalArms (Uses)
open NativeBranchCalendarGeometry (Geometry radius length)
variable {n m h : Nat} (G : Geometry n m h)
set_option quotPrecheck false
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "win" => (NativeBranchWindows.windows G).get
local notation "ri" => NativeBranchRanks.rIndex G
local notation "li" => NativeBranchRanks.lIndex G
local notation "rad" => radius G
local notation "len" => length G
local notation "base" => NativeBranchTables.base G
local notation "agenda" => NativeBranchAgenda.rows G
local notation "port" => (NativeBranchSchedule.ports G).get
local notation "owner" => NativeBranchSchedule.region G
local notation "time" => NativeBranchSchedule.time G
local notation "rank" => (NativeBranchSchedule.schedule G).2.owner.get

structure Serves (x : Fin n) (d : ℝ≥0) (e : Fin (agenda).length) : Prop where
  region : owner e=comp x
  due : 32*d≤time e
  widthRank : ((NativeBranchSchedule.table G).get e).position.rank.val=(win x).lowRank
  beforeEnd : time e≤32*(win x).stop
  delay : time e<32*d+(win x).low ∨ (win x).low=0 ∧ time e=0

private theorem last_tick (x : Fin n) (pos : 0<rad x) :
    (NativeBranchBarriers.last (win x):ℝ≥0)*(win x).low=32*(win x).stop := by
  have levels := (NativeBranchRanks.length_places G x pos).1
  have eq : li x+1-ri x+ri x=li x+1 := by omega
  rw [NativeBranchWindows.numbered G pos]
  simp only [NativeBranchBarriers.last,Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc 32*2^(li x+1-ri x)*(base (comp x)*2^(ri x)) = 32*(base (comp x)*(2^(li x+1-ri x)*2^(ri x))) := by ring
       _ = _ := by rw [←pow_add,eq]

private theorem tick (x : Fin n) (pos : 0<rad x) (j : Nat) (fits : j≤NativeBranchBarriers.last (win x)) :
    ∃e : Fin (agenda).length,owner e=comp x ∧ time e=j*(win x).low ∧ ((NativeBranchSchedule.table G).get e).position.rank.val=(win x).lowRank := by
  let b := (comp x,ri x)
  let y := NativeBranchBoxes.pick G b
  obtain ⟨found,large⟩ := NativeBranchBoxes.covers G x pos
  obtain ⟨cc,rr,p⟩ := NativeBranchBoxes.located G found
  have nc := NativeBranchWindows.numbered G (x:=y) p
  have nx := NativeBranchWindows.numbered G pos
  have low : (win y).low=(win x).low := by
    rw [nc,nx]
    change base (comp y)*2^(ri y)=base (comp x)*2^(ri x)
    rw [cc,rr]
  have eq : (win y).lowRank=(win x).lowRank := by rw [nc,nx]; exact rr
  have bound : j<NativeBranchPayments.count G y := by
    apply lt_of_le_of_lt fits
    change 32 <<< ((win x).endRank-(win x).lowRank)<32*2^((win y).endRank-(win y).lowRank)+1
    rw [Nat.shiftLeft_eq,eq]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right large _)))
  obtain ⟨e,read⟩ := List.mem_iff_get.mp (NativeBranchAgenda.tick_row G (b:=b) found bound)
  have named : (NativeBranchSchedule.table G).get e=NativeBranchAgenda.stamp n b.1 b.2 j (j*(win y).low) := read
  refine ⟨e,congrArg NativeBranchAgenda.Row.part named,(congrArg NativeBranchAgenda.Row.time named).trans (congrArg ((j:ℝ≥0)*·) low),?_⟩
  rw [named,nx]
  exact Nat.min_eq_left (NativeBranchAgenda.rank_bound G found)

theorem scheduled {x : Fin n} {d : ℝ≥0} (lo : rad x≤d) (hi : d≤len x) :
    ∃ e,Serves G x d e := by
  by_cases z : rad x=0
  · have empty := NativeBranchWindows.empty G z
    have small := (NativeBranchComponents.span G x).2
    rw [z,mul_zero] at small
    obtain rfl : d=0 := le_antisymm (hi.trans small) zero_le
    obtain ⟨e,read⟩ := List.mem_iff_get.mp (NativeBranchAgenda.zero_row G (comp x))
    have named : (NativeBranchSchedule.table G).get e=NativeBranchAgenda.zero (comp x) := read
    have eq : time e=0 := congrArg NativeBranchAgenda.Row.time named
    refine ⟨e,congrArg NativeBranchAgenda.Row.part named,by simp [eq],?_,by rw [empty,eq]; simp,.inr ⟨by rw [empty],eq⟩⟩
    rw [named,empty]
    rfl
  have positive : 0<rad x := lt_of_le_of_ne zero_le (Ne.symm z)
  obtain ⟨_,ceil,strict,_⟩ := NativeBranchWindows.brackets G positive
  let q := (win x).low
  have good : 0<q := by
    by_contra! no
    change rad x<2*q at ceil
    rw [le_antisymm no zero_le,mul_zero] at ceil
    exact positive.asymm ceil
  let j := ⌈32*d/q⌉₊
  have high : j≤NativeBranchBarriers.last (win x) := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ good).mpr
    rw [show (NativeBranchBarriers.last (win x):ℝ≥0)*q=_ from last_tick G x positive]
    exact mul_le_mul_of_nonneg_left (hi.trans strict.le) zero_le
  obtain ⟨e,c,t,width⟩ := tick G x positive j high
  refine ⟨e,c,?_,width,?_,.inl ?_⟩ <;> rw [t]
  · exact (div_le_iff₀ good).mp (Nat.le_ceil (32*d/q))
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast high) (zero_le : 0≤q)).trans_eq (last_tick G x positive)
  · have le := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0≤32*d/q from zero_le)) good
    rw [add_mul,div_mul_cancel₀ _ good.ne',one_mul] at le
    exact le

private theorem backwards {x y : Fin (agenda).length} (region : owner x=owner y) (le : time x≤time y) : rank y≤rank x := by
  rcases le.lt_or_eq with strict|same
  · exact (NativeBranchSchedule.local_order G region strict).le
  · exact ((NativeBranchSchedule.classes G x y).mpr ⟨region,same⟩).symm.le

private theorem bridge {x y : Fin n} {i : Fin m} (edge : Uses G.edges x i y) (apart : comp x≠comp y)
    (gap : (win x).stop<(win y).low) : ((port x).2,(port y).1)∈NativeBranchSchedule.links G := by
  obtain ⟨row,read,_,orient⟩ := edge
  obtain rfl := Option.some.inj read
  apply List.mem_filterMap.mpr
  refine ⟨i,FiniteMetric.member_range i,?_⟩
  rcases orient with ⟨l,r⟩|⟨l,r⟩
  · unfold NativeBranchComponents.comparisonAt at apart
    simp only [l,r,NativeBranchSchedule.bridge,ite_eq_right apart,ite_eq_left gap]
  · have no : ¬(win y).stop<(win x).low := by
      have nested (v : Fin n) : (win v).low≤(win v).stop := by
        by_cases z : rad v=0
        · rw [NativeBranchWindows.empty G z]
        · obtain ⟨a,_,b,_⟩ := NativeBranchWindows.brackets G (lt_of_le_of_ne zero_le (Ne.symm z))
          exact a.trans ((NativeBranchComponents.span G v).1.trans b.le)
      exact ((nested x).trans_lt (gap.trans_le (nested y))).not_gt
    unfold NativeBranchComponents.comparisonAt at apart
    simp only [l,r,NativeBranchSchedule.bridge,ite_eq_right (Ne.symm apart),ite_eq_right no]

theorem prior {x y : Fin n} {i : Fin m} (edge : Uses G.edges x i y) {dx dy : ℝ≥0}
    {a b : Fin (agenda).length} (sender : Serves G x dx a) (targetRegion : owner b=comp y) (targetDue : 32*dy≤time b)
    (upper : dy≤len y) (lower : rad y≤dy) (tight : dx+(G.edges.get i).weight≤dy)
    (paid : (win x).low+(win y).low≤32*(G.edges.get i).weight)
    (live : 0<(G.edges.get i).weight ∨ 0<(win x).low) : rank b<rank a := by
  by_cases same : comp x=comp y
  · apply NativeBranchSchedule.local_order G (sender.region.trans (same.trans targetRegion.symm))
    rcases sender.delay with delay|⟨empty,zero⟩
    · have charge : (win x).low≤32*(G.edges.get i).weight := (le_add_of_nonneg_right zero_le).trans paid
      have tt := mul_le_mul_of_nonneg_left tight (show (0:ℝ≥0)≤32 by norm_num)
      rw [mul_add] at tt
      exact delay.trans_le ((add_le_add le_rfl charge).trans (tt.trans targetDue))
    · have pos := live.resolve_right (by rw [empty]; exact lt_irrefl _)
      rw [zero]
      have positive : 0<dy := (pos.trans_le (le_add_of_nonneg_left (zero_le : 0≤dx))).trans_le tight
      exact (mul_pos (by norm_num) positive).trans_le targetDue
  · have gap := (NativeBranchWindows.barriers G edge same).resolve_right (fun wrong =>
      (le_add_of_nonneg_left (zero_le : 0≤dx)).trans (tight.trans upper) |>.not_gt wrong.2)
    obtain ⟨oa,ob,ta,tb⟩ := NativeBranchSchedule.port_reads G x
    obtain ⟨oc,_,tc,_⟩ := NativeBranchSchedule.port_reads G y
    have left := backwards G (sender.region.trans ob.symm) (sender.beforeEnd.trans_eq tb.symm)
    have right := backwards G (oc.trans targetRegion.symm)
      (tc.trans_le ((mul_le_mul_of_nonneg_left ((NativeBranchWindows.low_le G y).trans lower) zero_le).trans targetDue))
    exact right.trans_lt ((NativeBranchSchedule.bridge_order G (bridge G edge same gap.1)).trans_le left)

/-- The capped interpreter uses the left endpoint of the half-open cell.
The low barrier and the first physical service both occur on this grid. -/
structure Cell (x : Fin n) (d : ℝ≥0) (e : Fin (agenda).length) : Prop where
  region : owner e=comp x
  left : time e≤32*d
  high : 32*d<time e+(win x).low ∨ (win x).low=0 ∧ time e=0
  barrier : 32*(win x).low≤time e
  beforeEnd : time e≤32*(win x).stop
  widthRank : ((NativeBranchSchedule.table G).get e).position.rank.val=(win x).lowRank

theorem cell {x : Fin n} {d : ℝ≥0} (lo : rad x≤d) (hi : d≤len x) :
    ∃e,Cell G x d e := by
  by_cases z : rad x=0
  · obtain ⟨e,s⟩ := scheduled G lo hi
    have low : (win x).low=0 := by rw [NativeBranchWindows.empty G z]
    have timeEq : time e=0 := by
      have bound := s.beforeEnd
      rw [NativeBranchWindows.empty G z] at bound
      exact le_antisymm (by simpa using bound) zero_le
    exact ⟨e,s.region,timeEq ▸ zero_le,.inr ⟨low,timeEq⟩,by simp [low,timeEq],s.beforeEnd,s.widthRank⟩
  have pos := lt_of_le_of_ne zero_le (Ne.symm z)
  obtain ⟨floor_,upper,strict,_⟩ := NativeBranchWindows.brackets G pos
  let q := (win x).low
  have good : 0<q := by
    by_contra! no
    change rad x<2*q at upper
    rw [le_antisymm no zero_le,mul_zero] at upper
    exact pos.asymm upper
  let j := ⌊32*d/q⌋₊
  have left : (j:ℝ≥0)*q≤32*d := (le_div_iff₀ good).mp (Nat.floor_le zero_le)
  have right : 32*d<(j:ℝ≥0)*q+q := by
    have hit := (div_lt_iff₀ good).mp (Nat.lt_floor_add_one (32*d/q))
    simpa only [add_mul,one_mul] using hit
  have lb : 32≤j := by
    apply Nat.le_floor
    apply (le_div_iff₀ good).mpr
    exact mul_le_mul_of_nonneg_left (floor_.trans lo) zero_le
  have bound : j≤NativeBranchBarriers.last (win x) := by
    have whole := mul_le_mul_of_nonneg_left (hi.trans strict.le) (show (0:ℝ≥0)≤32 by norm_num)
    rw [←last_tick G x pos] at whole
    exact_mod_cast (le_of_mul_le_mul_right (left.trans whole) good)
  obtain ⟨e,cc,at_,level⟩ := tick G x pos j bound
  refine ⟨e,cc,at_ ▸ left,.inl (at_ ▸ right),?_,?_,level⟩
  · rw [at_]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast lb) zero_le
  · exact (at_ ▸ left).trans (mul_le_mul_of_nonneg_left (hi.trans strict.le) zero_le)

theorem cell_prior {x y : Fin n} {i : Fin m} (edge : Uses G.edges x i y) {dx dy : ℝ≥0}
    {a b : Fin (agenda).length} (sender : Cell G x dx a) (target : Cell G y dy b)
    (upper : dy≤len y) (tight : dx+(G.edges.get i).weight≤dy)
    (paid : (win x).low+(win y).low≤32*(G.edges.get i).weight) (positive : 0<rad y) : rank b<rank a := by
  by_cases same : comp x=comp y
  · apply NativeBranchSchedule.local_order G (sender.region.trans (same.trans target.region.symm))
    have high := target.high.resolve_right (fun bad => by
      have cover := (NativeBranchWindows.brackets G positive).2.1
      rw [bad.1,mul_zero] at cover
      exact positive.asymm cover)
    have step := mul_le_mul_of_nonneg_left tight (show (0:ℝ≥0)≤32 by norm_num)
    rw [mul_add] at step
    have fee : (win y).low≤32*(G.edges.get i).weight := (le_add_of_nonneg_left zero_le).trans paid
    exact lt_of_add_lt_add_right (((add_le_add sender.left fee).trans step).trans_lt high)
  · have gap := (NativeBranchWindows.barriers G edge same).resolve_right (fun wrong =>
      (le_add_of_nonneg_left (zero_le : 0≤dx)).trans (tight.trans upper) |>.not_gt wrong.2)
    obtain ⟨_,ob,_,tb⟩ := NativeBranchSchedule.port_reads G x
    obtain ⟨oc,_,tc,_⟩ := NativeBranchSchedule.port_reads G y
    have left := backwards G (sender.region.trans ob.symm) (sender.beforeEnd.trans_eq tb.symm)
    have right := backwards G (oc.trans target.region.symm) (tc.trans_le target.barrier)
    exact right.trans_lt ((NativeBranchSchedule.bridge_order G (bridge G edge same gap.1)).trans_le left)

end UndirectedSSSP.NativeBranchServiceOrder
