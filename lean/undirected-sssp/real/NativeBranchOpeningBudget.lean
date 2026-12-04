import NativeBranchPieceAccess

/-! Normalize the opening credits of the actual packet scanner by the
width of each packet. Every atom reserve occurs once and each registered
adjacent route occurs at most twice in the initial banks. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchOpeningBudget
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows Packet key)
open NativeBranchGapBills (width roster active)
open NativeBranchDispatch (Atom atom representative)
open NativeBranchPieceChildren (build)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "win" => (NativeBranchWindows.windows G).get
local notation "comp" => NativeBranchComponents.comparisonAt G

def unit (r : Packet P) := width P (key P r)/32

def price (x : Fin n) := (NativeBranchReserves.table P).get (atom P x)/NativeBranchReserves.unit P (atom P x)

theorem scale {r : Packet P} (seen : r∈rows P) (x : Fin n) (listed : x∈r.2.sites) :
    NativeBranchReserves.unit P (atom P x)=unit P r ∧ 0<unit P r := by
  obtain ⟨rep,id,pos⟩ := (NativeBranchPieceCalendars.members P seen x).mp listed
  let b := key P r
  have p : NativeBranchPieces.piece P x=b.1 := congrArg Prod.fst id
  have c : comp x=comp (NativeBranchPieces.root P b.1) := NativeBranchPieces.compared P (p.trans ((NativeRadialSCC.valid _).root b.1).symm)
  have w := NativeBranchWindows.numbered G pos
  have rank : (win x).lowRank=b.2 := congrArg Prod.snd id
  rw [w] at rank
  have same : (win x).low=width P b := by
    rw [w]
    change NativeBranchTables.base G (comp x)*2^(NativeBranchRanks.rIndex G x)=_
    rw [c,show NativeBranchRanks.rIndex G x=b.2 from rank]
    rfl
  refine ⟨?_,?_⟩
  · unfold NativeBranchReserves.unit unit
    rw [rep,same]
  · apply div_pos _ (by norm_num)
    rw [←same,w]
    exact mul_pos (NativeBranchTables.positive_base G x pos) (pow_pos (by norm_num) _)

private theorem listSum {A : Type*} (xs : List A) (f : A→ℝ) :
    (∑i : Fin xs.length,f (xs.get i))=(xs.map f).sum := by
  let g (i : Fin xs.length) := f (xs.get i)
  have eq : ((List.finRange xs.length).map g).sum=∑i,g i := by
    rw [←List.sum_toFinset _ (List.nodup_finRange xs.length),List.toFinset_finRange]
  change (∑i,g i)=_
  rw [←eq,List.finRange,List.map_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map xs f)

theorem initial {r : Packet P} (seen : r∈rows P) :
    NativeGapRelease.bank (build P r) (unit P r:ℝ) (Vector.replicate _ false)/(unit P r:ℝ)≤
      2*(r.2.sites.map (fun x => (price P x:ℝ)+2)).sum+
      2*(NativeBranchGapCharges.pairs (NativeBranchGapDistances.quote P) (roster P (key P r))/(unit P r):ℝ≥0) := by
  let u := (unit P r:ℝ)
  have up : 0<u := by exact_mod_cast (scale P seen r.2.first List.mem_cons_self).2
  have raw := NativeGapRelease.initial_budget (build P r) u up
  have each (i : Fin (r.2.tail.length+1)) :
      ((build P r).reserve.get i+2*u)/u=(price P (r.2.sites.get i):ℝ)+2 := by
    let x := r.2.sites.get i
    have rate := (scale P seen x (List.get_mem r.2.sites i)).1
    rw [NativeBranchPieceChildren.reserve,add_div,show 2*u/u=2 from mul_div_cancel_right₀ 2 up.ne']
    apply congrArg (·+2)
    change ((NativeBranchReserves.table P).get (atom P x):ℝ)/u=↑((NativeBranchReserves.table P).get (atom P x)/NativeBranchReserves.unit P (atom P x))
    rw [rate]
    rfl
  have bound := div_le_div_of_nonneg_right raw up.le
  have sumDiv (f : Fin (r.2.tail.length+1)→ℝ) : (∑i,f i)/u=∑i,f i/u := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [add_div,mul_div_assoc,mul_div_assoc,sumDiv,NativeBranchPieceChildren.gap] at bound
  rw [NativeBranchPieceCalendars.ordering P seen] at bound
  have terms := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => each i)
  rw [terms] at bound
  rw [←listSum r.2.sites (fun x => (price P x:ℝ)+2)]
  exact bound

def credit (r : Packet P) := NativeGapRelease.bank (build P r) (unit P r:ℝ) (Vector.replicate _ false)/(unit P r:ℝ)

private theorem keys : ((rows P).map (key P)).toFinset⊆active P := by
  intro k present
  obtain ⟨r,seen,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp present)
  have listed : r.2.first∈roster P (key P r) := NativeBranchPieceCalendars.ordering P seen ▸ (List.mem_cons_self : r.2.first∈r.2.sites)
  have yes := List.mem_filter.mp listed
  obtain ⟨name,pos⟩ := of_decide_eq_true yes.2
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r.2.first,List.mem_filter.mpr ⟨yes.1,decide_eq_true pos⟩,name⟩)

private theorem gaps : ((rows P).map (fun r => NativeBranchGapCharges.pairs (NativeBranchGapDistances.quote P)
    (roster P (key P r))/(unit P r))).sum≤256*(n:ℝ≥0) := by
  let pay := fun b => NativeBranchGapCharges.pairs (NativeBranchGapDistances.quote P) (roster P b)/(width P b/32)
  have bound := (Finset.sum_le_sum_of_subset_of_nonneg (f:=pay) (keys P) (fun _ _ _ => zero_le)).trans (NativeBranchGapBills.total P)
  rw [List.sum_toFinset _ (NativeBranchPieceEvents.unique P),List.map_map] at bound
  exact bound

private theorem representatives : ((rows P).flatMap (fun r => r.2.sites.map (atom P))).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro r seen
    apply (List.pairwise_map.mpr _)
    apply (NativeBranchPieceAccess.order P r seen).imp_of_mem
    intro u v hu hv different eq
    have urep := ((NativeBranchPieceCalendars.members P seen u).mp hu).1
    have vrep := ((NativeBranchPieceCalendars.members P seen v).mp hv).1
    exact different (urep.symm.trans ((congrArg (representative P) eq).trans vrep))
  · apply (List.pairwise_map.mp (NativeBranchPieceEvents.unique P)).imp_of_mem
    intro r s seen other diff
    apply List.disjoint_left.mpr
    intro a ar as_
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp ar
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp as_
    have a := (NativeBranchPieceCalendars.members P seen x).mp hx
    have b := (NativeBranchPieceCalendars.members P other y).mp hy
    have eq := a.1.symm.trans ((congrArg (representative P) (ex.trans ey.symm)).trans b.1)
    exact diff (a.2.1.symm.trans (eq ▸ b.2.1))

private theorem reserves : ((rows P).map (fun r => (r.2.sites.map (fun x => (price P x:ℝ)+2)).sum)).sum≤4*(n:ℝ) := by
  let ls := (rows P).flatMap (fun r => r.2.sites.map (atom P))
  let pay (a : Atom P) := (((NativeBranchReserves.table P).get a/NativeBranchReserves.unit P a:ℝ≥0):ℝ)+2
  have all : (∑a∈ls.toFinset,pay a)≤∑a : Atom P,pay a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => add_nonneg (NNReal.coe_nonneg _) (by norm_num))
  have mass : (∑a : Atom P,((NativeBranchReserves.table P).get a/NativeBranchReserves.unit P a:ℝ≥0):ℝ)≤2*(n:ℝ) := by
    exact_mod_cast NativeBranchReserves.total P
  have size : Fintype.card (Atom P)≤n := by
    let root := representative P
    have inj : Function.Injective root := fun a b e => ((NativeRadialSCC.valid _).root a).symm.trans ((congrArg (atom P) e).trans ((NativeRadialSCC.valid _).root b))
    simpa using Fintype.card_le_of_injective root inj
  have overhead : (∑_a : Atom P,(2:ℝ))≤2*n := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    nlinarith [show (Fintype.card (Atom P):ℝ)≤n by exact_mod_cast size]
  have full : (∑a : Atom P,pay a)≤4*(n:ℝ) := by
    dsimp only [pay]
    rw [Finset.sum_add_distrib]
    linarith
  have paid := all.trans full
  rw [List.sum_toFinset _ (representatives P)] at paid
  have unfoldSum (xs : List (Packet P)) : (xs.flatMap (fun r => (r.2.sites.map (atom P)).map pay)).sum=
      (xs.map (fun r => (r.2.sites.map (fun x => (price P x:ℝ)+2)).sum)).sum := by
    induction xs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih,List.map_map]
      rfl
  rw [List.map_flatMap] at paid
  exact (unfoldSum _).symm ▸ paid

theorem total : ((rows P).map (credit P)).sum≤520*(n:ℝ) := by
  let parts := rows P
  let a (r : Packet P) := (r.2.sites.map (fun x => (price P x:ℝ)+2)).sum
  let b (r : Packet P) := (NativeBranchGapCharges.pairs (NativeBranchGapDistances.quote P) (roster P (key P r))/(unit P r):ℝ≥0)
  have each (ls : List (Packet P)) (inside : ls⊆parts) : (ls.map (credit P)).sum≤2*(ls.map a).sum+2*((ls.map b).sum:ℝ) := by
    induction ls with
    | nil => simp
    | cons p ps ih =>
      have z := ih (fun _ h => inside (List.mem_cons_of_mem _ h))
      have use_ := initial P (inside List.mem_cons_self)
      change credit P p≤2*a p+2*(b p:ℝ) at use_
      simp only [List.map_cons,List.sum_cons,NNReal.coe_add]
      linarith
  have credits := each parts (fun _ h => h)
  have charge : ((parts.map b).sum:ℝ)≤256*(n:ℝ) := by exact_mod_cast gaps P
  have space : (parts.map a).sum≤4*(n:ℝ) := reserves P
  linarith

end UndirectedSSSP.NativeBranchOpeningBudget
