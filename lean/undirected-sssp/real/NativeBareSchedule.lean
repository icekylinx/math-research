import NativeBareBarriers
import NativeTimeCondensation
import NativeGroupedSlots

/-! The fine bare quotient's literal sparse chronological schedule.
All local ticks and all low-to-high original-row precedences use direct
integer handles. A single SCC pass coalesces equal component times and
places every increasing arc in strict sink-first order. -/
noncomputable section
namespace UndirectedSSSP.NativeBareSchedule

open scoped NNReal BigOperators
open LocalArms (Uses)
open NativeBareAgenda (Row)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "M" => (ReferenceRadialAuxiliary.compile out eta positive).size
local notation "parts" => NativeBareComponents.comparison out eta positive limit nonzero
local notation "Block" => NativeBareTables.Block out eta positive limit nonzero
local notation "win" => (NativeBareWindows.windows out eta positive limit nonzero).get
local notation "comp" => NativeBareComponents.comparisonAt out eta positive limit nonzero
local notation "base" => NativeBareTables.base out eta positive limit nonzero
local notation "agenda" => NativeBareAgenda.rows out eta positive limit nonzero
local notation "N" => (agenda).length
local notation "bare" => (F).bare
local notation "E" => NativeBareMetrics.rows out eta positive limit nonzero
local notation "raw" => (NativeBareBarriers.handles out eta positive limit nonzero).get

def table : Vector (Row (parts).1 Q) N := ⟨(agenda).toArray,by simp⟩
local notation "rows" => (table out eta positive limit nonzero).get

def region (x : Fin N) := (rows x).part
def time (x : Fin N) := (rows x).time
local notation "owner" => region out eta positive limit nonzero
local notation "price" => time out eta positive limit nonzero

private theorem valued (x : Fin N) : price x=base (owner x)*(NativeDyadicTicks.value (rows x).position : ℝ≥0) := by
  apply NativeBareAgenda.physical out eta positive limit nonzero
  change (agenda).toArray[x.val]∈agenda
  exact List.get_mem (agenda) x

def ids :=
  let tab := table out eta positive limit nonzero
  NativeDyadicTicks.order (fun x : Fin N => (tab.get x).position) (List.finRange N)
local notation "seq" => ids out eta positive limit nonzero

def chains := let tab := table out eta positive limit nonzero
  BusinessIndex.bucketed (fun x : Fin N => some (tab.get x).part) (seq)
local notation "byPart" => chains out eta positive limit nonzero

theorem partition : NativeTimeCondensation.Partition (byPart) owner := by
  intro x j
  change x∈(BusinessIndex.bucketed (fun i => some (owner i)) (seq)).get j ↔ _
  rw [BusinessIndex.bucketed_at,List.mem_filter]
  simp only [Option.some.injEq,decide_eq_true_eq,ids,(NativeDyadicTicks.perm _ _).mem_iff,FiniteMetric.member_range,true_and]

theorem increasing : NativeTimeCondensation.Increasing price (byPart) := by
  intro c
  change (BusinessIndex.bucketed (fun i => some (owner i)) (seq)).get c |>.Pairwise _
  rw [BusinessIndex.bucketed_at]
  have sort := (NativeDyadicTicks.sorted (fun x : Fin N => (rows x).position) (List.finRange N)).filter (fun i => decide (some (owner i)=some c))
  apply sort.imp_of_mem
  intro a b ap bp le
  have ac : owner a=c := Option.some.inj (of_decide_eq_true (List.mem_filter.mp ap).2)
  have bc : owner b=c := Option.some.inj (of_decide_eq_true (List.mem_filter.mp bp).2)
  rw [valued,valued,ac,bc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast le) zero_le

private theorem bounds (x : Fin Q) : (raw x).1<N ∧ (raw x).2<N := by
  obtain ⟨_,_,a,b,_⟩ := NativeBareBarriers.reads out eta positive limit nonzero x
  exact ⟨(List.getElem?_eq_some_iff.mp a).choose,(List.getElem?_eq_some_iff.mp b).choose⟩

def ports : Vector (Fin N × Fin N) Q :=
  let handles := NativeBareBarriers.handles out eta positive limit nonzero
  Vector.ofFn (fun x : Fin Q => (⟨(handles.get x).1,(bounds out eta positive limit nonzero x).1⟩,
    ⟨(handles.get x).2,(bounds out eta positive limit nonzero x).2⟩))
local notation "port" => (ports out eta positive limit nonzero).get

theorem port_reads (x : Fin Q) : owner (port x).1=comp x ∧ owner (port x).2=comp x ∧
    price (port x).1=32*(win x).low ∧ price (port x).2=32*(win x).stop := by
  have p : port x=(⟨(raw x).1,(bounds out eta positive limit nonzero x).1⟩,⟨(raw x).2,(bounds out eta positive limit nonzero x).2⟩) := Vector.getElem_ofFn x.isLt
  obtain ⟨a,b,ac,bc,ap,bp,av,bv⟩ := NativeBareBarriers.reads out eta positive limit nonzero x
  have l : rows (port x).1=a := by
    rw [p]; exact (List.getElem?_eq_some_iff.mp ac).choose_spec
  have r : rows (port x).2=b := by
    rw [p]; exact (List.getElem?_eq_some_iff.mp bc).choose_spec
  exact ⟨(congrArg Row.part l).trans ap,(congrArg Row.part r).trans bp,(congrArg Row.time l).trans av,(congrArg Row.time r).trans bv⟩

def bridge {z c d : Nat} (owners : Vector (Fin c) z) (windows : Vector NativeBareWindows.Window z)
    (ports : Vector (Fin d × Fin d) z) (x y : Fin z) : Option (Fin d × Fin d) :=
  if owners.get x=owners.get y then none else
    if (windows.get x).stop<(windows.get y).low then some ((ports.get x).2,(ports.get y).1)
    else some ((ports.get y).2,(ports.get x).1)

def links :=
  let r := E
  let cs := (parts).2.owner
  let w := NativeBareWindows.windows out eta positive limit nonzero
  let pt := ports out eta positive limit nonzero
  (List.finRange M).filterMap (fun i => let e := r.get i
    bridge cs w pt e.left e.right)
local notation "gaps" => links out eta positive limit nonzero

theorem jumps : NativeTimeCondensation.Jumps price (gaps) := by
  intro e found
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp found
  let x := ((E).get i).left
  let y := ((E).get i).right
  have uses : Uses bare x i y := by
    change Uses bare (((E).get i).left) i (((E).get i).right)
    rw [NativeBareMetrics.rows_eq]
    exact ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  change (if comp x=comp y then none else if (win x).stop<(win y).low then some ((port x).2,(port y).1) else some ((port y).2,(port x).1))=some e at hit
  by_cases same : comp x=comp y
  · simp [same] at hit
  rw [ite_eq_right same] at hit
  obtain ⟨_,_,xl,xe⟩ := port_reads out eta positive limit nonzero x
  obtain ⟨_,_,yl,ye⟩ := port_reads out eta positive limit nonzero y
  by_cases lt : (win x).stop<(win y).low
  · obtain rfl := Option.some.inj ((ite_eq_left lt).symm.trans hit)
    change price (port x).2<price (port y).1
    rw [xe,yl]
    exact mul_lt_mul_of_pos_left lt (by norm_num)
  · obtain rfl := Option.some.inj ((ite_eq_right lt).symm.trans hit)
    change price (port y).2<price (port x).1
    rw [ye,xl]
    have gap := NativeBareWindows.barriers out eta positive limit nonzero uses same
    exact mul_lt_mul_of_pos_left ((gap.resolve_left (fun a => lt a.1)).1) (by norm_num)

def schedule :=
  let tab := table out eta positive limit nonzero
  NativeTimeCondensation.schedule (fun i => (tab.get i).time) (byPart) (gaps)
local notation "label" => (schedule out eta positive limit nonzero).2.owner.get

theorem classes (x y : Fin N) : label x=label y ↔ owner x=owner y ∧ price x=price y :=
  NativeTimeCondensation.classes price (byPart) (gaps) owner (partition _ _ _ _ _) (increasing _ _ _ _ _) (jumps _ _ _ _ _) x y

theorem local_order {x y : Fin N} (same : owner x=owner y) (lt : price x<price y) : label y<label x :=
  NativeTimeCondensation.before price (byPart) (gaps) owner (partition _ _ _ _ _) (increasing _ _ _ _ _) (jumps _ _ _ _ _)
    (NativeTimeCondensation.component_path price (byPart) (gaps) owner (partition _ _ _ _ _) (increasing _ _ _ _ _) same lt.le) lt

theorem bridge_order {p : Fin N × Fin N} (emitted : p∈gaps) : label p.2<label p.1 := by
  apply NativeTimeCondensation.before price (byPart) (gaps) owner (partition _ _ _ _ _) (increasing _ _ _ _ _) (jumps _ _ _ _ _) _ (jumps _ _ _ _ _ p emitted)
  exact .cons ⟨NativeTimeCondensation.arc p.1 p.2,List.mem_append_right _ (List.mem_map.mpr ⟨p,emitted,rfl⟩),rfl,rfl⟩ (.nil _)

theorem work : NativeRadialSCC.traversalWork (NativeTimeCondensation.edges price (byPart) (gaps))≤3220*Q+2*M := by
  have total := NativeGroupedSlots.bucket_mass (fun x : Fin N => some (owner x)) (seq)
  change (∑ c : Block,((byPart).get c).length)≤(seq).length at total
  have localSum : ((List.finRange (parts).1).map (fun i => ((byPart).get i).length)).sum≤N := by
    rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    exact total.trans_eq ((NativeDyadicTicks.perm _ _).length_eq.trans List.length_finRange)
  have crossCount : (gaps).length≤M := (List.length_filterMap_le _ _).trans_eq List.length_finRange
  have nEvents := NativeBareAgenda.size out eta positive limit nonzero
  have inject : Function.Injective (parts).2.roots.get := by
    intro i j eq
    exact ((NativeRadialSCC.valid _).root i).symm.trans ((congrArg comp eq).trans ((NativeRadialSCC.valid _).root j))
  have count := Fintype.card_le_of_injective _ inject
  simp only [Fintype.card_fin] at count
  have w := NativeTimeCondensation.work price (byPart) (gaps)
  omega

end UndirectedSSSP.NativeBareSchedule
