import NativeBranchServiceOrder
import ReceiptBank
import BodyAssembly

/-! Exterior input readiness at an actual topological event. The shared
label bank starts with the attained tree path price. Every zero-radius
site therefore starts at its exact distance, and needs no incoming row. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchDispatch
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchCalendarGeometry (ofInput)
open LocalArms (Uses)
open OriginalOutput (OriginalWalk IsDistance)
open MultiBox (Metric)
set_option quotPrecheck false
variable {n m h : Nat} (P : Input n m h)
local notation "G" => ofInput P
local notation "win" => (NativeBranchWindows.windows G).get
local notation "rad" => NativeSmallBranchMetrics.radius P
local notation "len" => NativeSmallBranchMetrics.length P
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "time" => NativeBranchSchedule.time G
local notation "rank" => (NativeBranchSchedule.schedule G).2.owner.get
local notation "agenda" => NativeBranchAgenda.rows G

def flags :=
  let ws := NativeBranchWindows.windows G
  P.edges.map (fun e => decide (NativeNearComponents.twice 4 e.weight<max (ws.get e.left).low (ws.get e.right).low))

abbrev Atom := NativeBareComponents.Block P.edges (flags P)
abbrev atom := NativeBareComponents.block P.edges (flags P)

theorem internal {x y : Fin n} {i : Fin m} (edge : Uses P.edges x i y) :
    (flags P).get i=true ↔ 16*(P.edges.get i).weight<max (win x).low (win y).low := by
  obtain ⟨row,read,_,ends⟩ := edge
  obtain rfl := Option.some.inj read
  rw [flags,show ((_ : Vector _ _).map _).get i=_ from Vector.getElem_map _ i.isLt,decide_eq_true_eq,NativeNearComponents.twice_eq]
  change 2^4*(P.edges.get i).weight<max (win (P.edges.get i).left).low (win (P.edges.get i).right).low ↔ _
  rcases ends with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] <;> norm_num [max_comm]

theorem paid {x y : Fin n} {i : Fin m} (edge : Uses P.edges x i y) (cross : atom P x≠atom P y) :
    (win x).low+(win y).low≤32*(P.edges.get i).weight := by
  have heavy : max (win x).low (win y).low≤16*(P.edges.get i).weight := le_of_not_gt (fun low =>
    cross ((NativeBareComponents.connected P.edges (flags P) x y).mpr
      (.cons ⟨i,edge,(internal P edge).mpr low⟩ (.nil _))))
  calc _ ≤ 16*(P.edges.get i).weight+16*(P.edges.get i).weight :=
        add_le_add ((le_max_left _ _).trans heavy) ((le_max_right _ _).trans heavy)
       _ = _ := by ring

theorem region {x y : Fin n} (inside : atom P x=atom P y) :
    comp x=comp y ∧ (win x).lowRank=(win y).lowRank := by
  have path := (NativeBareComponents.connected P.edges (flags P) x y).mp inside
  clear inside
  induction path with
  | nil => exact ⟨rfl,rfl⟩
  | @cons x y z first _ ih =>
    obtain ⟨i,edge,selected⟩ := first
    have low := (internal P edge).mp selected
    have less : (P.edges.get i).weight<max (rad x) (rad y) :=
      (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0)≤16)).trans_lt
        (low.trans_le (max_le_max (NativeBranchWindows.low_le G x) (NativeBranchWindows.low_le G y)))
    have eq : rad x=rad y := by
      by_contra diff
      exact less.not_ge ((ofInput P).change edge diff)
    have dom (v : Fin n) : rad v≤16*len v := (NativeSmallBranchMetrics.span P v).1.trans (le_mul_of_one_le_left' (by norm_num))
    have close : NativeBranchComponents.Comparison G x y := by
      change rad x≤16*len y ∧ rad y≤16*len x
      exact ⟨eq ▸ dom y,eq ▸ dom x⟩
    have cc := (NativeBranchComponents.comparison_exact G x y).mpr (.cons ⟨i,edge,close⟩ (.nil _))
    exact ⟨cc.trans ih.1,(NativeBranchWindows.equal_units G cc eq).2.trans ih.2⟩

def rows :=
  let original := OriginalRows.build P.edges
  let tree := NativeSmallBranchMetrics.table P
  original.map (List.filterMap (fun (y,i) => if 0<(tree.get y).radius then some (y,(P.edges.get i).weight) else none))

theorem incidence {x y : Fin n} {w : ℝ≥0} : (y,w)∈(rows P).get x ↔
    0<rad y ∧ ∃i,Uses P.edges x i y ∧ (P.edges.get i).weight=w := by
  rw [rows,show ((_ : Vector _ _).map _).get x=_ from Vector.getElem_map _ x.isLt]
  constructor
  · intro hit
    obtain ⟨⟨v,i⟩,here,e⟩ := List.mem_filterMap.mp hit
    change (if 0<rad v then some (v,(P.edges.get i).weight) else none)=some (y,w) at e
    split at e
    · rename_i pos
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨pos,i,(OriginalRows.incidence P.edges x _ i).mp here,rfl⟩
    · contradiction
  · rintro ⟨pos,i,edge,rfl⟩
    exact List.mem_filterMap.mpr ⟨(y,i),(OriginalRows.incidence P.edges _ _ _).mpr edge,ite_eq_left pos⟩

def distance := MultiBox.reference (rows P).get len

theorem metric : Metric (rows P).get len (distance P) := MultiBox.reference_metric _ _

private theorem physical (x : Fin n) : OriginalWalk (OriginalSSSP.Graph P.edges) P.source x (len x) := by
  obtain ⟨loc,src,_,_,trace,_⟩ := NativeSmallBranchMetrics.traced P x
  have p := trace.walk
  rw [src,loc] at p
  exact p

private theorem zero {x : Fin n} (z : rad x=0) : len x=0 := by
  have le := (NativeSmallBranchMetrics.span P x).2
  rw [z,mul_zero] at le
  exact le_antisymm le zero_le

theorem exact (x : Fin n) : IsDistance (OriginalSSSP.Graph P.edges) P.source x (distance P x) := by
  let d := distance P
  have known := metric P
  have truePath {v : Fin n} (path : MultiBox.TightPath (rows P).get len d v) :
      OriginalWalk (OriginalSSSP.Graph P.edges) P.source v (d v) := by
    induction path with
    | @start v le => exact (le_antisymm le (known.seedLower v)) ▸ physical P v
    | @step u v w _ one lower ih =>
      obtain ⟨_,i,edge,eq⟩ := (incidence P).mp one
      have use_ : OriginalOutput.Incident (OriginalSSSP.Graph P.edges) i u w v := eq ▸ edge
      exact (le_antisymm lower (known.triangle one)) ▸ OriginalOutput.Walk.snoc ih use_ trivial
  refine ⟨truePath (known.attained x),?_⟩
  intro w path
  induction path with
  | nil =>
    have z : rad P.source=0 := by
      obtain ⟨loc,_,_,_,trail,_⟩ := NativeSmallBranchMetrics.traced P P.source
      have none {r vs ds} (t : ReferenceFineMetrics.Trail P.edges P.retained (NativeSmallBranchMetrics.mark P) r vs ds)
          (start : r.item.record.site=P.source) : r.radius=0 := by
        cases t with
        | root => rfl
        | @step prev vs ds y i _ _ _ absent =>
          change y=P.source at start
          exact False.elim ((by simpa [NativeSmallBranchMetrics.mark] using absent : y≠P.source) start)
      exact none trail loc
    exact (known.seedLower _).trans (zero P z).le
  | @snoc u v before price i _ edge _ ih =>
    by_cases enabled : 0<rad v
    · obtain ⟨row,found,cost,ends⟩ := edge
      obtain rfl := Option.some.inj found
      have inc : Uses P.edges u i v := ⟨_,rfl,rfl,ends⟩
      exact (known.triangle ((incidence P).mpr ⟨enabled,i,inc,cost⟩)).trans (add_le_add ih le_rfl)
    · exact (known.seedLower _).trans (((zero P (le_antisymm (le_of_not_gt enabled) zero_le)).le).trans zero_le)

def representative (a : Atom P) := (NativeBareComponents.partition P.edges (flags P)).2.roots.get a

def enabled (e : Fin (agenda).length) (a : Atom P) :=
  comp (representative P a)=NativeBranchSchedule.region G e ∧
    (win (representative P a)).lowRank=((NativeBranchSchedule.table G).get e).position.rank.val

instance (e : Fin (agenda).length) (a : Atom P) : Decidable (enabled P e a) := inferInstanceAs (Decidable (_ ∧ _))

theorem enabled_at {x : Fin n} {d : ℝ≥0} {e : Fin (agenda).length} (service : NativeBranchServiceOrder.Serves G x d e) :
    enabled P e (atom P x) := by
  have rep : atom P (representative P (atom P x))=atom P x := (NativeRadialSCC.valid _).root _
  obtain ⟨cc,key⟩ := region P rep
  exact ⟨cc.trans service.region.symm,key.trans service.widthRank.symm⟩

theorem prior {u v : Fin n} {w : ℝ≥0} (row : (v,w)∈(rows P).get u) (cross : atom P u≠atom P v)
    (tight : distance P u+w≤distance P v) {event : Fin (agenda).length} (on : enabled P event (atom P v))
    (due : 32*distance P v≤time event) :
    ∃sender, NativeBranchServiceOrder.Serves G u (distance P u) sender ∧ rank event<rank sender := by
  obtain ⟨positive,i,edge,rfl⟩ := (incidence P).mp row
  obtain ⟨lo,hi⟩ := NativeSmallBranchMetrics.brackets P (exact P u)
  obtain ⟨lv,hv⟩ := NativeSmallBranchMetrics.brackets P (exact P v)
  obtain ⟨sender,served⟩ := NativeBranchServiceOrder.scheduled G lo hi
  have rep : atom P (representative P (atom P v))=atom P v := (NativeRadialSCC.valid _).root _
  have part := (region P rep).1
  have active : NativeBranchSchedule.region G event=comp v := on.1.symm.trans part
  have charge := paid P edge cross
  have live : 0<(P.edges.get i).weight ∨ 0<(win u).low := by
    by_cases p : 0<(P.edges.get i).weight
    · exact .inl p
    · have nil := le_antisymm (le_of_not_gt p) zero_le
      rw [nil,mul_zero] at charge
      have low := (NativeBranchWindows.brackets G (x:=v) positive).2.1
      have small : (win v).low≤0 := (le_add_of_nonneg_left zero_le).trans charge
      rw [le_antisymm small zero_le,mul_zero] at low
      exact False.elim (positive.asymm low)
  exact ⟨sender,served,NativeBranchServiceOrder.prior G edge served active due hv lv tight charge live⟩

end UndirectedSSSP.NativeBranchDispatch
