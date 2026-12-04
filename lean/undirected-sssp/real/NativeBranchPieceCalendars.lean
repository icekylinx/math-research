import NativeBranchWidthRuns
import NativeBranchReserves

/-! Materialize every nonempty positive piece-width roster from adjacent
equal-width slots. The physical end event is selected from every vertex
of every atom in the roster, so a short piece can retire its scanner while
the surrounding comparison component continues. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchPieceCalendars
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieces (Piece piece)
open NativeBranchDispatch (Atom atom representative)
open NativeBranchWidthRuns (Run)
open NativeBranchGapBills (Key name roster)
set_option quotPrecheck false
variable {n m h : Nat} (P : Input n m h)
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "rad" => NativeSmallBranchMetrics.radius P
local notation "win" => (NativeBranchWindows.windows G).get
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "count" => NativeBranchPayments.count G
abbrev Packet := Piece P × Run (Fin n)

def rank : Fin n→Nat := let w := NativeBranchWindows.windows G; fun x => (w.get x).lowRank
def positive : Fin n→Bool := let data := NativeSmallBranchMetrics.table P; fun x => decide (0<(data.get x).radius)
def input (a : Piece P) := ((NativeBranchPieceBanks.atoms P).get a).filter (positive P)
def packets := let r := rank P; let live := positive P
  (NativeBranchPieceBanks.atoms P).map (fun xs => NativeBranchWidthRuns.groups r (xs.filter live))
def rows := let ps := packets P
  (List.finRange (NativeBareComponents.partition P.edges (NativeBranchPieces.flags P)).1).flatMap
    (fun a => (ps.get a).map (Prod.mk a))

def key (r : Packet P) : Key P := (r.1,rank P r.2.first)
def sites (r : Packet P) :=
  let groups := NativeBareComponents.groups P.edges (NativeBranchDispatch.flags P)
  let owners := (NativeBareComponents.partition P.edges (NativeBranchDispatch.flags P)).2.owner
  r.2.sites.flatMap (fun x => groups.get (owners.get x))
def horizon (r : Packet P) := let w := NativeBranchWindows.windows G
  ((sites P r).argmax (fun x => (w.get x).endRank)).getD r.2.first

theorem present {r : Packet P} : r∈rows P ↔ r.2∈NativeBranchWidthRuns.groups (rank P) (input P r.1) := by
  rcases r with ⟨a,r⟩
  rw [rows,List.mem_flatMap]
  have read : (packets P).get a=NativeBranchWidthRuns.groups (rank P) (input P a) := Vector.getElem_map _ a.isLt
  constructor
  · rintro ⟨b,_,mem⟩
    obtain ⟨s,hit,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact read ▸ hit
  · exact fun hit => ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨r,read ▸ hit,rfl⟩⟩

theorem sorted (a : Piece P) : (input P a).Pairwise (fun x y => rank P x≤rank P y) := by
  have order := NativeIntegerBuckets.sorted (NativeBranchPieceBanks.width P) (NativeBranchPieceBanks.reps P)
  have ord : (NativeBranchPieceBanks.ordered P).Pairwise (fun x y => rank P x≤rank P y) :=
    order.imp (fun {x y} le => by
      change (win x).lowRank≤(win y).lowRank
      rw [←NativeBranchPieceBanks.width_id,←NativeBranchPieceBanks.width_id]
      exact le)
  unfold input
  apply List.Pairwise.filter _ _
  change ((BusinessIndex.bucketed (fun x => some (piece P x)) (NativeBranchPieceBanks.ordered P)).get a).Pairwise _
  rw [BusinessIndex.bucketed_at]
  exact ord.filter _

private theorem input_at (a : Piece P) (x : Fin n) : x∈input P a ↔
    representative P (atom P x)=x ∧ piece P x=a ∧ 0<rad x := by
  change x∈((BusinessIndex.bucketed (fun x => some (piece P x)) (NativeBranchPieceBanks.ordered P)).get a).filter _ ↔ _
  rw [List.mem_filter,BusinessIndex.bucketed_at,List.mem_filter,NativeBranchPieceBanks.ordered,(NativeIntegerBuckets.perm _ _).mem_iff]
  have all : x∈NativeBranchPieceBanks.treeOrder P := by
    rw [NativeBranchPieceBanks.preorder,AutomaticMarkedMST.vertex_mem,(NativeSmallBranchInput.rooted P).allSites]
    exact Finset.mem_univ _
  change (x∈(NativeBranchPieceBanks.treeOrder P).filter _ ∧ decide (some (piece P x)=some a)=true) ∧ decide (0<rad x)=true ↔ _
  simp [all,and_assoc,representative,atom]

theorem members {r : Packet P} (known : r∈rows P) (x : Fin n) : x∈r.2.sites ↔
    representative P (atom P x)=x ∧ name P x=key P r ∧ 0<rad x := by
  rw [←NativeBranchWidthRuns.extracts (rank P) (sorted P _) ((present P).mp known),List.mem_filter,input_at,decide_eq_true_eq]
  change (_ ∧ _ ∧ _) ∧ rank P x=rank P r.2.first ↔ _ ∧ ((piece P x,rank P x)=(r.1,rank P r.2.first)) ∧ _
  rw [Prod.mk.injEq]
  tauto

theorem ordering {r : Packet P} (known : r∈rows P) : r.2.sites=roster P (key P r) := by
  let kw := NativeBranchPieceBanks.width P r.2.first
  let kf := fun x => decide (NativeBranchPieceBanks.width P x=kw)
  let pc := fun x => decide (piece P x=r.1)
  let enabled := positive P
  let arr := NativeBranchPieceBanks.ordered P
  have ranks (xs : List (Fin n)) : xs.filter (fun x => decide (rank P x=rank P r.2.first))=xs.filter kf := by
    apply List.filter_congr
    intro x _
    change decide (rank P x=rank P r.2.first)=decide (NativeBranchPieceBanks.width P x=NativeBranchPieceBanks.width P r.2.first)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,Fin.ext_iff,NativeBranchPieceBanks.width_id,NativeBranchPieceBanks.width_id]
    rfl
  have eq : input P r.1=(arr.filter pc).filter enabled := by
    change ((BusinessIndex.bucketed (fun x => some (piece P x)) arr).get r.1).filter _=_
    rw [BusinessIndex.bucketed_at]; simp only [Option.some.injEq,pc,enabled]
  rw [←NativeBranchWidthRuns.extracts (rank P) (sorted P _) ((present P).mp known),eq,ranks]
  rw [List.filter_comm kf enabled,List.filter_comm kf pc]
  have stable : arr.filter kf=(NativeBranchPieceBanks.reps P).filter kf := NativeIntegerBuckets.stable _ _ _
  rw [stable,List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,enabled,pc,kf,kw,positive,decide_eq_true_eq,Fin.ext_iff,
    NativeBranchPieceBanks.width_id,name,key,Prod.mk.injEq,rank]
  tauto

theorem matched {r : Packet P} (known : r∈rows P) {x} (listed : x∈sites P r) :
    name P x=key P r ∧ 0<rad x := by
  obtain ⟨a,mem,local_⟩ := List.mem_flatMap.mp listed
  have inside := (NativeBareComponents.group_at P.edges (NativeBranchDispatch.flags P) (atom P a) x).mp local_
  obtain ⟨_,coords,live⟩ := (members P known a).mp mem
  have same := NativeBranchDispatch.region P inside
  have keyEq : name P x=name P a := Prod.ext (NativeBranchPieces.atomic P inside) same.2
  refine ⟨keyEq.trans coords,?_⟩
  by_contra! flat
  have zero : rad x=0 := le_antisymm flat zero_le
  have path := (NativeBranchComponents.comparison_exact G x a).mp same.1
  have allZero {u v} (p : Bottleneck.Path (fun l k => ∃i, LocalArms.Uses P.edges l i k ∧ NativeBranchComponents.Comparison G l k) u v) :
      rad u=0 → rad v=0 := by
    induction p with
    | nil => exact id
    | @cons z w v e _ ih =>
      intro flat
      have lim := (NativeSmallBranchMetrics.span P z).2
      rw [flat,mul_zero] at lim
      obtain ⟨_,_,_,next⟩ := e
      apply ih (le_antisymm ?_ zero_le)
      change rad w≤16*NativeSmallBranchMetrics.length P z at next
      simpa only [le_antisymm lim zero_le,mul_zero] using next
  exact live.ne' (allZero path zero)

theorem end_at {r : Packet P} (known : r∈rows P) : name P (horizon P r)=key P r ∧ 0<rad (horizon P r) ∧
    ∀x∈sites P r,(win x).endRank≤(win (horizon P r)).endRank := by
  let f := fun x => (win x).endRank
  have seed : r.2.first∈sites P r := List.mem_flatMap.mpr ⟨r.2.first,List.mem_cons_self,
    (NativeBareComponents.group_at P.edges (NativeBranchDispatch.flags P) _ _).mpr rfl⟩
  cases eq : (sites P r).argmax f with
  | none => exact False.elim (List.not_mem_nil ((List.argmax_eq_none.mp eq) ▸ seed))
  | some x =>
    have actual : horizon P r=x := by change ((sites P r).argmax f).getD _=_;rw [eq];rfl
    rw [actual]
    have cert := matched P known (List.argmax_mem eq)
    exact ⟨cert.1,cert.2,fun _ h => List.le_of_mem_argmax (f:=f) h eq⟩

end UndirectedSSSP.NativeBranchPieceCalendars
