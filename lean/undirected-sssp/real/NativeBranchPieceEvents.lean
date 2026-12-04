import NativeBranchPieceCalendars

/-! Post one integer address for each actual tick of each positive
piece-width scanner. Each list entry points back to its persistent packet.
The total number of posted references is at most 321 per physical vertex. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchPieceEvents
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows rank key horizon)
open NativeBranchGapBills (Key name)
set_option quotPrecheck false
variable {n m h : Nat} (P : Input n m h)
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "win" => (NativeBranchWindows.windows G).get
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "sizeAt" => NativeBranchPayments.count G
local notation "agenda" => NativeBranchAgenda.rows G

theorem unique : ((rows P).map (key P)).Nodup := by
  let chunks := NativeBranchPieceCalendars.packets P
  let read (a : NativeBranchPieces.Piece P) : chunks.get a=NativeBranchWidthRuns.groups (rank P) (NativeBranchPieceCalendars.input P a) := Vector.getElem_map _ a.isLt
  rw [rows,List.map_flatMap]
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    simp only [List.map_map,Function.comp_def]
    apply List.Pairwise.imp (R:=fun u v : Key P => u.2<v.2) (fun {u v} lt eq => lt.ne (congrArg Prod.snd eq))
    apply List.pairwise_map.mpr
    change (chunks.get a).Pairwise (fun u v => rank P u.first<rank P v.first)
    rw [read]
    exact NativeBranchWidthRuns.ordered _ _ (NativeBranchPieceCalendars.sorted P a)
  · apply (List.nodup_finRange _).imp
    intro a b different
    apply List.disjoint_left.mpr
    rintro z la lb
    obtain ⟨l,wl,rfl⟩ := List.mem_map.mp la
    obtain ⟨v,_,same⟩ := List.mem_map.mp lb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp wl
    obtain ⟨_,mv,eq⟩ := List.mem_map.mp (show v∈(List.map (Prod.mk b) (chunks.get b)) from by assumption)
    exact different (congrArg Prod.fst (eq ▸ same).symm)

private theorem total : ((rows P).map (fun r => sizeAt (horizon P r))).sum≤321*n := by
  classical
  let ks := (rows P).map (key P)
  let bs := ks.toFinset
  let pick (k : Key P) := if hit : ∃r∈rows P,key P r=k then horizon P hit.choose else P.source
  have atRow (r : Packet P) (seen : r∈rows P) : pick (key P r)=horizon P r := by
    have h : ∃a∈rows P,key P a=key P r := ⟨r,seen,rfl⟩
    dsimp only [pick]
    rw [dite_eq_left h]
    exact congrArg (horizon P) (List.inj_on_of_nodup_map (unique P) h.choose_spec.1 seen h.choose_spec.2)
  have ok (k) (mem : k∈bs) : name P (pick k)=k ∧ 0<NativeSmallBranchMetrics.radius P (pick k) := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    rw [atRow r hr]
    exact ⟨(NativeBranchPieceCalendars.end_at P hr).1,(NativeBranchPieceCalendars.end_at P hr).2.1⟩
  have sum := NativeBranchPieceHorizons.calendar_slots P bs pick ok
  have card := Finset.card_le_card_of_injOn pick (t:=Finset.univ) (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb eq => (ok a ha).1.symm.trans ((congrArg (name P) eq).trans (ok b hb).1))
  simp only [Finset.card_univ,Fintype.card_fin] at card
  have equal : (∑k∈bs,sizeAt (pick k))=((rows P).map (fun r => sizeAt (horizon P r))).sum := by
    rw [List.sum_toFinset _ (unique P),List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun r hr => congrArg (NativeBranchPayments.count G) (atRow r hr)))
  omega

def tickets : List (Nat × Nat) :=
  let global := NativeBranchHandles.index G
  let regions := (NativeBranchComponents.comparison G).2.owner
  let windows := NativeBranchWindows.windows G
  let owners := (NativeBareComponents.partition P.edges (NativeBranchDispatch.flags P)).2.owner
  let members := NativeBareComponents.groups P.edges (NativeBranchDispatch.flags P)
  (rows P).zipIdx.flatMap (fun ⟨r,id⟩ =>
    let batch := r.2.sites.flatMap (fun x => members.get (owners.get x))
    let pick := (batch.argmax (fun x => (windows.get x).endRank)).getD r.2.first
    let w := windows.get pick
    let start := NativeBranchHandles.rawHandle global (regions.get pick) w.lowRank 0
    (List.range (32*2^(w.endRank-w.lowRank)+1)).map (fun j => (start+j,id)))

private theorem shape : tickets P=(rows P).zipIdx.flatMap (fun ⟨r,id⟩ =>
    let x := horizon P r
    (List.range (sizeAt x)).map (fun j => (NativeBranchHandles.rawHandle (NativeBranchHandles.index G) (comp x) (win x).lowRank 0+j,id))) := rfl

theorem volume : (tickets P).length≤321*n := by
  apply le_trans _ (total P)
  rw [shape,List.length_flatMap]
  simp only [List.length_map,List.length_range]
  have vector : (List.map (fun p : Packet P×Nat => sizeAt (horizon P p.1)) (rows P).zipIdx)=
      (rows P).map (fun r => sizeAt (horizon P r)) := by
    conv_rhs => rw [←List.zipIdx_map_fst 0 (rows P),List.map_map,Function.comp_def]
  exact (congrArg List.sum vector).le

theorem posts {r : Packet P} {k j : Nat} (stored : (rows P)[k]?=some r) (below : j<sizeAt (horizon P r)) :
    (NativeBranchHandles.rawHandle (NativeBranchHandles.index G) (comp (horizon P r)) (win (horizon P r)).lowRank j,k)∈tickets P := by
  rw [shape]
  refine List.mem_flatMap.mpr ⟨(r,k),List.mk_mem_zipIdx_iff_getElem?.mpr stored,List.mem_map.mpr ⟨j,List.mem_range.mpr below,?_⟩⟩
  simp [NativeBranchHandles.rawHandle]

/-- Every posted tick reads the actual agenda row at its physical time. -/
theorem read {r : Packet P} (stored : r∈rows P) {j : Nat} (below : j<sizeAt (horizon P r)) :
    let x := horizon P r
    (agenda)[NativeBranchHandles.rawHandle (NativeBranchHandles.index G) (comp x) (win x).lowRank j]?=
      some (NativeBranchAgenda.stamp n (comp x) (win x).lowRank j (j*(win x).low)) := by
  let x := horizon P r
  have live : 0<NativeBranchCalendarGeometry.radius G x := (NativeBranchPieceCalendars.end_at P stored).2.1
  let k := (comp x,NativeBranchRanks.rIndex G x)
  let y := NativeBranchBoxes.pick G k
  obtain ⟨found,longer⟩ := NativeBranchBoxes.covers G x live
  obtain ⟨owner,level,positive⟩ := NativeBranchBoxes.located G found
  have l := NativeBranchWindows.numbered G live
  have u := NativeBranchWindows.numbered G positive
  have lo : (win x).lowRank=k.2 := congrArg NativeBranchWindows.Window.lowRank l
  have up : (win y).lowRank=k.2 := (congrArg NativeBranchWindows.Window.lowRank u).trans level
  have unit : (win y).low=(win x).low := by
    change (win (NativeBranchBoxes.pick G _)).low=_
    rw [u,l]
    simp only [owner,level]
  have fit : j<sizeAt y := by
    change j<32*2^((win y).endRank-(win y).lowRank)+1
    change j<32*2^((win x).endRank-(win x).lowRank)+1 at below
    rw [lo] at below
    rw [up]
    exact below.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right longer _))) _)
  have row := NativeBranchHandles.raw_read G (b:=k) found fit
  dsimp only
  change (agenda)[NativeBranchHandles.rawHandle _ _ (win x).lowRank j]?=some (NativeBranchAgenda.stamp _ _ (win x).lowRank j (j*(win x).low))
  rw [lo,←unit]
  exact row

def route := (BusinessIndex.bucketed (fun t : Nat×Nat => if hit : t.1<(agenda).length then some ⟨t.1,hit⟩ else none) (tickets P)).map (List.map Prod.snd)

theorem served (e : Fin (agenda).length) (r : Nat) : r∈(route P).get e ↔ (e.val,r)∈tickets P := by
  let key (t : Nat×Nat) : Option (Fin (agenda).length) := if hit : t.1<(agenda).length then some ⟨t.1,hit⟩ else none
  change r∈((BusinessIndex.bucketed key (tickets P)).map (List.map Prod.snd)).get e ↔ _
  have read : ((BusinessIndex.bucketed key (tickets P)).map (List.map Prod.snd)).get e=List.map Prod.snd ((BusinessIndex.bucketed key (tickets P)).get e) := Vector.getElem_map _ e.isLt
  rw [read,BusinessIndex.bucketed_at,List.mem_map]
  dsimp only [key]
  constructor
  · rintro ⟨⟨i,j⟩,seen,rfl⟩
    obtain ⟨ticket,and_⟩ := List.mem_filter.mp seen
    replace and_ := of_decide_eq_true and_
    split at and_
    next within_ =>
      have eq : i=e.val := congrArg Fin.val (Option.some.inj and_)
      exact eq ▸ ticket
    next => contradiction
  · intro ticket
    exact ⟨(e.val,r),List.mem_filter.mpr ⟨ticket,decide_eq_true (dite_eq_left e.isLt)⟩,rfl⟩

end UndirectedSSSP.NativeBranchPieceEvents
