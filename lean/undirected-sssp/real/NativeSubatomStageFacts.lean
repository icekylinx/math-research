import NativeSubatomStagePrices

/-! Endpoints and price certificates of each producer stage. In the
private stages both endpoints keep one component colour, and each
row has its exact source handle. At a shared edge both endpoint
blocks have reached their local completion bound. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomStageFacts
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomBlockRadii (Block owner)
open NativeSubatomTinyParts (Tiny)
open NativeSubatomTreeRows (Ord)
open NativeSubatomMergeEdges (Point real)
open NativeSubatomEventOrder (Record internal)
open NativeSubatomReplayStages (Item Stage)
open NativeSubatomGateFence (Active limit)
open ReferenceGateWindows (GlobalPred)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "C" => Tiny es conn s j
local notation "B" => Block es conn s j
local notation "T" => Ord es conn s j
local notation "G" => NativeSubatomTinyParts.graph es conn s j
local notation "sel" => NativeSubatomTinyParts.mask es conn s j
local notation "tag" => NativeSubatomBlockWindows.modes es conn s j
local notation "loc" => NativeSubatomLocalGrid.grids es conn s j
local notation "g" => NativeSubatomBandGrid.grid es conn s j
local notation "cut" => NativeSubatomMeshCut.cuts es conn s j
local notation "H" => NativeSubatomBlockWindows.maxima es conn s j
local notation "rs" => internal es conn s j
local notation "cls" => NativeSubatomRoundedInner.run es conn s j

def smallName : Point n→Option (Tiny es conn s j) := Fin.addCases (fun v => some (NativeBareComponents.block G sel v)) (fun _ => none)
def blockName : Point n→Option (Block es conn s j) := Fin.addCases (fun v => some (owner es conn s j v)) (fun _ => none)
def home (c : C) := owner es conn s j ((NativeBareComponents.partition G sel).2.roots.get c)

theorem sits (x : Fin (4*n)) (c : C) (seen : NativeBareComponents.block G sel x=c) :
    owner es conn s j x=home es conn s j c := by
  let r := (NativeBareComponents.partition G sel).2.roots.get c
  have root : NativeBareComponents.block G sel r=c := (NativeRadialSCC.valid _).root c
  exact (NativeSubatomTinyParts.project es conn s j ((NativeBareComponents.connected ..).mp (seen.trans root.symm))).1

theorem row (k : T) :
    ((rs).get k).1.tail=real ((G).get k).left ∧ ((rs).get k).1.head=real ((G).get k).right ∧
    ((rs).get k).1.height=((G).get k).weight ∧ owner es conn s j ((G).get k).left=owner es conn s j ((G).get k).right := by
  let i := (NativeSubatomTinyParts.original es conn s j).get k
  rw [(NativeSubatomEventOrder.inside es conn s j k).1,show (G).get k=_ from Vector.getElem_map _ k.isLt]
  exact ⟨rfl,rfl,rfl,NativeSubatomBlockWindows.tied es conn s j (show i∈NativeSubatomInternalForest.selected es conn s j from List.get_mem _ k)⟩

def Small (c : C) (r : Record es conn s j) : Prop :=
  let b := home es conn s j c
  smallName es conn s j r.1.tail=some c ∧ smallName es conn s j r.1.head=some c ∧
  blockName es conn s j r.1.tail=some b ∧ blockName es conn s j r.1.head=some b ∧
  r.2=r.1.height ∧ r.1.height<(cut).get b ∧ r.1.height≤limit es conn s j b

def Medium (b : B) (r : Record es conn s j) : Prop :=
  blockName es conn s j r.1.tail=some b ∧ blockName es conn s j r.1.head=some b ∧
  (tag).get b=.isolated ∧ r.1.height≤(H).get b ∧ (cut).get b≤r.2 ∧
  ∃i,GlobalPred ((loc).get b) i r.1.height ∧ ((loc).get b).value i=r.2

def Shared (r : Record es conn s j) : Prop :=
  Active es conn s j r.2 r.1.tail ∧ Active es conn s j r.2 r.1.head ∧
  ((r.1.height=0 ∧ r.2=0) ∨ ∃i,GlobalPred g i r.1.height ∧ (g).value i=r.2)

def Proper (item : Item es conn s j) := match item.1 with
  | .tiny c => Small es conn s j c item.2
  | .privateBlock b => Medium es conn s j b item.2
  | .shared => Shared es conn s j item.2

theorem small (c : C) (k : T) (present : k∈((NativeSubatomTinySort.run es conn s j).get c).1) : Small es conn s j c ((rs).get k) := by
  obtain ⟨cheap,left⟩ := (NativeSubatomTreeRows.lowAt es conn s j c k).mp ((NativeSubatomTinySort.sorted es conn s j c).1.mem_iff.mp present)
  have exact_ := (NativeSubatomEventStream.exactCode es conn s j k).mpr cheap
  have shape := NativeSubatomInnerClasses.exact es conn s j k
  rw [exact_] at shape
  have right := (NativeBareComponents.connected G sel _ _).mpr
    (show Bottleneck.Path (NativeBareComponents.Step G sel) ((G).get k).left ((G).get k).right from
      .cons ⟨k,⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩,cheap⟩ (.nil _))
  have outer := sits es conn s j _ _ left
  obtain ⟨l,r,w,same⟩ := row es conn s j k
  obtain ⟨lt,le⟩ := shape
  rw [outer] at lt le
  simp only [Small,l,r,w,smallName,blockName,real,Fin.addCases_left,Option.some.injEq]
  exact ⟨left,right.symm.trans left,outer,same.symm.trans outer,NativeSubatomReplayStages.low es conn s j c present,lt,le⟩

theorem medium (c : B) (k : T) (part : k∈(NativeSubatomEventOrder.owners es conn s j).get c) :
    Medium es conn s j c ((rs).get k) := by
  obtain ⟨i,at_,_,val_⟩ := NativeSubatomStagePrices.privateSource es conn s j c part
  have shape := NativeSubatomInnerClasses.exact es conn s j k
  rw [at_] at shape
  obtain ⟨eq,isolated,pred,floor_⟩ := shape
  have high := NativeSubatomRoundedInner.bound es conn s j k
  dsimp only at high
  rw [←eq] at isolated pred floor_ high
  obtain ⟨l,r,w,same⟩ := row es conn s j k
  simp only [Medium,l,r,w,blockName,real,Fin.addCases_left,Option.some.injEq]
  exact ⟨eq.symm,same.symm.trans eq.symm,isolated,high,floor_.trans_eq val_.symm,i,pred,val_.symm⟩

theorem active (x : Point n) (b : B) (colour : blockName es conn s j x=some b) (h : ℝ≥0) :
    Active es conn s j h x ↔ NativeSubatomGateFence.Awake es conn s j b h := by
  revert colour
  refine Fin.addCases (fun a => ?_) (fun _ => by simp [blockName,Fin.addCases_right]) x
  simp only [blockName,Fin.addCases_left,Option.some.injEq,Active]
  intro eq
  rw [eq]

theorem upper (b : B) (h : ℝ≥0) (awake : NativeSubatomGateFence.Awake es conn s j b h) : limit es conn s j b≤h := by
  cases t : (tag).get b <;> simp only [NativeSubatomGateFence.Awake,limit,t,zero_le] at awake ⊢
  · exact awake.le
  · exact awake

theorem shared (r : Record es conn s j) (used : r∈NativeSubatomEventOrder.global es conn s j) : Shared es conn s j r := by
  rcases (NativeSubatomEventStream.high es conn s j r).mp used with ⟨k,⟨key,hit⟩,rfl⟩|⟨⟨src,k⟩,inSrc,rfl⟩
  · obtain ⟨l,r,w,same⟩ := row es conn s j k
    have cls_ := NativeSubatomInnerClasses.exact es conn s j k
    have val_ := (NativeSubatomEventOrder.inside es conn s j k).2
    unfold Shared
    rw [l,r,w,val_]
    simp only [Active,real,Fin.addCases_left,←same]
    cases t : ((cls).get k).1 with
    | exact | localBand _ _ => simp [t,NativeSubatomEventOrder.sharedKey] at hit
    | zero =>
      rw [t] at cls_
      obtain ⟨z,mode⟩ := cls_
      simp only [NativeSubatomGateFence.Awake,mode,NativeSubatomRoundedInner.value,true_and]
      exact .inl ⟨z,trivial⟩
    | globalBand i =>
      rw [t] at cls_
      obtain ⟨⟨a,mode⟩,pred,ready⟩ := cls_
      simp only [NativeSubatomGateFence.Awake,mode,limit] at ready ⊢
      exact ⟨ready,ready,.inr ⟨i,pred,rfl⟩⟩
  · obtain ⟨a,b⟩ := NativeSubatomGateFence.outside es conn s j src k inSrc
    refine ⟨a,b,?_⟩
    rcases (NativeSubatomOutsideBuckets.exact es conn s j src k inSrc).2 with ⟨z,rfl⟩|⟨k,rfl,pred,_⟩
    · exact .inl ⟨z,rfl⟩
    · exact .inr ⟨k,pred,rfl⟩

theorem proper (i : Item es conn s j) (used : i∈NativeSubatomReplayStages.items es conn s j) : Proper es conn s j i := by
  rcases List.mem_append.mp used with early|late
  · rcases List.mem_append.mp early with l|r
    · obtain ⟨c,_,at_⟩ := List.mem_flatMap.mp l
      obtain ⟨k,inK,rfl⟩ := List.mem_map.mp at_
      exact small es conn s j c k inK
    · obtain ⟨c,_,at_⟩ := List.mem_flatMap.mp r
      obtain ⟨k,inK,rfl⟩ := List.mem_map.mp at_
      exact medium es conn s j c k ((NativeSubatomEventOrder.deposited ..).mp inK).1
  · obtain ⟨r,inG,rfl⟩ := List.mem_map.mp late
    exact shared es conn s j r inG

end UndirectedSSSP.NativeSubatomStageFacts
