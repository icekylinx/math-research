import NativeSubatomReplayStages
import NativeSubatomInnerClasses

/-! Within a shared or private bank, the emitted ordinal is genuinely
inside its table. Integer bucket order therefore agrees with increasing
physical class values. The explicit zero bucket precedes every positive
shared value. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomStagePrices
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomEventOrder (Record scatter bucket privateIndex privateKey sharedKey owners internal insider outsider)
open NativeSubatomReplayStages (Item Tag Before)
open NativeSubatomBlockRadii (Block)
open NativeSubatomTreeRows (Ord)
open ReferenceGateWindows (Windows GlobalPred)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "T" => Ord es conn s j
local notation "B" => Block es conn s j
local notation "G" => NativeSubatomTinyParts.graph es conn s j
local notation "g" => NativeSubatomBandGrid.grid es conn s j
local notation "priv" => NativeSubatomLocalGrid.grids es conn s j
local notation "codes" => NativeSubatomRoundedInner.run es conn s j
local notation "rs" => internal es conn s j

theorem ascending {k : Nat} (w : Windows k) {i j : Nat} (le : i≤j) (bound : j<w.values.size) :
    w.value i≤w.value j := by
  rw [w.value_at ⟨i,le.trans_lt bound⟩,w.value_at ⟨j,bound⟩]
  exact w.ascending _ _ le

def sharedPrice {k : Nat} (w : Windows k) (i : Nat) := if i=0 then 0 else w.value (i-1)

theorem sharedMono {k : Nat} (w : Windows k) {i j : Nat} (le : i≤j) (bound : j≤w.values.size) :
    sharedPrice w i≤sharedPrice w j := by
  cases i with
  | zero => exact zero_le
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact ascending w (by simpa using le) (by omega)

theorem sortedScatter {A : Type*} {k : Nat} (key : A→Option (Fin k)) (xs : List A) (value : A→ℝ≥0)
    (ordered : ∀ a∈xs,∀ b∈xs,∀i j,key a=some i → key b=some j → i≤j → value a≤value b) :
    (scatter k key xs).Pairwise (fun a b => value a≤value b) := by
  let entries := BusinessIndex.bucketed key xs
  have picked {i : Fin k} {x : A} (found : x∈entries.get i) : x∈xs ∧ key x=some i := by
    dsimp only [entries] at found
    rw [BusinessIndex.bucketed_at,List.mem_filter,decide_eq_true_eq] at found
    exact found
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_iff_forall_sublist.mpr
    intro a b inOrder
    have x := picked (i:=i) (x:=a) (inOrder.subset (by simp))
    have y := picked (i:=i) (x:=b) (inOrder.subset (by simp))
    exact ordered a x.1 b y.1 i i x.2 y.2 le_rfl
  · apply (List.pairwise_lt_finRange k).imp
    intro i j le a first b last
    obtain ⟨hx,atX⟩ := picked first
    obtain ⟨hy,atY⟩ := picked last
    exact ordered _ hx _ hy i j atX atY le.le

theorem privateSource (c : B) {k : T} (present : k∈(owners es conn s j).get c) :
    ∃a,((codes).get k).1=.localBand c a ∧ a<((priv).get c).values.size ∧ ((rs).get k).2=((priv).get c).value a := by
  rw [owners,BusinessIndex.bucketed_at,List.mem_filter,decide_eq_true_eq] at present
  cases tag : ((codes).get k).1 with
  | localBand b a =>
    have eq : b=c := by simpa only [tag,privateKey,Option.some.injEq] using present.2
    subst b
    have geom := NativeSubatomInnerClasses.exact es conn s j k
    rw [tag] at geom
    obtain ⟨eq,_,pred,_⟩ := geom
    have inside := pred.1
    rw [←eq] at inside
    refine ⟨a,rfl,by omega,?_⟩
    rw [(NativeSubatomEventOrder.inside es conn s j k).2,tag];rfl
  | zero | exact | globalBand _ => simp [tag,privateKey] at present

theorem localSorted : (NativeSubatomReplayStages.local_ es conn s j).Pairwise (Before es conn s j) := by
  apply NativeSubatomReplayStages.blocks (List.nodup_finRange _) _ _
  · intro c _
    rw [List.pairwise_map]
    let width := ((priv).get c).values.size
    let set_ := (owners es conn s j).get c
    let key (i : T) := privateIndex width ((codes).get i).1
    apply (sortedScatter key set_ (fun k => ((rs).get k).2) ?_).imp
    · exact fun le _ => le
    · intro a ha b hb ia ib ki kj le
      obtain ⟨x,tx,bx,vx⟩ := privateSource es conn s j c ha
      obtain ⟨y,ty,by_,vy⟩ := privateSource es conn s j c hb
      change privateIndex width ((codes).get a).1=some ia at ki
      change privateIndex width ((codes).get b).1=some ib at kj
      rw [tx] at ki
      rw [ty] at kj
      rw [←Option.some.inj ki,←Option.some.inj kj] at le
      change min x width≤min y width at le
      rw [min_eq_left bx.le,min_eq_left by_.le] at le
      exact vx.trans_le ((ascending _ le by_).trans_eq vy.symm)
  · rintro c _ d _ different x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact fun same => (different same).elim

theorem sharedSource (p : Record es conn s j × Nat) (inList : p∈insider es conn s j++outsider es conn s j) :
    p.2≤(g).values.size ∧ p.1.2=sharedPrice g p.2 := by
  rcases List.mem_append.mp inList with internal_|external_
  · obtain ⟨k,_,hit⟩ := List.mem_filterMap.mp internal_
    obtain ⟨t,seen,rfl⟩ := Option.map_eq_some_iff.mp hit
    cases tag : ((codes).get k).1 with
    | zero =>
      have eq : 0=t := Option.some.inj (by simpa only [tag,sharedKey] using seen)
      subst t
      exact ⟨Nat.zero_le _,(NativeSubatomEventOrder.inside es conn s j k).2.trans (by rw [tag];rfl)⟩
    | globalBand a =>
      have eq : a+1=t := Option.some.inj (by simpa only [tag,sharedKey] using seen)
      subst t
      have geom := NativeSubatomInnerClasses.exact es conn s j k
      rw [tag] at geom
      obtain ⟨_,pred,_⟩ := geom
      exact ⟨pred.1.le,(NativeSubatomEventOrder.inside es conn s j k).2.trans (by rw [tag];rfl)⟩
    | exact | localBand _ _ => simp [tag,sharedKey] at seen
  · obtain ⟨⟨r,t⟩,stored,rfl⟩ := List.mem_map.mp external_
    have spec := (NativeSubatomOutsideBuckets.exact es conn s j r t stored).2
    refine ⟨?_,rfl⟩
    rcases spec with ⟨_,rfl⟩|⟨a,rfl,pred,_⟩
    · exact Nat.zero_le _
    · exact pred.1.le

theorem globalSorted : (NativeSubatomReplayStages.large es conn s j).Pairwise (Before es conn s j) := by
  unfold NativeSubatomReplayStages.large NativeSubatomEventOrder.global
  rw [List.pairwise_map,List.pairwise_map]
  let xs := insider es conn s j++outsider es conn s j
  let width := (g).values.size
  apply sortedScatter (fun (p : Record es conn s j × Nat) => some (bucket width p.2)) xs (fun p => p.1.2)
  intro a ha b hb ia ib hi hj ord
  obtain ⟨bx,px⟩ := sharedSource es conn s j a ha
  obtain ⟨by_,py⟩ := sharedSource es conn s j b hb
  rw [←Option.some.inj hi,←Option.some.inj hj] at ord
  change min a.2 width≤min b.2 width at ord
  rw [min_eq_left bx,min_eq_left by_] at ord
  exact px.trans_le ((sharedMono _ ord by_).trans_eq py.symm)

theorem order : (NativeSubatomReplayStages.items es conn s j).Pairwise (Before es conn s j) := by
  rw [NativeSubatomReplayStages.items,List.pairwise_append,List.pairwise_append]
  refine ⟨⟨NativeSubatomReplayStages.smallSorted es conn s j,localSorted es conn s j,?_⟩,globalSorted es conn s j,?_⟩
  · intro a ha b hb
    obtain ⟨_,_,u⟩ := List.mem_flatMap.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,v⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    trivial
  · intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with lo|lo <;>
      obtain ⟨_,_,u⟩ := List.mem_flatMap.mp lo <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp u <;> trivial

end UndirectedSSSP.NativeSubatomStagePrices
