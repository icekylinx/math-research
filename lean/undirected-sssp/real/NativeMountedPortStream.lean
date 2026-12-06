import NativeOrdinaryGraftedMetric

/-! Recover the original zero pocket and exact physical leaf of every emitted
mounted port alias. All digits in a populated rank bin came from legal
addresses in the root that owns that bin. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMountedPortStream
open NativeCappedForest (ClockTree)
open NativeZeroGraft (Shell plain item)
open NativeGraftRanks (scan offset size)
open OrderedCuts (rank)
open MarkTree (Site)
variable {A X : Type*} (patch : A→ClockTree) (labels : A→List X) (index : (a : A)→X→Site (patch a))

theorem emitted (s : Shell A) (lo : Nat) (tail : List (X×Nat)) (x : X) (k : Nat)
    (held : (x,k)∈(scan patch labels index s lo tail).2) :
    (x,k)∈tail ∨ ∃z : Site (plain s),x∈labels (item s z) ∧ k=lo+offset patch s z+rank (index (item s z) x) := by
  induction s generalizing lo tail with
  | pocket a =>
    change (x,k)∈NativeGraftRanks.emit patch labels index a lo tail at held
    rw [NativeGraftRanks.emitted] at held
    rcases List.mem_append.mp held with here|past
    · obtain ⟨y,mem,eq⟩ := List.mem_map.mp here
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .inr ⟨.vertex false,mem,by change lo+rank (index a y)=lo+0+rank (index a y);rw [Nat.add_zero]⟩
    · exact .inl past
  | branch l w r il ir =>
    rcases ir _ _ held with rest|⟨z,mem,eq⟩
    · rcases il _ _ rest with old|⟨z,mem,eq⟩
      · exact .inl old
      · exact .inr ⟨.left z,mem,eq⟩
    · refine .inr ⟨.right z,mem,?_⟩
      change k=lo+(size patch l+offset patch r z)+rank (index (item r z) x)
      simpa only [NativeGraftRanks.extent,Nat.add_assoc] using eq

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeGraftedClocks (Root)
open NativeOrdinaryGraftedService (field mounted address)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {source : Fin n} {mask : SourceMask es source} {q : mask.Quotient}
    {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
    {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : NativeAtomBank.Bank q limit p idx ε}
    (r : Root bank)

theorem origin (x : Site (mounted r)) (v : Vertex q) (d : Fin 4)
    (saved : (v,d)∈(NativeOrdinaryGraftedMetric.table r).get ⟨rank x,OrderedCuts.rank_lt x⟩) :
    ∃z : Site (plain r.shell),v∈NativeGraftedNames.labels (item r.shell z) ∧
      d∈(field (item r.shell z)).digits v ∧ address r z v d=x := by
  let i : Fin (rank.lpack (mounted r)) := ⟨rank x,OrderedCuts.rank_lt x⟩
  have read : (NativeOrdinaryGraftedMetric.table r).get i=
      ((BusinessIndex.bucketed (NativeOrdinaryGraftedMetric.destination r) (NativeOrdinaryGraftedService.emit r)).get i).map Prod.fst := Vector.getElem_map _ i.isLt
  rw [read] at saved
  obtain ⟨⟨pair,k⟩,hit,eq⟩ := List.mem_map.mp saved
  change pair=(v,d) at eq
  subst pair
  rw [BusinessIndex.bucketed_at] at hit
  obtain ⟨record,yes⟩ := List.mem_filter.mp hit
  have found := of_decide_eq_true yes
  unfold NativeOrdinaryGraftedMetric.destination at found
  split at found
  next hk =>
    have place : k=rank x := congrArg Fin.val (Option.some.inj found)
    obtain ⟨z,listed,atZ⟩ := (emitted (fun z => (field z).tree) NativeOrdinaryGraftedService.labels
      (fun z a => (field z).enter a.1 a.2) r.shell 0 [] (v,d) k record).resolve_left (by simp)
    obtain ⟨w,legal,bin⟩ := List.mem_flatMap.mp listed
    obtain ⟨dg,active,pair⟩ := List.mem_map.mp bin
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    refine ⟨z,legal,active,NativeGraftRanks.injective _ ?_⟩
    change rank (address r z w dg)=rank x
    exact (NativeGraftRanks.quote (fun a => (field a).tree) r.shell none z ((field (item r.shell z)).enter w dg)).trans
      ((by simpa only [Nat.zero_add] using atZ.symm : offset (fun a => (field a).tree) r.shell z+
        rank ((field (item r.shell z)).enter w dg)=k).trans place)
  next => contradiction

theorem tape (T : NativeOrdinaryGraftedMetric.Tape r) (x : Site (mounted r)) (v : Vertex q) (d : Fin 4)
    (saved : (v,d)∈T.bins.get ⟨rank x,OrderedCuts.rank_lt x⟩) :
    ∃z : Site (plain r.shell),NativeShadowGroups.embed q v∈(item r.shell z).raw.leaves ∧
      d∈(field (item r.shell z)).digits v ∧ address r z v d=x := by
  rw [T.emitted] at saved
  obtain ⟨z,legal,active,same⟩ := origin r x v d saved
  exact ⟨z,(NativeGraftedNames.label _ _).mp legal,active,same⟩

end UndirectedSSSP.NativeMountedPortStream
