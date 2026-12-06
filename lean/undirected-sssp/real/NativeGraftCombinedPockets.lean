import NativeGraftInnerSources

/-! Materialize the certificate source tree for a complete outer
zero cut. Retain each original connecting endpoint. A residual packet
has a genuine zero quote and an occupied packet uses the atom tree
with its own capped numerical link prices. -/
noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftCombinedPockets
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftCombinedNames (Count encode uncode)
open NativeGraftInnerSources (Shape projection old)
open NativeMergeHierarchy (Tree Link)
open NativeClockGaps (Leg)
open NativeCertificateOrder (start)
open NativeRecordLegs (Outer)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (b : Bank q limit p index ε)
local notation "state" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "native" => NativeMergeHierarchy.forest (state)
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "pts" => NativeGraftCombinedNames.points q

structure Law (z : Outer q) (t : Shape q) : Prop where
  joined : t.Joined
  unique : t.leaves.Nodup
  contains : ∀x∈z.leaves,old q x∈t.leaves
  contained : ∀y∈t.leaves,projection q y∈z.leaves
  edge : ∀f∈t.links,∃leg : Leg G pts f.tail f.head,leg.cost≤(f.id:ℝ)

theorem head {N : Nat} {I W : Type*} (t : Tree N I W) (joined : t.Joined) {e : Link N I W} (seen : e∈t.links) : e.head∈t.leaves := by
  induction t with
  | leaf x => cases seen
  | join l f r il ir =>
    rcases List.mem_cons.mp seen with rfl|below
    · exact List.mem_append_right _ joined.2.1
    · rcases List.mem_append.mp below with left|right
      · exact List.mem_append_left _ (il joined.2.2.1 left)
      · exact List.mem_append_right _ (ir joined.2.2.2 right)

theorem origin (x : Fin (NativeMemoryGraft.sourceCount q)) :
    (pts).site (old q x)=(NativePlanningLegs.points q).site x ∧ (pts).offset (old q x)=(NativePlanningLegs.points q).offset x := by
  simp [old,NativeGraftCombinedNames.points,NativeGraftCombinedNames.inverse,NativeGraftCombinedNames.coords]

theorem actual (eps : 0<ε) (z : Outer q) (inCut : z∈NativeCutComponents.cuts (native) 1) (joined : z.Joined)
    (unique : z.leaves.Nodup) : Law z (build b z) := by
  obtain ⟨t,kept,same,selected⟩ := NativeGraftCutLookup.actual b z inCut
  unfold build
  rw [selected]
  cases chosen : NativeAtomPockets.chosen b t with
  | none =>
    let f := old q
    have names : (residual z).leaves=z.leaves.map f := NativeGraftSourceMap.leaves .. 
    refine ⟨NativeGraftSourceMap.joined _ _ _ z joined,names ▸ unique.map (NativeGraftInnerSources.old_inj q),
      fun _ inside => names ▸ List.mem_map_of_mem inside,?_,?_⟩
    · intro y hy
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp (names ▸ hy)
      change projection q (old q x)∈z.leaves
      rw [NativeGraftInnerSources.old_proj];exact mem
    · intro edge stored
      apply NativeGraftSourceMap.priced (old q) (fun _ => (0:ℝ≥0)) (fun _ => (0:ℝ)) (fun x => (x:ℝ)) _ origin edge stored
      intro e member
      have coordinate := NativeGraftResidualCoordinates.actual t kept chosen e.tail e.head
        ((same _).mpr (NativeGraftResidualCoordinates.tail z joined member)) ((same _).mpr (head z joined member))
      refine ⟨⟨0,?_,0,?_⟩,by simp [NativeClockGaps.Leg.cost]⟩
      · rw [coordinate.1];exact .point _
      · rw [coordinate.2,sub_self,abs_zero,NNReal.coe_zero]
  | some e =>
    have names := NativeGraftCutLookup.complete b kept chosen
    refine ⟨NativeGraftInnerSources.joined e,NativeGraftInnerSources.nodup e,?_,?_,NativeGraftInnerSources.route e eps⟩
    · intro x member
      obtain ⟨v,atV,rfl⟩ := (names x).mp ((same x).mpr member)
      exact NativeGraftInnerSources.retained e v atV
    · intro y member
      obtain ⟨v,atV,eq⟩ := NativeGraftInnerSources.controlled e y member
      exact (same _).mp ((names _).mpr ⟨v,atV,eq.symm⟩)

end UndirectedSSSP.NativeGraftCombinedPockets
