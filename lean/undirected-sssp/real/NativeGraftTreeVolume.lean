import NativeClockVolume
import NativeGraftInventory

/-! Linear size of the actual grafted forest before callback separation.
Each positive pocket pays for its own local clock; residual pockets use
one leaf. The payment comes from the exact outer leaf partition. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeGraftTreeVolume
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Zone Root Forest)
open NativeZeroGraft (Shell groups put)
open OrderedCuts (rank)
open NativeCappedForest (ClockTree)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}

theorem entry (e : Entry q limit p index ε) : rank.lpack e.out.clock.tree≤2*e.tree.leaves.length := by
  rw [e.exact]
  let out := NativeVariableClocks.build q limit p index e.root e.tree e.stored ε
  have size := NativeClockVolume.clipped out.base (by norm_num [NativeRadialCompiler.parameters])
  change rank.lpack out.clock.tree≤out.piece.block.size+out.piece.block.size at size
  have same := NativeVariableClocks.size q limit p index e.root e.tree e.stored ε
  change out.piece.block.size=e.tree.leaves.length at same
  exact size.trans_eq (by rw [same];omega)

theorem pocket (z : NativeAtomPockets.Pocket q) (kept : z∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1) :
    rank.lpack (NativeAtomPockets.clock (NativeAtomPockets.chosen b z))≤2*z.leaves.length := by
  cases read : NativeAtomPockets.chosen b z with
  | none =>
    have nonempty := NativeClockVolume.tree_positive z
    change 1≤2*z.leaves.length
    omega
  | some e =>
    obtain ⟨x,atX,warm,own⟩ := NativeAtomPockets.picked b z read
    have injective : Function.Injective (NativeShadowGroups.embed q) := by
      intro x y same
      exact Sum.inr.inj ((NativeShadowMerge.numbering q).injective same)
    have unique := (p.valid.unique e.root e.tree e.stored).map injective
    have within : e.tree.leaves.map (NativeShadowGroups.embed q)⊆z.leaves := by
      intro a held
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp held
      exact (NativeBufferedCuts.closed (NativeVariableCenters.actual_read q p e.stored) z kept own atX warm (.inr v)).mpr ⟨v,hv,rfl⟩
    have count := unique.length_le_of_subset within
    rw [List.length_map] at count
    exact (entry e).trans (Nat.mul_le_mul_left 2 count)

theorem put_size {X : Type*} (patch : X → ClockTree) (shell : Shell X) (roof : Option ℝ) :
    rank.lpack (put patch shell roof)=((groups shell).map (fun x => rank.lpack (patch x))).sum := by
  induction shell generalizing roof with
  | pocket x =>
    cases roof <;> simp [put,NativeZeroGraft.clip,groups,NativeClockVolume.cap_size]
  | branch l h r il ir =>
    simp only [put,rank.lpack,groups,List.map_append,List.sum_append,il,ir]

theorem sum_bound {X : Type*} (xs : List X) (f g : X → Nat) (c : Nat)
    (bound : ∀x∈xs,f x≤c*g x) : (xs.map f).sum≤c*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    have first := bound a (by simp)
    have rest := ih (fun x hx => bound x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add first rest

theorem root (r : Root b) (actual : r.raw∈NativeBufferedForest.run q limit) :
    rank.lpack r.tree≤2*r.raw.leaves.length := by
  have every (z : Zone b) (listed : z∈groups r.shell) : rank.lpack z.tree≤2*z.raw.leaves.length := by
    obtain ⟨x,hx⟩ := NativeZeroGraft.reached r.shell z listed
    have kept := r.kept actual x
    rw [hx] at kept
    simpa only [Zone.tree,z.stored] using pocket (b:=b) z.raw kept
  have bound := sum_bound (groups r.shell) (fun z => rank.lpack z.tree) (fun z => z.raw.leaves.length) 2 every
  have names := congrArg List.length (NativeForestVolume.cut_names (fun h => decide (h<1)) r.raw)
  rw [←r.pockets,List.flatMap_map,List.length_flatMap] at names
  rw [r.built,put_size]
  exact bound.trans_eq (congrArg (2*·) names)

theorem forest (f : Forest b) :
    ((List.finRange f.roots.size).map (fun i => rank.lpack f.roots[i].tree)).sum≤130*q.addresses.size := by
  have each := sum_bound (List.finRange f.roots.size) (fun i => rank.lpack f.roots[i].tree)
    (fun i => f.roots[i].raw.leaves.length) 2 (fun i _ => root f.roots[i] (f.member i))
  have stored := congrArg (fun xs : List (Root b) => (xs.flatMap (fun r => r.raw.leaves)).length)
    (NativeGraftInventory.array_indices f.roots)
  have raw := congrArg (fun xs => (xs.flatMap NativeMergeHierarchy.Tree.leaves).length) f.sources
  simp only [List.flatMap_map,List.length_flatMap] at stored raw
  have counted := (NativeBufferedForest.partition q limit).length_eq
  rw [List.length_flatMap,List.length_finRange] at counted
  have hosts := (NativeRadialCompiler.referenceGraph q).reference.index.size_le
  rw [stored,raw,counted] at each
  omega

end UndirectedSSSP.NativeGraftTreeVolume
