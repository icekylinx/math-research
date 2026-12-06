import NativeBufferedOwnerChain
import NativePhysicalOuterOffers

/-! Resolve a pair of portals in distinct actual children to the numeric
address used by the exterior quotation reader. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeBufferedOwnerQueries
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupKeys (Member)
open NativeGroupProjection (address)
open NativeBufferedMeet (Meet)
open NativeBufferedOwnerChain (at_root at_group vectorNames)
open NativeBufferedHostOwners (rebuild Tagged)
open NativeMergeHierarchy (Tree)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
    (q : mask.Quotient) (limit : Nat)
local notation "rows" => NativeShadowMerge.records q limit
local notation "idx" => NativeRosterDirectory.build rows
local notation "bank" => NativeShadowChildren.build q limit idx
local notation "kids" => NativeShadowChildren.index q limit idx bank
local notation "make" => rebuild kids
local notation "N" => NativeGraftSourceProgram.oldCount q
local notation "roots" => NativeShadowRootOrder.roots q limit

variable (g : Member (NativeShadowMerge.records q limit)) (l r : NativeRecordLegs.Outer q)
    (e : NativeGraftCombinedForest.Edge q) (fork : g.val.tree=.join l e r)
local notation "plan" => NativeShadowFinish.build q limit idx g l r e fork
local notation "layout" => NativeRosterFinish.directory rows idx g l r e fork
local notation "roster" => (idx).kids (address rows g)
local notation "d" => ((idx).data.get (address rows g)).size
local notation "region" => fun i => ((layout).children ((plan).order.get i).1).tree.leaves

theorem query (i j : Fin (d-1+1)) (different : i≠j) (x y : Fin N) (hx : x∈region i) (hy : y∈region j) :
    NativeForestLCA.query (NativePhysicalOuterOffers.parents q limit) x y=some (address rows g).val := by
  let ts := NativeBufferedHostOwners.run q limit
  let ns := ts.map NativePhysicalOuterOffers.label
  obtain ⟨t,registered,m⟩ := at_root q limit g (at_group q limit g l r e fork i j different x y hx hy)
  obtain ⟨u,v,ux,vy,owner⟩ := m
  have member : NativePhysicalOuterOffers.label t∈ns := List.mem_map_of_mem registered
  obtain ⟨k,atK,eq⟩ := List.mem_iff_getElem.mp member
  let slot : Fin ns.toArray.size := ⟨k,by simpa using atK⟩
  have saved : ns.toArray.toVector.get slot=NativePhysicalOuterOffers.label t := eq
  have names : ns.flatMap Tree.leaves=(NativeBufferedForest.run q limit).flatMap Tree.leaves := by
    rw [←NativeBufferedHostOwners.actual]
    simp [ns,ts,List.flatMap_map,NativePhysicalOuterOffers.label,NativeBufferedHostOwners.erase,
      NativeGraftSourceMap.leaves]
  have unique := (NativeBufferedForest.partition q limit).nodup_iff.mpr (List.nodup_finRange _)
  have noDups : (NativeForestLCA.names ns.toArray.toVector).Nodup := by rw [vectorNames,names];exact unique
  have atRoot (t0 : _) (occurs : ns.toArray.toVector.get slot=t0) (m0 : ∃ a b : MarkTree.Site (NativeMergeLCA.shape t0),
      NativeMergeLCA.name t0 a=x ∧ NativeMergeLCA.name t0 b=y ∧
      NativeMergeLCA.key t0 (NativeVirtualRosters.lca a b)=(address rows g).val) :
      NativeForestLCA.query (NativeForestLCA.prepare ns.toArray.toVector) x y=some (address rows g).val := by
    subst t0
    obtain ⟨a,b,ha,hb,hh⟩ := m0
    rw [←ha,←hb,NativeForestLCA.same_root _ noDups slot,hh]
  exact atRoot _ saved ⟨u,v,ux,vy,owner⟩


open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
variable {ε : ℝ≥0} {prep : Prepared q (seed q limit) (back q limit)} {cap : NativeAtomCapIndex.Compiled q limit}
  {atoms : NativeAtomBank.Bank q limit prep cap ε} {f : Forest atoms} {d0 : Directory atoms f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d0 fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => NativeMemoryJobs.Handle q D
local notation "on" => NativeMemoryJobs.enabled q P D
local notation "source" => NativeMemoryCertificateOrigins.origin out eps

theorem forward (x y : H) (hx : on x=true) (hy : on y=true) (i j : Fin (d-1+1))
    (order : i<j) (atI : source x∈region i) (atJ : source y∈region j) (positive : e.height≠0) :
    ∃z,NativePhysicalOuterOffers.readQuote out eps x y=some z ∧
      z.amount=(NativeGraftMixedBoundaries.fare plan i j).toNNReal :=
  NativePhysicalOuterOffers.forward_read out eps g l r e fork x y hx hy i j order atI atJ positive
    (query q limit g l r e fork i j order.ne _ _ atI atJ)

end UndirectedSSSP.NativeBufferedOwnerQueries
