import NativeMountedTapeCoordinates
import NativeExteriorGateEnvelopes
import NativeExteriorMassRatios

/-! Sum the actual exterior candidate purchases over the whole mounted
forest using their preplacement normalized widths. The original buffered
DFS groups retain their own possibly positive zero-pocket edge masses. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
namespace UndirectedSSSP.NativeMountedExteriorBudget
open scoped NNReal BigOperators
open NativeMergeHierarchy (Tree Link)
open NativeGroupRosters (Entry walk)
open NativeExteriorMassRatios (mass bill live)
open NativeCertificateRestrictions (Node)
variable {N : Nat} {I : Type*}

def ratio (cost : Link N I Nat→ℝ) (price : Nat→ℝ) (k : Nat) (a : Entry N I) : ℝ :=
  match a.tree with
  | .leaf _ => 0
  | .join l e r => if 0<e.height ∧ e.height%2=k then mass cost (.join l e r)/price e.height else 0

private theorem walked (cost : Link N I Nat→ℝ) (price : Nat→ℝ) (k : Nat)
    (t : Tree N I Nat) (p : Option NativeGroupRosters.Parent) (start : Nat) (tail : List (Entry N I)) :
    ((walk t p start tail).entries.map (ratio cost price k)).sum=
      bill cost price k t (p.map Prod.snd)+(tail.map (ratio cost price k)).sum := by
  induction t generalizing p start tail with
  | leaf => simp [walk,ratio,bill]
  | join l e r il ir =>
    simp only [walk,ir,il,Option.map_some,NativeHeightRosters.owner_height,bill,NativeHeightRosters.shared_height]
    by_cases shared : p.map Prod.snd=some e.height
    · simp [shared,live];ring
    · by_cases qualify : 0<e.height ∧ e.height%2=k
      · simp [shared,qualify,ratio,live];ring
      · simp [shared,qualify,ratio,live];ring

private theorem collected (cost : Link N I Nat→ℝ) (price : Nat→ℝ) (k : Nat)
    (ts : List (Tree N I Nat)) (start : Nat) (past : List (Entry N I)) :
    ((NativeForestCatalog.run ts start past).entries.map (ratio cost price k)).sum=
      (ts.map (fun t => bill cost price k t none)).sum+(past.map (ratio cost price k)).sum := by
  induction ts generalizing start past with
  | nil => simp [NativeForestCatalog.run]
  | cons t ts ih =>
    simp only [NativeForestCatalog.run,ih,walked,List.map_cons,List.sum_cons,Option.map_none]
    ring

open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGroupKeys (Member)
open NativeRecordLegs (Outer)
open NativeMountedExteriorInstall (group charge book pack residents ordered)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {bank : NativeAtomBank.Bank q limit p idx ε}
local notation "rows" => NativeShadowMerge.records q limit
local notation "catalog" => NativeCatalogBoundaries.catalog (NativeShadowMerge.records q limit)
local notation "roots" => NativeCatalogBoundaries.trees (NativeShadowMerge.records q limit)
local notation "cost" => NativeCatalogTours.charge q
local notation "fare" => fun h : Nat => (NativeShadowFinish.price q limit h:ℝ)
local notation "size_" => (NativeGateIndex.table q limit).values.size
local notation "count" => NativeMemoryGraft.sourceCount q

include bank in
theorem original (k : Nat) : ((catalog).entries.map (ratio cost (fare) k)).sum≤4*(count:ℝ) := by
  have one (t : Outer q) (listed : t∈roots) : bill cost (fare) k t none≤4*(t.links.length:ℝ) := by
    obtain ⟨r,stored⟩ := (NativeMergeHierarchy.mem_forest _ _).mp listed
    apply NativeExteriorMassRatios.bound cost (fare) size_ _ _ t (NativeIntegerRouting.ordered rows t listed) _ _ _ k
    · intro h hp hi
      exact_mod_cast NativeOuterMetric.positive q limit h (Nat.lt_succ_of_le hi) hp
    · intro a b hp inc last
      exact_mod_cast NativeGatePlateauMultiplicity.growth q limit a b hp inc last
    · intro e he
      obtain ⟨raw,_,_,same⟩ := NativeOuterMetric.numbered q limit r t stored e he
      exact same ▸ Nat.le_of_lt_succ raw.height.isLt
    · intro u l R e pos hp z hz
      exact_mod_cast NativeExteriorGateEnvelopes.actual bank stored u pos hp z hz
    · intro e _
      exact NNReal.coe_nonneg _
  have each (ts : List (Outer q)) (all : ts⊆roots) :
      (ts.map (fun t => bill cost (fare) k t none)).sum≤4*((ts.flatMap Tree.leaves).length:ℝ) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have below := ih (fun _ h => all (List.mem_cons_of_mem _ h))
      have costT := one t (all List.mem_cons_self)
      have sizeT (t : Outer q) : t.links.length+1=t.leaves.length := by
        induction t with
        | leaf => rfl
        | join l e r il ir => simp only [Tree.links,Tree.leaves,List.length_cons,List.length_append];omega
      have fit : (t.links.length:ℝ)≤t.leaves.length := by exact_mod_cast (show t.links.length≤t.leaves.length by have := sizeT t;omega)
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,Nat.cast_add]
      linarith only [below,costT,fit]
  have eq := collected cost (fare) k roots 0 []
  change ((NativeForestCatalog.run (roots) 0 []).entries.map _).sum≤_
  rw [eq,List.map_nil,List.sum_nil,add_zero]
  have volume := (NativeForestVolume.all_names _ (NativeIntegerRouting.good rows)).length_eq
  change ((roots).flatMap Tree.leaves).length=(List.finRange count).length at volume
  have use := each roots (fun _ h => h)
  rwa [volume,List.length_finRange] at use

variable (f : NativeGraftedClocks.Forest bank) (C : Nat) (cp : 0<C)
local notation "view" => NativeRosterDirectory.build (NativeShadowMerge.records q limit)
local notation "wd" => NativeBufferedWidths.width idx ε
local notation "unitAt" => NativeBufferedScaleSlots.unit (NativeBufferedScaleSlots.slots bank C cp) (NativeBufferedWidths.width idx ε)
local notation "bought" => group (book f) (view)

def invoice (denom : Nat→Nat→ℝ) (a : Member rows) : ℝ :=
  match a.val.tree with
  | .leaf _ => 0
  | .join _ e _ => charge (bought a)/(denom e.height a.val.node)

def weighted := invoice f (unitAt)

def degree (a : Member rows) := ((view).data.get (NativeGroupProjection.address rows a)).size

def Covers (denom : Nat→Nat→ℝ) := ∀(a : Member rows) (l r : Outer q) (e : NativeGraftCombinedForest.Edge q),
    a.val.tree=l.join e r → 0<e.height → wd e.height≤2*denom e.height a.val.node

theorem payment (denom : Nat→Nat→ℝ) (covers : Covers (q:=q) (limit:=limit) (idx:=idx) (ε:=ε) denom)
    (eps : 0<ε) (a : Member rows) :
    (ε:ℝ)*invoice f denom a≤512*(ratio cost (fare) 0 a.val+ratio cost (fare) 1 a.val)+128*(degree a:ℝ) := by
  cases original : a.val.tree with
  | leaf =>
    simp only [invoice,original,ratio,mul_zero,add_zero,zero_add]
    positivity
  | join l e r =>
    by_cases hp : 0<e.height
    · have nz := hp.ne'
      have source := NativeMountedExteriorInstall.charged (view) a l r e original
        (residents (book f) (view) a l r e original) (ordered (book f) (view) a l r e original)
      have eq : (bought a)=pack (view) a l r e original (residents (book f) (view) a l r e original)
          (ordered (book f) (view) a l r e original) := by
        unfold group
        split
        next x bad => rw [original] at bad;contradiction
        next l0 e0 r0 read =>
          cases original.symm.trans read
          simp [nz]
      rw [←eq,NativeCatalogTours.mass,original] at source
      let v := denom e.height a.val.node
      have strict := covers a l r e original hp
      rw [NativeBufferedWidths.width_eq idx ε _ nz] at strict
      have bounded := NativeShadowFinish.bound q limit (view) a l r e original ⟨0,NativeRosterFinish.size_positive rows (view) a l r e original⟩
      have positive : 0<(fare e.height) := by exact_mod_cast NativeOuterMetric.positive q limit _ bounded hp
      have small : 0<(ε:ℝ) := by exact_mod_cast eps
      have pos : 0<v := by nlinarith only [mul_pos small positive,strict]
      have scale : (ε:ℝ)/v≤64/(fare e.height) := (div_le_div_iff₀ pos positive).mpr (by linarith only [strict])
      have receipts : 0≤charge (bought a) := List.sum_nonneg (by
        intro x hx
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
        exact NNReal.coe_nonneg _)
      change charge (bought a)≤8*mass cost (l.join e r)+2*(fare e.height)*(degree a:ℝ) at source
      let m := mass cost (l.join e r)
      let c := fare e.height
      let d : ℝ := degree a
      have both : ratio cost (fare) 0 a.val+ratio cost (fare) 1 a.val=m/c := by
        rcases Nat.mod_two_eq_zero_or_one e.height with eq|eq <;> simp [ratio,original,hp,eq,m,c]
      simp only [both,invoice,original]
      calc (ε:ℝ)*(charge (bought a)/v) = ((ε:ℝ)/v)*charge (bought a) := by ring
           _ ≤ (64/c)*(8*m+2*c*d) := mul_le_mul scale source receipts (by dsimp only [c];positivity)
           _ = 512*(m/c)+128*d := by field_simp [c,positive.ne'];ring
    · have hz : e.height=0 := Nat.eq_zero_of_not_pos hp
      have nil : bought a=[] := by
        unfold group
        split
        next _ => rfl
        next l0 e0 r0 read =>
          cases original.symm.trans read
          simp [hz]
      simp only [invoice,original,nil,charge,List.map_nil,List.sum_nil,zero_div,mul_zero,ratio,hp,false_and,ite_false,add_zero,zero_add]
      positivity

private theorem degree_bound : (((catalog).entries.attach.map (fun a => (degree a:ℝ))).sum)≤2*(count:ℝ) := by
  classical
  let as := (catalog).entries.attach
  let code := NativeGroupProjection.address rows
  let kids := fun (i : NativeRosterDirectory.Parent rows) => ((view).data.get i).size
  have uniq : as.Nodup := List.nodup_attach.mpr (List.Nodup.of_map NativeGroupRosters.Entry.node (catalog).unique)
  have ordered := uniq.map (NativeGroupProjection.address_injective rows)
  have room : (as.map (fun a => kids (code a))).sum≤(catalog).entries.length := by
    change (as.map (kids ∘ code)).sum≤_
    rw [←List.map_map,←(view).cells,←List.sum_toFinset _ ordered]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
  have counts := (NativeForestCatalog.linear (roots) (NativeIntegerRouting.ordered rows)
    (NativeForestVolume.all_names _ (NativeIntegerRouting.good rows))).2.1
  have native : (catalog).entries.length≤2*count := counts
  have cast (xs : List (Member rows)) : (xs.map (fun a => (degree a:ℝ))).sum=((xs.map (fun a => kids (code a))).sum:Nat) := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih];rfl
  rw [cast]
  exact_mod_cast room.trans native

theorem total (denom : Nat→Nat→ℝ) (covers : Covers (q:=q) (limit:=limit) (idx:=idx) (ε:=ε) denom) (eps : 0<ε) :
    (ε:ℝ)*((catalog).entries.attach.map (invoice f denom)).sum≤4352*(count:ℝ) := by
  let as := (catalog).entries.attach
  let row (k : Nat) := fun a : Member rows => ratio cost (fare) k a.val
  let d := fun a : Member rows => (degree a:ℝ)
  have total (xs : List (Member rows)) :
      (ε:ℝ)*(xs.map (invoice f denom)).sum≤512*((xs.map (row 0)).sum+(xs.map (row 1)).sum)+128*(xs.map d).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have term := payment f denom covers eps a
      change (ε:ℝ)*invoice f denom a≤512*(row 0 a+row 1 a)+128*d a at term
      simp only [List.map_cons,List.sum_cons,mul_add]
      linarith only [ih,term]
  have bounds (k : Nat) : (as.map (row k)).sum≤4*(count:ℝ) := by
    simpa only [as,row,List.attach_map_val] using original (bank:=bank) k
  have paid := total as
  have kids : (as.map d).sum≤2*(count:ℝ) := degree_bound (q:=q) (limit:=limit)
  change (ε:ℝ)*(as.map (invoice f denom)).sum≤_
  linarith only [paid,kids,bounds 0,bounds 1]

theorem actual (eps : 0<ε) :
    (ε:ℝ)*((catalog).entries.attach.map (weighted f C cp)).sum≤4352*(count:ℝ) := by
  apply total f (unitAt) _ eps
  intro a l r e raw hp
  obtain ⟨u,_,read,_,strict⟩ := NativeBufferedScaleRead.actual bank eps C cp a raw hp
  rw [read];exact strict.le

theorem floor (eps : 0<ε) :
    (ε:ℝ)*((catalog).entries.attach.map (invoice f (fun h _ => wd h/2))).sum≤4352*(count:ℝ) :=
  total f _ (fun a l r e raw hp => by linarith) eps

end UndirectedSSSP.NativeMountedExteriorBudget
