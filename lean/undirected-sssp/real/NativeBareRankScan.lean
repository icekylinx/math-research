import NativeBareRanks
import NativeShellDiscovery

/-! All local bare radius indices are placed by one graph traversal.
Successful discoveries alone perform predecessor searches. The root of
each real comparison component starts at its attained minimum's index. -/
noncomputable section
namespace UndirectedSSSP.NativeBareRankScan

open scoped NNReal BigOperators
open NativeShellTraversal (Rows Task Result)
open LocalArms (Uses)
open Bottleneck (Path)
variable {n m : Nat}

private theorem comparison_work (adj : Rows n) (query : Fin n → Nat → Nat × Nat) (fee : Nat)
    (bound : ∀ x j,(query x j).2≤fee) (f : Nat) (seen : Vector Bool n) (todo : List (Task n)) :
    (NativeShellTraversal.run adj query f seen todo).comparisons≤fee*(NativeShellTraversal.run adj query f seen todo).entries.length := by
  induction f generalizing seen todo with
  | zero => simp [NativeShellTraversal.run]
  | succ f ih =>
    cases todo with
    | nil => simp [NativeShellTraversal.run]
    | cons u us =>
      cases old : seen.get u.record.site
      · have rest := ih (seen.set u.record.site.val true u.record.site.isLt)
          (NativeShellTraversal.children adj u (NativeShellTraversal.read query u).1++us)
        have one : (NativeShellTraversal.read query u).2≤fee := by cases eq : u.hint <;> simp [NativeShellTraversal.read,eq,bound]
        simp only [NativeShellTraversal.run,old,Bool.false_eq_true,ite_false,List.length_cons,Nat.mul_add,Nat.mul_one]
        omega
      · simpa [NativeShellTraversal.run,old] using ih seen us

variable {k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "M" => (ReferenceRadialAuxiliary.compile out eta positive).size
local notation "bare" => (F).bare
local notation "E" => NativeBareMetrics.rows out eta positive limit nonzero
local notation "flags" => NativeBareComponents.flags out eta positive limit nonzero
local notation "net" => NativeBareComponents.links (E) flags
local notation "rad" => NativeBarePriceEdges.radius out eta positive limit nonzero
local notation "comp" => NativeBareComponents.comparisonAt out eta positive limit nonzero
local notation "parts" => NativeBareComponents.comparison out eta positive limit nonzero
local notation "roots" => NativeBareTables.roots out eta positive limit nonzero
local notation "Block" => NativeBareTables.Block out eta positive limit nonzero
local notation "ri" => NativeBareRanks.rIndex out eta positive limit nonzero
local notation "probe" => NativeBareRanks.query out eta positive limit nonzero false
local notation "near" => NativeBareComponents.Comparison out eta positive limit nonzero

def seeds : List (Task Q) := let min := roots
                             List.ofFn (fun c : Block => ⟨⟨min.get c,none,0⟩,none⟩)
def adjacent := (RadialCondensation.outgoing (net)).map (List.map (fun v => (v,())))

theorem step_at (x y : Fin Q) : (y,())∈(adjacent out eta positive limit nonzero).get x ↔ ∃i,Uses bare x i y ∧ near x y := by
  rw [adjacent,show ((_ : Vector _ _).map _).get x=_ from Vector.getElem_map _ x.isLt]
  have cc := NativeBareComponents.exact_step (E) flags x y
  have edge : NativeBareComponents.Step (E) flags x y ↔ ∃i,Uses bare x i y ∧ near x y := by
    rw [NativeBareMetrics.rows_eq]
    exact ⟨fun ⟨i,e,yes⟩ => ⟨i,e,(NativeBareComponents.flag_at out eta positive limit nonzero e).mp yes⟩,
      fun ⟨i,e,yes⟩ => ⟨i,e,(NativeBareComponents.flag_at out eta positive limit nonzero e).mpr yes⟩⟩
  change (y,())∈((RadialCondensation.outgoing (net)).get x).map (fun v => (v,())) ↔ _
  simpa using (RadialCondensation.outgoing_iff (net) x y).trans (cc.trans edge)

def run := NativeShellTraversal.run (adjacent out eta positive limit nonzero).get probe (Q+2*M) (Vector.replicate Q false) (seeds out eta positive limit nonzero)
local notation "result" => run out eta positive limit nonzero
local notation "todo" => seeds out eta positive limit nonzero
local notation "adj" => (adjacent out eta positive limit nonzero).get
private abbrev records := (result).entries.map Prod.fst

private theorem mass : (∑x : Fin Q,(adj x).length)=(net).length := by
  have size (x : Fin Q) : (adj x).length=((RadialCondensation.outgoing (net)).get x).length := by
    have read : adj x=((RadialCondensation.outgoing (net)).get x).map (fun v => (v,())) := Vector.getElem_map _ x.isLt
    rw [read,List.length_map]
  simp_rw [size]
  exact (NativeRadialEnvelope.reverseRows_mass _).trans (List.length_map _)

private theorem members : (parts).1≤Q := by
  have unique : Function.Injective (roots).get := by
    intro i j eq
    exact (NativeBareTables.minimum out eta positive limit nonzero i).1.symm.trans
      ((congrArg comp eq).trans (NativeBareTables.minimum out eta positive limit nonzero j).1)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ unique

private theorem budget : TightTreeRecovery.pendingWork adj Finset.univ ((todo).map Task.record)≤Q+2*M := by
  simp only [TightTreeRecovery.pendingWork,List.length_map,seeds,List.length_ofFn,mass]
  exact Nat.add_le_add (members out eta positive limit nonzero) (NativeBareComponents.size (E) flags)

private theorem zero_agrees (x : Fin n) : (Vector.replicate n false).get x=false ↔ x∈(Finset.univ : Finset (Fin n)) := by
  rw [show (Vector.replicate n false).get x=false from Vector.getElem_replicate _]
  simp

private theorem projection : records out eta positive limit nonzero=Discovery.run adj Finset.univ ((todo).map Task.record) := by
  apply (NativeShellTraversal.project adj probe (Q+2*M) (Vector.replicate Q false) todo).1.trans
  exact (TightTreeRecovery.runFor_spec _ _ _ _ _ zero_agrees (budget out eta positive limit nonzero)).1

theorem complete (x : Fin Q) : x∈Discovery.sites (records out eta positive limit nonzero) := by
  rw [projection]
  let output := Discovery.run adj Finset.univ ((todo).map Task.record)
  let Has (u : Fin Q) := u∈Discovery.sites output
  have root (a : Block) : Has ((roots).get a) := by
    let t : Task Q := ⟨⟨(roots).get a,none,0⟩,none⟩
    have seeded : t∈todo := List.mem_ofFn.mpr ⟨a,rfl⟩
    exact Discovery.pending adj Finset.univ ((todo).map Task.record) t.record (List.mem_map_of_mem seeded) (Finset.mem_univ _)
  have extend {u v : Fin Q} (p : Path (fun a b => ∃i,Uses bare a i b ∧ near a b) u v) (old : Has u) : Has v := by
    induction p with
    | nil => exact old
    | @cons a b c edge _ ih =>
      obtain ⟨e,used,eq⟩ := List.mem_map.mp old
      apply ih (Discovery.closed adj Finset.univ ((todo).map Task.record) e used b () _ (Finset.mem_univ _))
      rw [eq]
      exact (step_at out eta positive limit nonzero a b).mpr edge
  exact extend ((NativeBareComponents.comparison_exact out eta positive limit nonzero _ _).mp
    (NativeBareTables.minimum out eta positive limit nonzero (comp x)).1) (root _)

theorem once : (Discovery.sites (records out eta positive limit nonzero)).Nodup := projection out eta positive limit nonzero ▸ Discovery.unique _ _ _

theorem size : (result).entries.length=Q := by
  let sites := Discovery.sites (records out eta positive limit nonzero)
  have sub : sites⊆List.finRange Q := fun ⦃_⦄ _ => FiniteMetric.member_range _
  have all : List.finRange Q⊆sites := fun ⦃x⦄ _ => complete out eta positive limit nonzero x
  have eq := le_antisymm (List.subperm_of_subset (once out eta positive limit nonzero) sub).length_le
    (List.subperm_of_subset (List.nodup_finRange Q) all).length_le
  simpa only [sites,Discovery.sites,records,List.length_map,List.length_finRange] using eq

private theorem root_index (a : Block) : ri ((roots).get a)=0 := by
  let x := (roots).get a
  have cc := (NativeBareTables.minimum out eta positive limit nonzero a).1
  have eq : NativeBareTables.base out eta positive limit nonzero (comp x)=rad x := by rw [show comp x=a from cc]; rfl
  change NativeBareRanks.level _ (rad x)=0
  rw [eq]
  by_cases pos : 0<rad x
  · obtain ⟨l,r⟩ := NativeBareRanks.bracket (rad x) (rad x) pos le_rfl
    apply NativeBareRanks.same _ _ l r
    · simp
    · simp [pos]
  · exact dite_eq_right (fun h => pos h.1)

private theorem values (v) (mem : v∈(result).entries) : v.2=ri v.1.site := by
  have neighbor (a b : Fin Q) (edge : (b,())∈adj a) : (probe b (ri a)).1=ri b := by
    obtain ⟨i,e,low⟩ := (step_at out eta positive limit nonzero a b).mp edge
    exact NativeBareRanks.neighbor out eta positive limit nonzero e low
  apply NativeShellTraversal.sound adj probe ri neighbor _ _ _ _ v mem
  intro t ht
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp ht
  exact root_index out eta positive limit nonzero a

def levels := NativeShellDiscovery.scatter (result).entries

theorem level (x : Fin Q) : (levels out eta positive limit nonzero).get x=ri x := by
  apply NativeShellDiscovery.scatter_read _ (values out eta positive limit nonzero)
  obtain ⟨r,listed,hit⟩ := List.mem_map.mp (complete out eta positive limit nonzero x)
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp listed
  exact ⟨v,mem,hit⟩

theorem work : (result).pops≤Q+2*M ∧ (result).scans≤2*M ∧ (result).comparisons≤Q*(Accounting.T n+8) := by
  have p := NativeShellTraversal.project adj probe (Q+2*M) (Vector.replicate Q false) todo
  have scan := (TightTreeRecovery.scans_le _ _ _ _ _ zero_agrees (budget out eta positive limit nonzero)).trans
    ((mass out eta positive limit nonzero).le.trans (NativeBareComponents.size (E) flags))
  have count := comparison_work adj probe (NativeBareRanks.fee n) (NativeBareRanks.fee_at out eta positive limit nonzero false)
    (Q+2*M) (Vector.replicate Q false) todo
  change (result).comparisons≤NativeBareRanks.fee n*(result).entries.length at count
  rw [size,Nat.mul_comm] at count
  exact ⟨p.2.1.le.trans (TightTreeRecovery.pops_le ..),p.2.2.le.trans scan,count.trans (Nat.mul_le_mul_left _ (NativeBareRanks.fee_bound n))⟩

end UndirectedSSSP.NativeBareRankScan
