import NativeBodyDonors
import NativeWarmHook

/-! First warm installations before a positive donor transfer. Each outstanding
installation is carried by its still nonempty physical bin. Distinct bins have
distinct resident tickets, including at an unfinished prefix of the program. -/

noncomputable section
namespace UndirectedSSSP.NativeWarmInstall

open HandledHeap (Site liveSet)
open NativeBodyDonors (World Good Event)
open NativeDonorBank (Bank Bin Request)
open NativeWarmResidency (Entry)
open NativeWarmCharges (Action)
open NativeOwnerLedger (Route)
open NativeCohortGrowth (hist)

variable {n m : Nat}

def price (s : World n m ℝ) (g : Site m) : Nat :=
  (NativeOwnerCounts.lookup s.counts (s.donors.bins.get g).parent).log2+1

def debt (table : Vector Nat m) : Nat := ∑ g : Site m, table.get g

def Backed (s : World n m ℝ) (tab : Vector Nat m) : Prop :=
  ∀ g, 0<tab.get g → 0<(s.donors.bins.get g).count ∧ tab.get g≤price s g

private theorem resident {s : World n m ℝ} (good : Good s) (g : Site m)
    (active : 0<(s.donors.bins.get g).count) :
    ∃ x, x ∈ liveSet (s.donors.bins.get g).donor.forest :=
  Finset.card_pos.mp (by rwa [(good.bank.local_ g).count])

private theorem parent_before {s : World n m ℝ} (good : Good s) (g : Site m)
    (active : 0<(s.donors.bins.get g).count) : (s.donors.bins.get g).parent<s.counts.size := by
  obtain ⟨x,on⟩ := resident good g active
  obtain ⟨live,parent⟩ := good.bank.owned g x ((good.bank.position g x).mp on)
  obtain ⟨_,loc⟩ := good.names.paths
  simpa [parent] using (loc x (Finset.mem_univ _) live).1

private theorem price_bound {s : World n m ℝ} (good : Good s) (g : Site m) (active : 0<(s.donors.bins.get g).count) :
    price s g ≤ n.log2+1 := by
  obtain ⟨x,on⟩ := resident good g active
  obtain ⟨live,parent⟩ := good.bank.owned g x ((good.bank.position g x).mp on)
  have count := good.counts.read x (Finset.mem_univ _) live
  rw [parent] at count
  simp only [price,NativeOwnerCounts.lookup,count,Option.getD_some,Nat.add_le_add_iff_right]
  have ub : (NativeOwnerLedger.members Finset.univ (hist s.routes) (hist s.routes x)).card ≤ n := by
    simpa using Finset.card_le_univ (NativeOwnerLedger.members Finset.univ (hist s.routes) (hist s.routes x))
  rcases Nat.eq_zero_or_pos (NativeOwnerLedger.members Finset.univ (hist s.routes) (hist s.routes x)).card with eq | pos
  · simp [eq]
  · exact (Nat.le_log2 (pos.trans_le ub).ne').mpr ((Nat.log2_self_le pos.ne').trans ub)

/-- Even an incomplete execution has at most one unpaid log-capacity allowance
per distinct remaining ticket. This bound needs no eventual-completion premise. -/
theorem outstanding {s : World n m ℝ} (good : Good s) (tab : Vector Nat m) (backed : Backed s tab) :
    debt tab ≤ n*(n.log2+1) := by
  let alive (g : Site m) := liveSet (s.donors.bins.get g).donor.forest
  have disjoint : ∀ a ∈ (Finset.univ : Finset (Site m)), ∀ b ∈ (Finset.univ : Finset (Site m)),
      a≠b → Disjoint (alive a) (alive b) := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro x left right
    exact ne (Option.some.inj (((good.bank.position a x).mp left).symm.trans ((good.bank.position b x).mp right)))
  have total : ∑ g : Site m, (alive g).card ≤ n := by
    have count := Finset.card_biUnion (s:=Finset.univ) (t:=alive) (fun a ha b hb ne => disjoint a ha b hb ne)
    have bound := Finset.card_le_univ (Finset.univ.biUnion alive)
    simpa only [count,Fintype.card_fin] using bound
  calc
    debt tab ≤ ∑ g : Site m, (alive g).card*(n.log2+1) := by
      apply Finset.sum_le_sum
      intro g _
      rcases Nat.eq_zero_or_pos (tab.get g) with none | yes
      · simp [none]
      obtain ⟨active,pay⟩ := backed g yes
      have on : 0<(alive g).card := (good.bank.local_ g).count ▸ active
      exact (pay.trans (price_bound good g active)).trans (Nat.le_mul_of_pos_left _ on)
    _ ≤ n*(n.log2+1) := by rw [←Finset.sum_mul]; exact Nat.mul_le_mul_right _ total

structure Shape where
  left : Bool
  depth : Nat
  first : ℝ
  width : ℝ
  cap : ℝ

def Shape.entry (shape : Shape) (value : ℝ) : Entry :=
  ⟨shape.left,shape.depth,shape.first,shape.width,shape.cap,value,.tentative⟩

def minimum (bin : Bin n ℝ) : Option ℝ := bin.donor.minimum.bind fun x => bin.donor.key.get x

private theorem minimum_live {s : World n m ℝ} (good : Good s) (g : Site m) {v : ℝ}
    (priced : minimum (s.donors.bins.get g)=some v) : 0<(s.donors.bins.get g).count := by
  have ok := good.bank.local_ g
  rw [←ok.count,Finset.card_pos]
  cases row : (s.donors.bins.get g).donor.minimum with
  | none => simp [minimum,row] at priced
  | some x =>
    have key : (s.donors.bins.get g).donor.key.get x=some v := by simpa [minimum,row] using priced
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ok.valid.keyLive x).mpr ⟨v,key⟩⟩⟩

structure Issue (m : Nat) where
  flags : Vector Nat m
  action : Option (Action m)
  charge : Nat

/-- The stage can be entered once before the first positive release. Its price
and installed minimum come from the live owner-count cache and physical donor. -/
def first (s : World n m ℝ) (tab : Vector Nat m) (g : Site m) (shape : Shape) : Issue m :=
  if tab.get g=0 then
    match minimum (s.donors.bins.get g) with
    | none => ⟨tab,none,0⟩
    | some v => ⟨NativeDonorBank.set tab g (price s g),some ⟨g,.install (shape.entry v)⟩,price s g⟩
  else ⟨tab,none,0⟩

private theorem debt_set (tab : Vector Nat m) (g : Site m) (v : Nat) :
    debt (NativeDonorBank.set tab g v) + tab.get g = debt tab + v := by
  let F (i : Site m) := (NativeDonorBank.set tab g v).get i
  let G (i : Site m) := tab.get i
  have same : ∑ i ∈ Finset.univ.erase g, F i=∑ i ∈ Finset.univ.erase g, G i :=
    Finset.sum_congr rfl (fun i found => by simp [F,G,NativeDonorBank.read_set,(Finset.mem_erase.mp found).1])
  have middle : F g=v := by simp [F,NativeDonorBank.read_set]
  have a := Finset.sum_erase_add (s:=Finset.univ) F (Finset.mem_univ g)
  have b := Finset.sum_erase_add (s:=Finset.univ) G (Finset.mem_univ g)
  change (∑ i, F i) + G g = (∑ i, G i)+v
  omega

theorem first_paid (s : World n m ℝ) (good : Good s) (tab : Vector Nat m) (old : Backed s tab)
    (g : Site m) (shape : Shape) :
    let out := first s tab g shape
    Backed s out.flags ∧ debt out.flags = debt tab + out.charge ∧
      (out.action.isSome=true → out.charge=price s g) := by
  by_cases fresh : tab.get g=0
  · cases row : minimum (s.donors.bins.get g) with
    | none => simp [first,fresh,row,old]
    | some v =>
      simp only [first,fresh,row,↓reduceIte,Option.isSome_some,true_implies]
      refine ⟨?_,by simpa [fresh] using debt_set tab g (price s g),trivial⟩
      intro j hit
      rw [NativeDonorBank.read_set] at hit ⊢
      by_cases same : j=g
      · subst j; exact ⟨minimum_live good g row,by simp⟩
      · simpa [same] using old j (by simpa [same] using hit)
  · simp [first,fresh,old]

/-- The counter is settled by a positive physical batch. A zero-result visit
leaves its outstanding installation and its minimum witness intact. -/
def settle (tab : Vector Nat m) (i : Site m) (released : List (Site n)) : Vector Nat m :=
  if released.isEmpty then tab else NativeDonorBank.set tab i 0

theorem settle_paid (s : World n m ℝ) (tab : Vector Nat m) (old : Backed s tab) (req : Request n m ℝ) :
    let b := NativeDonorBank.batch s.donors s.counts req
    debt tab ≤ debt (settle tab req.slot b.result.released) + b.restore := by
  let b := NativeDonorBank.batch s.donors s.counts req
  by_cases no : b.result.released.isEmpty=true
  · simp [settle,NativeDonorCharges.Batch.restore,no,b] at *
  · have capacity : tab.get req.slot≤price s req.slot :=
      (Nat.eq_zero_or_pos (tab.get req.slot)).elim (fun eq => by simp [eq]) (fun h => (old _ h).2)
    have change_ := debt_set tab req.slot 0
    change debt tab≤debt (settle tab req.slot b.result.released)+b.restore
    rw [settle,ite_eq_right no,NativeDonorCharges.Batch.restore,ite_eq_right no]
    change debt tab≤debt (NativeDonorBank.set tab req.slot 0)+price s req.slot
    omega

def follow (s : World n m ℝ) (tab : Vector Nat m) : Event n m ℝ → Vector Nat m
  | .enter .. => tab
  | .occurrence i z closed stream region ready =>
    let req := NativeBodyDonors.request i z closed stream region ready
    settle tab i (NativeDonorBank.batch s.donors s.counts req).result.released

private theorem pushed (a : Array Nat) (v i : Nat) (inside : i<a.size) :
    NativeOwnerCounts.lookup (a.push v) i=NativeOwnerCounts.lookup a i := by
  simp [NativeOwnerCounts.lookup,Array.getElem?_push,inside.ne]

/-- A nonempty bin cannot switch its parent before a positive transfer clears
the claim. Appending a new owner population leaves every prior slot intact. -/
theorem follow_backed (s : World n m ℝ) (good : Good s) (tab : Vector Nat m) (old : Backed s tab)
    (event : Event n m ℝ) : Backed (NativeBodyDonors.step s event).world (follow s tab event) := by
  cases event with
  | enter i x v =>
    intro j due
    change 0<tab.get j at due
    obtain ⟨active,cap⟩ := old j due
    by_cases allowed : NativeDonorBank.allowed s.donors s.routes i x=true
    · have limits := allowed
      simp [NativeDonorBank.allowed] at limits
      by_cases same : j=i
      · subst j
        have parent := limits.2.resolve_left (Nat.ne_of_gt active)
        simp [NativeBodyDonors.step,NativeDonorBank.attach,allowed,NativeDonorBank.read_set,price,←parent] at cap ⊢
        exact cap
      · simpa [follow,NativeBodyDonors.step,NativeDonorBank.attach,allowed,NativeDonorBank.read_set,price,same] using
          And.intro active cap
    · simpa [follow,price,NativeBodyDonors.step,NativeDonorBank.attach,allowed] using And.intro active cap
  | occurrence i z closed stream region ready =>
    let req := NativeBodyDonors.request i z closed stream region ready
    let b := NativeDonorBank.batch s.donors s.counts req
    let h := b.issue s.counts.size
    let bin := s.donors.bins.get i
    let updated : Bin n ℝ := ⟨b.result.final.donor,b.result.final.marks,bin.count-b.result.released.length,bin.parent⟩
    intro j due
    change 0<(settle tab i b.result.released).get j at due
    change 0<((NativeDonorBank.set s.donors.bins i updated).get j).count ∧
      (settle tab i b.result.released).get j ≤ (NativeOwnerCounts.lookup (NativeOwnerCounts.advance s.counts s.routes h)
        ((NativeDonorBank.set s.donors.bins i updated).get j).parent).log2+1
    by_cases same : j=i
    · subst j
      by_cases empty : b.result.released.isEmpty=true
      · have clear : b.result.released=[] := List.isEmpty_iff.mp empty
        have owing : 0<tab.get i := by simpa [settle,empty] using due
        obtain ⟨active,cap⟩ := old i owing
        have historic := parent_before good i active
        simpa [NativeDonorBank.read_set,updated,bin,clear,settle,NativeOwnerCounts.advance,pushed _ _ _ historic,price]
          using And.intro active cap
      · simp [settle,empty,NativeDonorBank.read_set] at due
    · have owed : (settle tab i b.result.released).get j=tab.get j := by
        by_cases empty : b.result.released.isEmpty=true <;> simp [settle,empty,NativeDonorBank.read_set,same]
      rw [owed] at due ⊢
      obtain ⟨active,cap⟩ := old j due
      have historic := parent_before good j active
      simpa [NativeDonorBank.read_set,same,NativeOwnerCounts.advance,pushed _ _ _ historic,price] using
        And.intro active cap

inductive Stage (n m : Nat) where
  | warm (slot : Site m) (shape : Shape)
  | body (event : Event n m ℝ)

def commands (stages : List (Stage n m)) : List (Event n m ℝ) := stages.filterMap fun
  | .warm _ _ => none
  | .body event => some event

structure Log (m : Nat) where
  flags : Vector Nat m
  installations : List (Action m)
  cost : Nat

/-- Physical install commands are recorded only when the bin's cached minimum
exists. The supplied stages may be interleaved with any number of raw writes. -/
def run (s : World n m ℝ) (tab : Vector Nat m) : List (Stage n m) → Log m
  | [] => ⟨tab,[],0⟩
  | .warm i shape :: rest =>
    let issue := first s tab i shape
    let later := run s issue.flags rest
    ⟨later.flags,issue.action.toList ++ later.installations,issue.charge+later.cost⟩
  | .body e::rest => run (NativeBodyDonors.step s e).world (follow s tab e) rest

theorem run_paid (s : World n m ℝ) (good : Good s) (tab : Vector Nat m) (old : Backed s tab)
    (stages : List (Stage n m)) :
    let fees := run s tab stages
    let physical := NativeBodyDonors.run s (commands stages)
    Backed physical.world fees.flags ∧ fees.cost+debt tab ≤ physical.restore+debt fees.flags := by
  induction stages generalizing s tab with
  | nil => exact ⟨old,by simp [run,commands,NativeBodyDonors.run]⟩
  | cons stage tail ih =>
    cases stage with
    | warm g shape =>
      obtain ⟨sound,credit,_⟩ := first_paid s good tab old g shape
      obtain ⟨final,cost⟩ := ih s good _ sound
      refine ⟨final,?_⟩
      change (first s tab g shape).charge + (run s (first s tab g shape).flags tail).cost+debt tab ≤
        (NativeBodyDonors.run s (commands tail)).restore+debt (run s (first s tab g shape).flags tail).flags
      omega
    | body e =>
      let now := NativeBodyDonors.step s e
      let after := follow s tab e
      obtain ⟨final,cost⟩ := ih now.world (NativeBodyDonors.step_checked s good e).valid after (follow_backed s good tab old e)
      have covered : debt tab≤debt after+now.restore := by
        cases e with
        | enter => simp [now,after,follow,NativeBodyDonors.step]
        | occurrence i z closed stream region ready =>
          exact settle_paid s tab old (NativeBodyDonors.request i z closed stream region ready)
      refine ⟨final,?_⟩
      change (run now.world after tail).cost+debt tab ≤
        now.restore+(NativeBodyDonors.run now.world (commands tail)).restore+debt (run now.world after tail).flags
      omega

/-- Initial warm installations are paid by positive donor transfers and at most
one outstanding handle per original body ticket. -/
theorem body {g : MarkTree.Tree ℝ} (idx : NativeCutPatches.Index g) (address : Site n → MarkTree.Site g)
    (lo : Nat) (stages : List (Stage n m)) :
    let s := NativeBodyDonors.initial idx address lo m ℝ
    let fees := run s (Vector.replicate m 0) stages
    let out := NativeBodyDonors.run s (commands stages)
    fees.cost ≤ out.restore+n*(n.log2+1) := by
  let s := NativeBodyDonors.initial idx address lo m ℝ
  have initial := NativeBodyDonors.initial_good (m:=m) (W:=ℝ) idx address lo
  let tab := Vector.replicate m 0
  have backed : Backed s tab := by simp [Backed,tab,Vector.get]
  obtain ⟨closed,paid⟩ := run_paid s initial tab backed stages
  have endGood := (NativeBodyDonors.run_checked s initial (commands stages)).valid
  have pending := outstanding endGood _ closed
  exact (Nat.le_add_right _ _).trans (paid.trans (Nat.add_le_add_left pending _))

end UndirectedSSSP.NativeWarmInstall
