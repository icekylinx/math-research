import TransferAccounting
import TruncatedPrim
import FailureDensity
import PostorderMarks
import SSSP.GroupingCosts
import Mathlib.Tactic.Ring

/-! Batched transfer accounting for the ownership trees in §9. An expansion
records the two original handle batches of every child occurrence. The bounds
are derived from heap degrees, disjoint child populations, and light widths. -/

namespace UndirectedSSSP.GlobalCost

open TransferAccounting
open Finset

variable {V : Type*} [DecidableEq V]

/-- The distinct tickets installed in an owner occurrence and its static width. -/
structure Cohort (V : Type*) where
  tickets : Finset V
  width : Nat

def Cohort.credit (group : Cohort V) : Nat :=
  3 * group.tickets.card.log2 + 19 * group.width.log2

def Cohort.potential (group : Cohort V) : Nat :=
  group.tickets.card * group.credit

/-- The two batches of original handles and the narrow static child they
install. Each heap is counted at the time of its own batch. -/
structure Transfer (parent : Cohort V) where
  child : Cohort V
  first : Finset V
  cleanup : Finset V
  disjoint : Disjoint first cleanup
  enters : first ∪ cleanup = child.tickets
  subset : child.tickets ⊆ parent.tickets
  firstReady : Finset V
  cleanupReady : Finset V
  readyDisjoint : Disjoint firstReady cleanupReady
  readyLeaves : Disjoint child.tickets (firstReady ∪ cleanupReady)
  readySubset : firstReady ∪ cleanupReady ⊆ parent.tickets
  firstHeap : HeapTail.Heap V
  cleanupHeap : HeapTail.Heap V
  firstLive : first ⊆ firstHeap.live
  cleanupLive : cleanup ⊆ cleanupHeap.live
  firstReadyLive : firstReady ⊆ firstHeap.live
  cleanupReadyLive : cleanupReady ⊆ cleanupHeap.live
  firstCapacity : firstHeap.live.card ≤ parent.tickets.card
  cleanupCapacity : cleanupHeap.live.card ≤ parent.tickets.card
  positive : 0 < child.width
  light : 2 * child.width ≤ parent.width

private def Transfer.moveWork {parent : Cohort V} (t : Transfer parent) : Nat :=
  t.first.sum (HeapTail.degree t.firstHeap) +
    t.cleanup.sum (HeapTail.degree t.cleanupHeap) + t.child.tickets.card

private def Transfer.readyWork {parent : Cohort V} (t : Transfer parent) : Nat :=
  t.firstReady.sum (HeapTail.degree t.firstHeap) +
    t.cleanupReady.sum (HeapTail.degree t.cleanupHeap) + (t.firstReady ∪ t.cleanupReady).card

def Transfer.charged {parent : Cohort V} (t : Transfer parent) : Finset V :=
  t.child.tickets ∪ (t.firstReady ∪ t.cleanupReady)

/-- Degree inspections from both physical batches and one administration unit
per transferred or immediately ready ticket. -/
def Transfer.work {parent : Cohort V} (t : Transfer parent) : Nat :=
  t.moveWork + t.readyWork

theorem Transfer.physical_batches {parent : Cohort V} (t : Transfer parent) :
    t.work = (t.first ∪ t.firstReady).sum (HeapTail.degree t.firstHeap) +
      (t.cleanup ∪ t.cleanupReady).sum (HeapTail.degree t.cleanupHeap) + t.charged.card := by
  have notInChild {v : V} (mem : v ∈ t.child.tickets) (ready : v ∈ t.firstReady ∪ t.cleanupReady) : False :=
    Finset.disjoint_left.mp t.readyLeaves mem ready
  have firstApart : Disjoint t.first t.firstReady := by
    apply Finset.disjoint_left.mpr
    intro v a b
    apply notInChild (v := v) (t.enters ▸ Finset.mem_union_left _ a) (Finset.mem_union_left _ b)
  have cleanupApart : Disjoint t.cleanup t.cleanupReady := by
    apply Finset.disjoint_left.mpr
    intro v a b
    apply notInChild (v := v) (t.enters ▸ Finset.mem_union_right _ a) (Finset.mem_union_right _ b)
  simp only [Transfer.work, Transfer.moveWork, Transfer.readyWork, Transfer.charged,
    Finset.sum_union firstApart, Finset.sum_union cleanupApart, Finset.card_union_of_disjoint t.readyLeaves]
  ac_rfl

private theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  exact Nat.succ_le_succ_iff.mp (LocalCosts.bits_mono h)

private theorem one_batch (heap : HeapTail.Heap V) (members : Finset V)
    (live : members ⊆ heap.live) {p : Nat} (fits : heap.live.card ≤ p) :
    members.sum (HeapTail.degree heap) ≤
      3 * (members.card * (p / members.card).log2) + 9 * members.card := by
  by_cases h : members.card = 0
  · simp [Finset.card_eq_zero.mp h]
  · have ratio := log_mono (Nat.div_le_div_right (c := members.card) fits)
    calc
      _ ≤ (3 * ((heap.live.card / members.card).log2 + 1) + 6) * members.card :=
        HeapTail.degree_sum heap members live (Nat.pos_of_ne_zero h)
      _ ≤ (3 * ((p / members.card).log2 + 1) + 6) * members.card :=
        Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

private theorem Transfer.move_fee {parent : Cohort V} (t : Transfer parent) :
    t.moveWork + t.child.potential ≤ t.child.tickets.card * parent.credit := by
  let p := parent.tickets.card
  let k := t.child.tickets.card
  let a := t.first.card
  let b := t.cleanup.card
  have count : a + b = k := by
    change t.first.card + t.cleanup.card = t.child.tickets.card
    rw [← Finset.card_union_of_disjoint t.disjoint, t.enters]
  have fits : k ≤ p := Finset.card_le_card t.subset
  have split := two_batches p a b (count.symm ▸ fits)
  rw [count] at split
  have h₁ := one_batch t.firstHeap t.first t.firstLive t.firstCapacity
  have h₂ := one_batch t.cleanupHeap t.cleanup t.cleanupLive t.cleanupCapacity
  change t.first.sum (HeapTail.degree t.firstHeap) ≤ 3 * (a * (p/a).log2) + 9*a at h₁
  change t.cleanup.sum (HeapTail.degree t.cleanupHeap) ≤ 3 * (b * (p/b).log2) + 9*b at h₂
  have fee : t.moveWork ≤ 3 * (k * (p.log2-k.log2)) + 19*k := by
    change t.first.sum (HeapTail.degree t.firstHeap) +
      t.cleanup.sum (HeapTail.degree t.cleanupHeap) + k ≤ _
    omega
  have logK := log_mono fits
  have light := halve t.positive t.light
  have credit : 3 * (p.log2-k.log2) + 19 + t.child.credit ≤ parent.credit := by
    change 3 * (p.log2-k.log2) + 19 + (3*k.log2+19*t.child.width.log2) ≤
      3*p.log2+19*parent.width.log2
    omega
  calc
    _ ≤ (3 * (k * (p.log2-k.log2)) + 19*k) + t.child.potential :=
      Nat.add_le_add_right fee _
    _ = k * (3 * (p.log2-k.log2) + 19 + t.child.credit) := by
      change _ + k * t.child.credit = _
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ credit

private theorem Transfer.ready_fee {parent : Cohort V} (t : Transfer parent) :
    t.readyWork ≤ (t.firstReady ∪ t.cleanupReady).card * parent.credit := by
  let p := parent.tickets.card
  have one (heap : HeapTail.Heap V) (members : Finset V) (live : members ⊆ heap.live)
      (fits : heap.live.card ≤ p) : members.sum (HeapTail.degree heap) ≤ members.card*(3*p.log2+9) := by
    have count := one_batch heap members live fits
    have logBound := log_mono (Nat.div_le_self p members.card)
    calc
      _ ≤ 3 * (members.card * (p / members.card).log2) + 9 * members.card := count
      _ = members.card * (3*(p/members.card).log2+9) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have initial := one t.firstHeap t.firstReady t.firstReadyLive t.firstCapacity
  have final := one t.cleanupHeap t.cleanupReady t.cleanupReadyLive t.cleanupCapacity
  have width := halve t.positive t.light
  have credit : 3*p.log2+10 ≤ parent.credit := by
    unfold Cohort.credit
    change 3*p.log2+10 ≤ 3*p.log2+19*parent.width.log2
    omega
  have count := Finset.card_union_of_disjoint t.readyDisjoint
  calc
    _ ≤ t.firstReady.card*(3*p.log2+9) + t.cleanupReady.card*(3*p.log2+9) +
          (t.firstReady ∪ t.cleanupReady).card := by
        unfold Transfer.readyWork
        omega
    _ = (t.firstReady ∪ t.cleanupReady).card*(3*p.log2+10) := by rw [count]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ credit

/-- A transfer and its final releases spend only credit from tickets that
leave the parent. Each child retains the remaining credit for its own tickets. -/
theorem Transfer.fee_le {parent : Cohort V} (t : Transfer parent) :
    t.work + t.child.potential ≤ t.charged.card * parent.credit := by
  have moved := t.move_fee
  have ready := t.ready_fee
  unfold Transfer.work Transfer.charged
  rw [Finset.card_union_of_disjoint t.readyLeaves, Nat.add_mul]
  omega

private def installed {p : Cohort V} : List (Transfer p) → Finset V
  | [] => ∅
  | h::t => h.charged ∪ installed t

private theorem installed_iff {p : Cohort V} (xs : List (Transfer p)) (v : V) :
    v ∈ installed xs ↔ ∃ t ∈ xs, v ∈ t.charged := by
  induction xs with
  | nil => simp [installed]
  | cons t xs ih =>
    rw [installed, Finset.mem_union, ih]
    constructor
    · rintro (head | ⟨u, hu, huv⟩)
      · exact ⟨t, List.mem_cons_self, head⟩
      · exact ⟨u, List.mem_cons_of_mem _ hu, huv⟩
    · rintro ⟨u, hu, huv⟩
      rcases List.mem_cons.mp hu with eq | tail
      · exact .inl (eq ▸ huv)
      · exact .inr ⟨u, tail, huv⟩

private theorem installed_count {p : Cohort V} (xs : List (Transfer p))
    (apart : xs.Pairwise (fun x y => Disjoint x.charged y.charged)) :
    (installed xs).card = (xs.map (fun x => x.charged.card)).sum := by
  induction xs with
  | nil => simp [installed]
  | cons t xs ih =>
    have h : Disjoint t.charged (installed xs) := by
      apply Finset.disjoint_left.mpr
      intro v ht hrest
      obtain ⟨u, hu, hv⟩ := (installed_iff xs v).mp hrest
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp apart).1 u hu) ht hv
    simp only [installed, List.map_cons, List.sum_cons, Finset.card_union_of_disjoint h]
    rw [ih apart.tail]

private theorem weighted_sum_le {α : Type*} {xs : List α} {f g h : α → Nat} {price : Nat}
    (each : ∀x∈xs, f x + g x ≤ h x * price) :
    (xs.map f).sum + (xs.map g).sum ≤ (xs.map h).sum * price := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := each x List.mem_cons_self
    have rest := ih (fun y hy => each y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    omega

/-- The combined charge and remaining credit of the child occurrences are
paid by the parent. Siblings may leave some tickets in the ready heap. -/
theorem split_work {p : Cohort V} (children : List (Transfer p))
    (apart : children.Pairwise (fun x y => Disjoint x.charged y.charged)) :
    (children.map Transfer.work).sum + (children.map (fun x => x.child.potential)).sum ≤ p.potential := by
  have inc : installed children ⊆ p.tickets := by
    intro v hm
    obtain ⟨t, _, hv⟩ := (installed_iff children v).mp hm
    rcases Finset.mem_union.mp hv with moved | ready
    · exact t.subset moved
    · exact t.readySubset ready
  have count := Finset.card_le_card inc
  rw [installed_count children apart] at count
  have fee := weighted_sum_le (xs := children) (h := fun x => x.charged.card)
    (fun x _ => x.fee_le)
  exact fee.trans (Nat.mul_le_mul_right p.credit count)

private def livePotential (groups : List (Cohort V)) : Nat := (groups.map Cohort.potential).sum

/-- A sequential transfer ledger. An occurrence may release all its tickets,
or install one disjoint family of children. Reordering handles the choice of
the next live occurrence in the chronological executor. -/
inductive Ledger : List (Cohort V) → Nat → List (Cohort V) → Prop
  | idle (groups) : Ledger groups 0 groups
  | reorder {a b done work} : a.Perm b → Ledger b work done → Ledger a work done
  | release {p rest done work} : Ledger rest work done → Ledger (p::rest) work done
  | split {p rest done work} (children : List (Transfer p))
      (apart : children.Pairwise (fun x y => Disjoint x.charged y.charged)) :
      Ledger (children.map Transfer.child ++ rest) work done →
      Ledger (p::rest) ((children.map Transfer.work).sum+work) done

theorem Ledger.budget {start done : List (Cohort V)} {work : Nat} (trace : Ledger start work done) :
    work + livePotential done ≤ livePotential start := by
  induction trace with
  | idle => simp
  | reorder perm _ ih =>
    simpa only [livePotential, (perm.map Cohort.potential).sum_eq] using ih
  | release _ ih =>
    simp only [livePotential, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | split children apart _ ih =>
    have fee := split_work children apart
    simp only [livePotential, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Entire owner-root count with no charge multiplied by the number of raw
offers. The bound follows from the two root dimensions alone. -/
theorem Ledger.root_bound {root : Cohort V} {work size : Nat} {done : List (Cohort V)}
    (trace : Ledger [root] work done) (population : root.tickets.card ≤ size)
    (width : root.width ≤ size) :
    work ≤ 22 * root.tickets.card * Accounting.bits (2+size) := by
  have fee : work ≤ root.potential := by
    have paid := trace.budget
    simp only [livePotential, List.map_singleton, List.sum_singleton] at paid
    omega
  have popLog := log_mono (population.trans (show size ≤ 2+size by omega))
  have widthLog := log_mono (width.trans (show size ≤ 2+size by omega))
  have credit : root.credit ≤ 22 * Accounting.bits (2+size) := by
    unfold Cohort.credit Accounting.bits
    omega
  exact fee.trans ((Nat.mul_le_mul_left _ credit).trans_eq (by ring))

/-- A body's ordinary event counts together with its chronological sequence of
ownership transfers. Static width and root population are paid by the body's
records. -/
structure Body (V : Type*) [DecidableEq V] where
  root : Cohort V
  counts : LocalCosts.Work
  inspections : Nat
  history : Ledger [root] inspections []
  population : root.tickets.card ≤ counts.tickets
  width : root.width ≤ LocalCosts.size counts

/-- The actual transfer count and one bit-length allowance per ordinary record.
An incoming offer is charged once, independently of the size of its body. -/
def Body.work (b : Body V) : Nat := LocalCosts.charge b.counts + b.inspections

def Body.offers (b : Body V) : Nat := b.counts.offers

def Body.size (b : Body V) : Nat := LocalCosts.size b.counts

theorem Body.work_le (b : Body V) :
    b.work ≤ b.offers + 23 * (b.size * Accounting.bits (2+b.size)) := by
  have fits : b.root.tickets.card ≤ b.size := by
    have h := b.population
    unfold Body.size LocalCosts.size
    omega
  have heap := b.history.root_bound fits b.width
  have paid := Nat.mul_le_mul_right (Accounting.bits (2+b.size)) (Nat.mul_le_mul_left 22 fits)
  simp only [Nat.mul_assoc] at heap paid
  unfold Body.work Body.offers LocalCosts.charge
  change _ + b.size * Accounting.bits (2+b.size) + b.inspections ≤ _
  omega

theorem Body.sum_work_le (bodies : List (Body V)) :
    (bodies.map Body.work).sum ≤ (bodies.map Body.offers).sum +
      23 * (bodies.map (fun b => b.size * Accounting.bits (2+b.size))).sum := by
  induction bodies with
  | nil => simp
  | cons b bodies ih =>
    have fee := b.work_le
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

open Accounting
open SSSP.OrderedGrouping in
/-- The four actual minimum-spanning passes, indexed grouping, and body
transfers have a common budget. The three multiplicities are counts for the
ordinary records, raw offers, and the largest body, respectively. -/
theorem forest_grouping_and_body_work {W : Type*} [LinearOrder W] {n d m : Nat}
    (g : TruncatedPrim.Graph n m W) (conn : TruncatedPrim.Connected g)
    (hn : 0<n) (hd : 0<d) (width : 2*d=blockSize n)
    (es : List Incidence) (vs : List Nat) (nd : vs.Nodup)
    (ub : ∀x∈vs,x<n) (ends : ∀e∈es,e.1∈vs ∧ e.2∈vs) (subedges : es.length≤m)
    (large q : Nat) (space : vs.length+large*(2*d)≤n)
    (starts : q≤1+large+(terminalCover hd (adjacency es) (adjacency_symm es) vs nd ub).pivots.length)
    (bodies : List (Body V)) (edgeFactor recordFactor localFactor : Nat)
    (offers : (bodies.map Body.offers).sum≤edgeFactor*(m+n))
    (records : (bodies.map Body.size).sum≤recordFactor*n)
    (bounded : ∀b∈bodies,b.size≤localFactor*blockSize n) :
    (TruncatedPrim.four g conn).work +
        Costs.indexedKeyWork Refinement.natLT (adjacency es) d vs +
        (bodies.map Body.work).sum + q*(T n+blockSize n+(2+blockSize n).log2) ≤
      (87+edgeFactor+23*recordFactor*(1+bits (localFactor+2)))*(m+n*L n) := by
  have grouped := Costs.preprocessing_and_body_roots hn hd width es vs nd ub ends
    subedges large q space starts [] 0 0 localFactor (by simp) (by simp) (by simp)
  simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.zero_mul] at grouped
  have forest := (TruncatedPrim.four_passes g conn hn).2.2
  let extra := bits (localFactor+2)
  have positive : 1 ≤ L n := iter_pos 4 n
  have localBits : bits (2+localFactor*blockSize n) ≤ (1+extra)*L n := by
    have multiplicity := Costs.multiplicity_bits n localFactor
    have enough : extra ≤ extra*L n := by simpa using Nat.mul_le_mul_left extra positive
    change bits (2+localFactor*blockSize n) ≤ L n+extra at multiplicity
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have fees := weighted_sum_le (xs := bodies) (h := Body.size) (g := fun _ => 0)
    (fun b hb => show b.size * bits (2+b.size) + 0 ≤ b.size * ((1+extra)*L n) from by
      rw [Nat.add_zero]
      exact Nat.mul_le_mul_left _ ((LocalCosts.bits_mono (Nat.add_le_add_left (bounded b hb) 2)).trans localBits))
  have recordsPaid : (bodies.map (fun b => b.size * bits (2+b.size))).sum ≤
      (recordFactor*(1+extra))*(n*L n) := by
    have paid := Nat.mul_le_mul_right ((1+extra)*L n) records
    have sum := (Nat.le_add_right _ _).trans (fees.trans paid)
    rwa [show (recordFactor*n)*((1+extra)*L n) = (recordFactor*(1+extra))*(n*L n) by ring] at sum
  let total := m+n*L n
  have enough : n ≤ n*L n := by simpa using Nat.mul_le_mul_left n positive
  have offersPaid := offers.trans (Nat.mul_le_mul_left edgeFactor (show m+n≤total by dsimp [total]; omega))
  have recordsTotal := recordsPaid.trans (Nat.mul_le_mul_left (recordFactor*(1+extra))
    (show n*L n≤total by dsimp [total]; omega))
  have body := (Body.sum_work_le bodies).trans (Nat.add_le_add offersPaid (Nat.mul_le_mul_left 23 recordsTotal))
  have combined := Nat.add_le_add (Nat.add_le_add forest grouped) body
  calc
    _ ≤ 40*total + 47*total + (edgeFactor*total + 23*((recordFactor*(1+extra))*total)) := by
      change _ ≤ _ at combined
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using combined
    _ = _ := by change _ = (87+edgeFactor+23*recordFactor*(1+extra))*total; ring

/-- A coarse table's polynomial bit-length cost can still be absorbed if the
original input has more than quadratically many parallel edges. The two terms
of the coefficient cover the small- and large-edge regimes respectively. -/
theorem coarse_power_work (n m p multiplicity power : Nat) (population : p≤n)
    (positive : 0<power) (scale : power≤64)
    (small : p≤multiplicity*(1+n/(bits (n+2))^64)) :
    (p+1)*CoarseDictionary.width p m^power ≤
      (3^power*((multiplicity+1)*(2*power^power)+multiplicity) +
        (1+4*(power*2)^(power*2)))*(m+n+2) := by
  let u := n+2
  let ell := bits u
  let low := 3^power*((multiplicity+1)*(2*power^power)+multiplicity)
  let high := 1+4*(power*2)^(power*2)
  have uPositive : 0<u := by dsimp [u]; omega
  have square : u≤u^2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left u uPositive
  have envelopeLow : low*u≤(low+high)*(m+n+2) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (by dsimp [u]; omega)
  have envelopeHigh : high*m≤(low+high)*(m+n+2) :=
    Nat.mul_le_mul (Nat.le_add_left _ _) (by omega)
  change _ ≤ (low+high)*(m+n+2)
  by_cases few : m≤u^2
  · have raw : p+m+2≤2*u^2 := by dsimp [u] at *; omega
    have powLt : u<2^ell := Nat.lt_log2_self
    have strictSquare : u^2<(2^ell)^2 := by
      rw [pow_two, pow_two]
      exact Nat.mul_lt_mul_of_pos_left powLt uPositive |>.trans_le (Nat.mul_le_mul_right _ powLt.le)
    have powBound : p+m+2<2^(2*ell+1) := by
      calc
        _ ≤ 2*u^2 := raw
        _ < 2*(2^ell)^2 := Nat.mul_lt_mul_of_pos_left strictSquare (by decide)
        _ = _ := by rw [←Nat.pow_mul, Nat.mul_comm ell, pow_succ, Nat.mul_comm 2]
    have width : CoarseDictionary.width p m≤3*ell := by
      have logarithm := (Nat.log2_lt (by omega : p+m+2≠0)).mpr powBound
      have positiveEll := bits_pos u
      unfold CoarseDictionary.width
      omega
    have charge := ScaleAccounting.coarse_preprocessing n ell p 64 power multiplicity
      (bits_pos _) small scale
    have powers := ScaleAccounting.power_bits u power positive uPositive
    have additive := Nat.add_le_add (Nat.mul_le_mul_left (multiplicity+1) powers)
      (Nat.mul_le_mul_left multiplicity (show n≤u by dsimp [u]; omega))
    calc
      _ ≤ (p+1)*(3*ell)^power := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width _)
      _ = 3^power*((p+1)*ell^power) := by rw [Nat.mul_pow]; ring
      _ ≤ 3^power*((multiplicity+1)*ell^power+multiplicity*n) := Nat.mul_le_mul_left _ charge
      _ ≤ low*u := by
        refine (Nat.mul_le_mul_left _ additive).trans_eq ?_
        change _ = 3^power*((multiplicity+1)*(2*power^power)+multiplicity)*u
        ring
      _ ≤ _ := envelopeLow
  · have enough : u^2≤m := by omega
    have raw : p+m+2≤2*m := by
      have notTooBig := square.trans enough
      dsimp [u] at notTooBig
      omega
    have width : CoarseDictionary.width p m≤bits (2*m) := LocalCosts.bits_mono raw
    let w := (bits (2*m))^power
    have squarePower : w^2≤(4*(power*2)^(power*2))*m := by
      have mp : 0<2*m := by omega
      have h := ScaleAccounting.power_bits (2*m) (power*2) (by omega) mp
      rw [Nat.pow_mul] at h
      change _ ≤ _ at h
      exact h.trans_eq (by ring)
    have cross : u*w≤u^2+w^2 := by
      rcases Nat.le_total u w with h | h
      · simpa only [pow_two] using (Nat.mul_le_mul_right w h).trans (Nat.le_add_left (w*w) (u*u))
      · simpa only [pow_two] using (Nat.mul_le_mul_left u h).trans (Nat.le_add_right (u*u) (w*w))
    calc
      _ ≤ u*w := Nat.mul_le_mul (by dsimp [u]; omega) (Nat.pow_le_pow_left width _)
      _ ≤ _ := cross
      _ ≤ m+(4*(power*2)^(power*2))*m := Nat.add_le_add enough squarePower
      _ = high*m := by rw [show high = 1+4*(power*2)^(power*2) by rfl, Nat.add_mul, Nat.one_mul]
      _ ≤ _ := envelopeHigh

/-- Measured descending scans over the actual failed dictionary requests.
Only the number of coarse vertices is needed to absorb their cost. -/
theorem coarse_localization {n m p multiplicity : Nat} (G : DictionaryRun.Input p m)
    (population : p≤n) (small : p≤multiplicity*(1+n/(bits (n+2))^64)) :
    (∑ e : Fin m, FailureDensity.scanFee G e) ≤
      (7840*(3^3*((multiplicity+1)*(2*3^3)+multiplicity)+(1+4*6^6)+1))*(m+n+2) := by
  have count := FailureDensity.measured_localization G
  have bounds := coarse_power_work n m p multiplicity 3 population (by decide) (by decide) small
  have cross := Nat.mul_le_mul_right (CoarseDictionary.width p m^3) (Nat.le_succ p)
  have charge := Nat.add_le_add (cross.trans bounds) (show m≤m+n+2 by omega)
  exact count.trans ((Nat.mul_le_mul_left 7840 charge).trans_eq (by ring))

section PivotMass
open TreeMarks (Forest countMarks)
variable {A : Type*}

/-- Every host contributes its registered roles and the stems it owns. -/
def totalMass (weight : A → Nat) : Forest A → Nat
  | .nil => 0
  | .node a c s => weight a + totalMass weight c + totalMass weight s

/-- The residual mass is returned with the forest. A marked host pays for its
seal from the mass at the host and the exposed mass of its own children. -/
def sealHosts (weight : A → Nat) (cap : Nat) : Forest A → Forest (A × Bool) × Nat
  | .nil => (.nil,0)
  | .node a c s =>
    let (cs, incoming) := sealHosts weight cap c
    let (ss, adjoining) := sealHosts weight cap s
    let amount := weight a + incoming
    if cap ≤ amount then (.node (a,true) cs ss, adjoining)
    else (.node (a,false) cs ss, amount+adjoining)

theorem seal_mass (weight : A → Nat) (cap : Nat) (f : Forest A) :
    cap * countMarks (sealHosts weight cap f).1 + (sealHosts weight cap f).2 ≤ totalMass weight f := by
  induction f with
  | nil => simp [sealHosts, countMarks, totalMass]
  | node a c s hc hs =>
    generalize ec : sealHosts weight cap c = pc at hc ⊢
    generalize es : sealHosts weight cap s = ps at hs ⊢
    rcases pc with ⟨cs, incoming⟩
    rcases ps with ⟨ss, adjoining⟩
    simp only [sealHosts, ec, es, totalMass]
    split <;> simp only [countMarks, ite_true, ite_false, Bool.false_eq_true,
      Nat.mul_add, Nat.mul_one, Nat.zero_add] at * <;> omega

/-- Add a vertex if its original node is marked or several child subtrees
have marks. The returned count is the number of marked subtrees at this
forest's roots, which can be read in constant time at its parent. -/
def branch : Forest (A × Bool) → Forest (A × Bool) × Nat
  | .nil => (.nil,0)
  | .node (a,marked) c s =>
    let (cs, active) := branch c
    let (ss, neighboring) := branch s
    if marked || decide (2≤active) then (.node (a,true) cs ss, 1+neighboring)
    else (.node (a,false) cs ss, active+neighboring)

/-- The attached branching hosts spend one unit from each of two distinct
active child subtrees. These child resources cannot be spent again. -/
theorem branch_mass (f : Forest (A × Bool)) :
    countMarks (branch f).1 + (branch f).2 ≤ 2 * countMarks f := by
  induction f with
  | nil => simp [branch, countMarks]
  | node a c s hc hs =>
    rcases a with ⟨site,marked⟩
    generalize ec : branch c = pc at hc ⊢
    generalize es : branch s = ps at hs ⊢
    rcases pc with ⟨cs, active⟩
    rcases ps with ⟨ss, neighboring⟩
    cases marked <;> simp only [branch, ec, es, Bool.false_or, Bool.true_or,
      decide_eq_true_eq, ite_true, countMarks, Bool.false_eq_true, ite_false,
      Nat.zero_add] at *
    · split <;> simp only [countMarks, ite_true, ite_false, Bool.false_eq_true, Nat.zero_add] <;> omega
    · omega

private def pivots {n : Nat} (cap : Nat) (weight : Fin n → Nat)
    (f : Forest (Fin n)) (source : Fin n) : Finset (Fin n) :=
  insert source (PostorderMarks.flags (branch (sealHosts weight cap f).1).1).toFinset

private theorem pivots_bound {n cap : Nat} (pos : 0<cap) (weight : Fin n → Nat) (f : Forest (Fin n)) (source : Fin n)
    (copies : Nat) (space : totalMass weight f≤copies*n) :
    (pivots cap weight f source).card≤(2*copies+1)*(1+n/cap) := by
  let marks := (sealHosts weight cap f).1
  let joined := branch marks
  have inserts : (pivots cap weight f source).card≤1+countMarks joined.1 := by
    have count := (Finset.card_insert_le source (PostorderMarks.flags joined.1).toFinset).trans
      (Nat.succ_le_succ (List.toFinset_card_le (PostorderMarks.flags joined.1)))
    rw [PostorderMarks.flag_count] at count
    exact count.trans_eq (by omega)
  have quotient : cap * countMarks marks ≤ copies*n := by
    have paid := seal_mass weight cap f
    change cap * countMarks marks + (sealHosts weight cap f).2 ≤ _ at paid
    omega
  have floor : n<cap*(1+n/cap) := by
    rw [Nat.mul_comm, Nat.add_comm 1]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have enough : cap * countMarks marks ≤ cap * (copies*(1+n/cap)) :=
    quotient.trans ((Nat.mul_le_mul_left copies floor.le).trans_eq (by ac_rfl))
  have size : countMarks marks ≤ copies*(1+n/cap) := Nat.le_of_mul_le_mul_left enough pos
  have total := branch_mass marks
  change countMarks joined.1 + joined.2 ≤ 2*countMarks marks at total
  have top : 1+2*(copies*(1+n/cap))≤(2*copies+1)*(1+n/cap) := by
    calc
      _ ≤ (1+n/cap)+2*(copies*(1+n/cap)) := Nat.add_le_add_right (Nat.le_add_right _ _) _
      _ = _ := by ring
  omega

/-- The numbered pivots are the sealed hosts, the branching hosts and the
source. This set can be reindexed as the coarse dictionary's vertex domain. -/
def coarsePivots {n : Nat} (weight : Fin n → Nat) (f : Forest (Fin n)) (source : Fin n) : Finset (Fin n) :=
  pivots ((bits (n+2))^64) weight f source

theorem coarse_pivots_bound {n : Nat} (weight : Fin n → Nat) (f : Forest (Fin n)) (source : Fin n)
    (copies : Nat) (space : totalMass weight f≤copies*n) :
    (coarsePivots weight f source).card≤(2*copies+1)*(1+n/(bits (n+2))^64) :=
  pivots_bound (Nat.pow_pos (bits_pos (n+2))) weight f source copies space

/-- The measured localization bound for the dictionary on the numbered
coarse pivots. The vertex-count premise is derived from the postorder run. -/
theorem pivot_localization {n m : Nat} (weight : Fin n → Nat) (f : Forest (Fin n)) (source : Fin n)
    (copies : Nat) (space : totalMass weight f≤copies*n)
    (G : DictionaryRun.Input (coarsePivots weight f source).card m) :
    (∑ e : Fin m, FailureDensity.scanFee G e) ≤
      (7840*(3^3*((2*copies+2)*(2*3^3)+(2*copies+1))+(1+4*6^6)+1))*(m+n+2) := by
  have vertices : (coarsePivots weight f source).card≤n := by
    simpa using Finset.card_le_univ (coarsePivots weight f source)
  exact coarse_localization G vertices (coarse_pivots_bound weight f source copies space)

end PivotMass

end UndirectedSSSP.GlobalCost
