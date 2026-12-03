import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dense ordered batches contain a short earlier route. Parallel edges keep
distinct identifiers throughout the combinatorial argument. -/
namespace UndirectedSSSP.MatchingBatches
variable {V : Type u} {E : Type v} [DecidableEq V] [DecidableEq E]

def inside (es : Finset E) (l r : E → V) (s : Finset V) : Finset E :=
  es.filter (fun e => l e ∈ s ∧ r e ∈ s)

def cross (es : Finset E) (l r : E → V) (s x : Finset V) : Finset E :=
  (inside es l r s).filter (fun e => ¬(l e ∈ x ↔ r e ∈ x))

theorem split_count (es : Finset E) (l r : E → V) {x s : Finset V} (hx : x ⊆ s) :
    (inside es l r s).card =
    (inside es l r x).card + (inside es l r (s\x)).card + (cross es l r s x).card := by
  have eq : inside es l r s = (inside es l r x ∪ inside es l r (s\x)) ∪ cross es l r s x := by
    ext e
    simp only [inside,cross,Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff]
    by_cases h : l e ∈ x <;> by_cases k : r e ∈ x <;> simp_all [hx]
    all_goals aesop
  have d1 : Disjoint (inside es l r x) (inside es l r (s\x)) := by
    apply Finset.disjoint_left.mpr
    intro e hin other
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp other).2.1).2
      (Finset.mem_filter.mp hin).2.1
  have d2 : Disjoint (inside es l r x ∪ inside es l r (s\x)) (cross es l r s x) := by
    apply Finset.disjoint_left.mpr
    intro e hin other
    have bad := (Finset.mem_filter.mp other).2
    apply bad
    rcases Finset.mem_union.mp hin with both | neither
    · obtain ⟨_,a,b⟩ := Finset.mem_filter.mp both
      exact ⟨fun _ => b,fun _ => a⟩
    · obtain ⟨_,a,b⟩ := Finset.mem_filter.mp neither
      simp [Finset.mem_sdiff.mp a,Finset.mem_sdiff.mp b]
  rw [eq,Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d1]

def charge (n : Nat) := 2 * n * n.log2

/-- A vertex on the smaller side pays at most once per binary level. -/
theorem split_charge {x y : Nat} (hx : 0 < x) (hs : x ≤ y) :
    charge x + charge y + 2*x ≤ charge (x+y) := by
  have main : 0 < x+y := by omega
  have hy : y ≠ 0 := by omega
  have first : x.log2+1 ≤ (x+y).log2 := (Nat.le_log2 main.ne').2 (by
    rw [Nat.pow_succ]
    have := Nat.log2_self_le hx.ne'
    omega)
  have second : y.log2 ≤ (x+y).log2 := (Nat.le_log2 main.ne').2
    (le_trans (Nat.log2_self_le hy) (by omega))
  have a := Nat.mul_le_mul_left (2*x) first
  have b := Nat.mul_le_mul_left (2*y) second
  unfold charge
  rw [Nat.mul_add] at a
  simp only [Nat.mul_one] at a
  rw [Nat.mul_add,Nat.add_mul]
  omega

def Expands (es : Finset E) (l r : E → V) (s : Finset V) : Prop :=
  ∀ x ⊆ s, 0 < x.card → 2*x.card ≤ s.card → 2*x.card < (cross es l r s x).card

/-- A dense multigraph has an induced block with a nonempty edge set
and with more than twice as many crossing edges as smaller-side vertices. -/
theorem expanding_block (es : Finset E) (l r : E → V) (s : Finset V)
    (dense : charge s.card < (inside es l r s).card) :
    ∃ t ⊆ s, (inside es l r t).Nonempty ∧ Expands es l r t := by
  classical
  suffices induct : ∀ n (s : Finset V), s.card = n →
      charge n < (inside es l r s).card →
      ∃ t ⊆ s, (inside es l r t).Nonempty ∧ Expands es l r t by
    exact induct _ s rfl dense
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s size density
    by_cases ok : Expands es l r s
    · exact ⟨s,Finset.Subset.rfl,Finset.card_pos.mp (by omega),ok⟩
    · simp only [Expands,not_forall] at ok
      obtain ⟨x,hx,hpos,hsmall,bad⟩ := ok
      have sub : x ⊆ s := hx
      let y := s\x
      have rem : y.card = s.card-x.card := Finset.card_sdiff_of_subset sub
      have xy : x.card+y.card=n := by omega
      have money := split_charge hpos (show x.card ≤ y.card by omega)
      have counts := split_count es l r sub
      change (inside es l r s).card = _+(inside es l r y).card+_ at counts
      rw [xy] at money
      have cases : charge x.card < (inside es l r x).card ∨
          charge y.card < (inside es l r y).card := by omega
      rcases cases with left | right
      · obtain ⟨t,ht,extra⟩ := ih x.card (by omega) x rfl left
        exact ⟨t,ht.trans sub,extra⟩
      · obtain ⟨t,ht,extra⟩ := ih y.card (by omega) y rfl right
        exact ⟨t,ht.trans Finset.sdiff_subset,extra⟩

def touches (l r : E → V) (e : E) (v : V) : Prop := l e = v ∨ r e = v

def incident (es : Finset E) (l r : E → V) (v : V) := es.filter (fun e => l e=v ∨ r e=v)

def degreeBound (es : Finset E) (l r : E → V) (d : Nat) : Prop :=
  ∀ v, (incident es l r v).card ≤ d

def inner (l r : E → V) (x : Finset V) (e : E) : V :=
  if l e ∈ x then l e else r e

def outer (l r : E → V) (x : Finset V) (e : E) : V :=
  if l e ∈ x then r e else l e

omit [DecidableEq E] in
theorem edge_sides {es : Finset E} {l r : E → V} {s x : Finset V} {e : E}
    (he : e ∈ cross es l r s x) :
    inner l r x e ∈ x ∧ outer l r x e ∈ s ∧ outer l r x e ∉ x ∧
    touches l r e (inner l r x e) ∧ touches l r e (outer l r x e) := by
  obtain ⟨hi,sep⟩ := Finset.mem_filter.mp he
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hi
  by_cases hl : l e ∈ x <;> by_cases hr : r e ∈ x <;>
    simp_all [inner,outer,touches]

omit [DecidableEq E] in
theorem map_bound {es f : Finset E} {l r : E → V} {t : Finset V} (choose : E → V)
    (hf : f ⊆ es) (target : ∀ e ∈ f, choose e ∈ t)
    (endpoint : ∀ e ∈ f, touches l r e (choose e)) {d : Nat} (hdeg : degreeBound es l r d) :
    f.card ≤ d*t.card := by
  apply Finset.card_le_mul_card_image_of_maps_to target d
  intro v hv
  apply le_trans (Finset.card_le_card ?_) (hdeg v)
  intro e he
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hf mem,eq ▸ endpoint e mem⟩

omit [DecidableEq E] in
theorem cross_subset {es : Finset E} {l r : E → V} {s x : Finset V} :
    cross es l r s x ⊆ es :=
  fun ⦃_⦄ he => (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1

omit [DecidableEq E] in
theorem matching_cut {last : Finset E} {l r : E → V} (m : degreeBound last l r 1)
    (s x : Finset V) : (cross last l r s x).card ≤ x.card := by
  simpa only [one_mul] using map_bound (inner l r x) (cross_subset (s := s) (x := x))
    (fun _ e => (edge_sides e).1) (fun _ e => (edge_sides e).2.2.2.1) m

theorem remaining_cut {es late : Finset E} {l r : E → V} {s x : Finset V}
    (sub : late ⊆ es) (mat : degreeBound late l r 1) (expand : Expands es l r s)
    (hx : x ⊆ s) (pos : 0 < x.card) (small : 2*x.card ≤ s.card) :
    x.card < (cross (es\late) l r s x).card := by
  have incl : cross late l r s x ⊆ cross es l r s x := by
    intro e h
    obtain ⟨h',sep⟩ := Finset.mem_filter.mp h
    obtain ⟨he,ends⟩ := Finset.mem_filter.mp h'
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub he,ends⟩,sep⟩
  have eq : cross (es\late) l r s x = cross es l r s x \ cross late l r s x := by
    ext e
    simp only [cross,inside,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [eq,Finset.card_sdiff_of_subset incl]
  have := matching_cut mat s x
  have := expand x hx pos small
  omega

def neighbors (es : Finset E) (l r : E → V) (s x : Finset V) : Finset V :=
  (cross es l r s x).image (outer l r x)

def grow (es : Finset E) (l r : E → V) (s x : Finset V) := x ∪ neighbors es l r s x

omit [DecidableEq E] in
theorem grow_inside {es : Finset E} {l r : E → V} {s x : Finset V} (hx : x ⊆ s) :
    grow es l r s x ⊆ s := by
  intro v hv
  rcases Finset.mem_union.mp hv with orig | next
  · exact hx orig
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp next
    exact (edge_sides he).2.1

omit [DecidableEq E] in
theorem grow_count {es : Finset E} {l r : E → V} (s x : Finset V) :
    (grow es l r s x).card = x.card + (neighbors es l r s x).card := by
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro v hv hn
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hn
  exact (edge_sides he).2.2.1 hv

omit [DecidableEq E] in
theorem outer_count {es : Finset E} {l r : E → V} {d : Nat} (deg : degreeBound es l r d)
    (s x : Finset V) : (cross es l r s x).card ≤ d*(neighbors es l r s x).card :=
  map_bound (outer l r x) cross_subset (fun _ e => Finset.mem_image_of_mem _ e)
    (fun _ e => (edge_sides e).2.2.2.2) deg

def ball (es : Finset E) (l r : E → V) (s : Finset V) (u : V) : Nat → Finset V
  | 0 => {u}
  | n+1 => grow es l r s (ball es l r s u n)

omit [DecidableEq E] in
theorem ball_inside (es : Finset E) (l r : E → V) (s : Finset V) {u : V}
    (hu : u ∈ s) (n : Nat) : ball es l r s u n ⊆ s := by
  induction n with
  | zero => simpa [ball] using hu
  | succ n ih => exact grow_inside ih

omit [DecidableEq E] in
theorem ball_mono (es : Finset E) (l r : E → V) (s : Finset V) (u : V) :
    Monotone (ball es l r s u) := by
  apply monotone_nat_of_le_succ
  intro n e he
  exact Finset.mem_union_left _ he

theorem doubling {f : Nat → Nat} {d n : Nat} (hd : 0 < d)
    (mono : Monotone f) (step : ∀ i, 2*f i ≤ n → d*f i + f i ≤ d*f (i+1))
    (s : Nat) (small : 2*f (s+d) ≤ n) : 2*f s ≤ f (s+d) := by
  have gain (j : Nat) (hj : j ≤ d) : d*f s + j*f s ≤ d*f (s+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have up : f (s+j) ≤ f (s+d) := mono (by omega)
      have one := step (s+j) (by omega)
      have prev := ih (by omega)
      have inc : f s ≤ f (s+j) := mono (by omega)
      rw [Nat.succ_mul]
      change d*f s + (j*f s + f s) ≤ d*f (s+j+1)
      omega
  have h := gain d (Nat.le_refl _)
  apply Nat.le_of_mul_le_mul_left _ hd
  simpa [Nat.mul_add, two_mul] using h

theorem above_half {f : Nat → Nat} {d n : Nat} (hd : 0 < d)
    (mono : Monotone f) (initial : 1 ≤ f 0) (bounded : ∀ i, f i ≤ n)
    (step : ∀ i, 2*f i ≤ n → d*f i + f i ≤ d*f (i+1)) :
    n < 2*f (d*(n.log2+1)) := by
  by_contra! small
  have grow (j : Nat) (hj : j ≤ n.log2+1) : 2^j ≤ f (d*j) := by
    induction j with
    | zero => simpa using initial
    | succ j ih =>
      have prev := ih (by omega)
      have upto : d*(j+1) ≤ d*(n.log2+1) := Nat.mul_le_mul_left _ hj
      have bound := mono upto
      rw [Nat.mul_succ] at bound ⊢
      have more := doubling hd mono step (d*j) (by omega)
      rw [Nat.pow_succ]
      omega
  have h := grow (n.log2+1) (Nat.le_refl _)
  have large := Nat.lt_log2_self (n := n)
  have limit := bounded (d*(n.log2+1))
  omega

theorem majority_ball {es late : Finset E} {l r : E → V} {s : Finset V} {d : Nat}
    (hd : 0 < d) (sub : late ⊆ es) (mat : degreeBound late l r 1)
    (deg : degreeBound (es\late) l r d) (expands : Expands es l r s)
    (u : V) (hu : u ∈ s) :
    let b := ball (es\late) l r s u
    s.card < 2*(b (d*(s.card.log2+1))).card := by
  let b := ball (es\late) l r s u
  let f := fun n => (b n).card
  have mono : Monotone f := fun i j h => Finset.card_le_card (ball_mono _ _ _ _ _ h)
  have init : 1 ≤ f 0 := by simp [f,b,ball]
  have bound : ∀ i, f i ≤ s.card := fun i => Finset.card_le_card (ball_inside _ _ _ _ hu i)
  apply above_half hd mono init bound
  intro i small
  have pos : 0 < (b i).card := lt_of_lt_of_le (by omega : 0 < f 0) (mono (Nat.zero_le i))
  have inc := remaining_cut sub mat expands (ball_inside _ _ _ _ hu i) pos small
  have outer := outer_count deg s (b i)
  have eq := grow_count (es := es\late) (l := l) (r := r) s (b i)
  change d*(b i).card+(b i).card ≤ d*(grow (es\late) l r s (b i)).card
  rw [eq,Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.le_of_lt inc) outer) _

def joins (l r : E → V) (e : E) (x y : V) : Prop :=
  (l e=x ∧ r e=y) ∨ (l e=y ∧ r e=x)

inductive Trail (l r : E → V) (allow : E → Prop) : V → V → Nat → Prop
  | nil (x) : Trail l r allow x x 0
  | snoc {x y z n} (p : Trail l r allow x y n) (e : E) (ok : allow e)
      (connects : joins l r e y z) : Trail l r allow x z (n+1)

omit [DecidableEq V] [DecidableEq E] in
theorem Trail.append {l r : E → V} {allow : E → Prop} {x y z i j}
    (p : Trail l r allow x y i) (q : Trail l r allow y z j) : Trail l r allow x z (i+j) := by
  induction q with
  | nil => exact p
  | snoc _ e ok edge ih => exact .snoc ih e ok edge

omit [DecidableEq V] [DecidableEq E] in
theorem Trail.reverse {l r : E → V} {allow : E → Prop} {x y i}
    (p : Trail l r allow x y i) : Trail l r allow y x i := by
  induction p with
  | nil => exact .nil _
  | @snoc y z n _ e ok step ih =>
    have rev : joins l r e z y := step.symm
    have prep := (Trail.snoc (.nil z) e ok rev).append ih
    simpa only [Nat.zero_add,Nat.one_add,Nat.succ_eq_add_one] using prep

omit [DecidableEq V] [DecidableEq E] in
theorem Trail.map {l r : E → V} {allow new : E → Prop}
    (imp : ∀ e, allow e → new e) {x y i} (p : Trail l r allow x y i) :
    Trail l r new x y i := by
  induction p with
  | nil => exact .nil _
  | snoc _ e ok step ih => exact .snoc ih e (imp e ok) step

omit [DecidableEq E] in
theorem ball_route (es : Finset E) (l r : E → V) (s : Finset V) (u v : V) (j : Nat)
    (hv : v ∈ ball es l r s u j) :
    ∃ k ≤ j, Trail l r (· ∈ es) u v k := by
  induction j generalizing v with
  | zero =>
    have eq : v=u := by simpa only [ball,Finset.mem_singleton] using hv
    subst v
    exact ⟨0,Nat.le_refl _,.nil _⟩
  | succ j ih =>
    rcases Finset.mem_union.mp hv with earlier | exit
    · obtain ⟨k,le,path⟩ := ih _ earlier
      exact ⟨k,by omega,path⟩
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp exit
      obtain ⟨k,le,path⟩ := ih _ (edge_sides he).1
      have tr : joins l r e (inner l r (ball es l r s u j) e) (outer l r (ball es l r s u j) e) := by
        by_cases side : l e ∈ ball es l r s u j <;> simp [inner,outer,joins,side]
      exact ⟨k+1,by omega,.snoc path e (cross_subset he) tr⟩

theorem short_route {es late : Finset E} {l r : E → V} {s : Finset V} {d : Nat}
    (hd : 0 < d) (sub : late ⊆ es) (mat : degreeBound late l r 1)
    (deg : degreeBound (es\late) l r d) (expand : Expands es l r s)
    {u v : V} (hu : u ∈ s) (hv : v ∈ s) :
    ∃ k ≤ 2*(d*(s.card.log2+1)), Trail l r (· ∈ es\late) u v k := by
  let k := d*(s.card.log2+1)
  let a := ball (es\late) l r s u k
  let b := ball (es\late) l r s v k
  have ma : s.card < 2*a.card := majority_ball hd sub mat deg expand u hu
  have mb : s.card < 2*b.card := majority_ball hd sub mat deg expand v hv
  have ab : a ∪ b ⊆ s := Finset.union_subset (ball_inside _ _ _ _ hu _) (ball_inside _ _ _ _ hv _)
  have some : ∃ z, z ∈ a ∧ z ∈ b := by
    by_contra! separate
    have dis : Disjoint a b := Finset.disjoint_left.mpr separate
    have ca := Finset.card_le_card ab
    rw [Finset.card_union_of_disjoint dis] at ca
    omega
  obtain ⟨z,ha,hb⟩ := some
  obtain ⟨pa,ia,A⟩ := ball_route _ _ _ _ _ _ _ ha
  obtain ⟨pb,ib,B⟩ := ball_route _ _ _ _ _ _ _ hb
  refine ⟨pa+pb,?_,A.append B.reverse⟩
  change pa+pb ≤ 2*k
  omega

omit [DecidableEq E] in
theorem degree_mono {es small : Finset E} {l r : E → V} {d : Nat}
    (sub : small ⊆ es) (deg : degreeBound es l r d) : degreeBound small l r d := by
  intro v
  apply le_trans (Finset.card_le_card ?_) (deg v)
  intro e he
  have h := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨sub h.1,h.2⟩

/-- More than 2 n floor(log₂ n) edges in ordered degree-one batches imply
an edge with a route of at most 2 d (1+floor(log₂ n)) strictly earlier edges.
The length bound counts edges and the proof retains their actual identifiers. -/
theorem dense_prior_route (es : Finset E) (l r : E → V) (s : Finset V) (time : E → Nat)
    {d : Nat} (hd : 0 < d) (deg : degreeBound es l r d)
    (matching : ∀ i, degreeBound (es.filter (fun e => time e=i)) l r 1)
    (dense : charge s.card < (inside es l r s).card) :
    ∃ e ∈ es, ∃ k ≤ 2*(d*(s.card.log2+1)),
      Trail l r (fun f => f ∈ es ∧ time f < time e) (l e) (r e) k := by
  classical
  obtain ⟨t,ts,nonempty,expand⟩ := expanding_block es l r s dense
  let pool := inside es l r t
  obtain ⟨e,he,last⟩ := Finset.exists_max_image pool time nonempty
  let late := pool.filter (fun f => time f=time e)
  have inEs : pool ⊆ es := fun ⦃_⦄ h => (Finset.mem_filter.mp h).1
  have lateIn : late ⊆ pool := Finset.filter_subset _ _
  have hm : degreeBound late l r 1 := by
    apply degree_mono _ (matching (time e))
    intro v hv
    obtain ⟨h,eq⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨inEs h,eq⟩
  have hp : Expands pool l r t := by
    intro x hx hp hs
    have eq : cross pool l r t x = cross es l r t x := by
      ext f
      simp [pool,cross,inside,and_assoc,and_left_comm,and_comm]
    rw [eq]
    exact expand x hx hp hs
  have oldDeg := degree_mono (Finset.sdiff_subset.trans inEs : pool\late ⊆ es) deg
  have loc := (Finset.mem_filter.mp he).2
  obtain ⟨k,hk,path⟩ := short_route hd lateIn hm oldDeg hp loc.1 loc.2
  have nt := Finset.card_le_card ts
  have nonzero : t.card ≠ 0 := (Finset.card_pos.mpr ⟨l e,loc.1⟩).ne'
  have logBound : t.card.log2 ≤ s.card.log2 :=
    (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le nonzero).trans nt)
  refine ⟨e,inEs he,k,hk.trans (by gcongr),path.map ?_⟩
  intro f hf
  obtain ⟨atPool,notLate⟩ := Finset.mem_sdiff.mp hf
  have hle := last f atPool
  have ne : time f ≠ time e := fun eq => notLate (Finset.mem_filter.mpr ⟨atPool,eq⟩)
  exact ⟨inEs atPool,by omega⟩

end UndirectedSSSP.MatchingBatches
