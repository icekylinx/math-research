import RoleBaselines

/-! A positive reference root constructed from its existing finite scalar
archive and its administrative forcing. All machine keys, the extrema
and the comparison/addition capacity are computed. -/
noncomputable section
namespace UndirectedSSSP.ArchiveRoot
open scoped NNReal
open WindowExhaustion (Sites)
open ClosedPhysicalRoot (Book Ports)
open GraphForest (Root)
open RoleBaselines (Model SafeArchive)
variable {A T V : Type*}

def extrema : Sites A → (A → ℝ) → ℝ × ℝ
  | .leaf a,f => (f a,f a)
  | .children l r,f =>
    let left := extrema l f
    let right := extrema r f
    (min left.1 right.1,max left.2 right.2)

theorem inside (tree : Sites A) (cost : A → ℝ) (a : A) (owns : tree.Owns a) :
    (extrema tree cost).1 ≤ cost a ∧ cost a ≤ (extrema tree cost).2 := by
  induction tree with
  | leaf v =>
    have eq : a=v := owns
    simp [extrema,eq]
  | children l r il ir =>
    rcases owns with hl | hr
    · exact ⟨(min_le_left ..).trans (il hl).1,(il hl).2.trans (le_max_left ..)⟩
    · exact ⟨(min_le_right ..).trans (ir hr).1,(ir hr).2.trans (le_max_right ..)⟩

theorem occupied (s : Sites A) : ∃ a, s.Owns a := by
  induction s with
  | leaf a => exact ⟨a,rfl⟩
  | children l r ih _ =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨a,.inl ha⟩

def budget (lo cap w : ℝ) (positive : 0<w) : Nat :=
  Nat.find (WindowExhaustion.budget_exists lo cap w positive)

theorem advances (lo cap w : ℝ) (positive : 0<w) (live : ¬cap≤lo) :
    budget (lo+w) cap w positive < budget lo cap w positive := by
  let n := budget lo cap w positive
  have bound : cap≤lo+(n:ℝ)*w := Nat.find_spec (WindowExhaustion.budget_exists lo cap w positive)
  have nz : 0<n := by
    by_contra! small
    have zero : n=0 := Nat.eq_zero_of_le_zero small
    simp [zero] at bound
    exact live bound
  have unit : 1≤n := nz
  have tail : cap≤lo+w+((n-1:Nat):ℝ)*w := by
    rw [Nat.cast_sub unit,Nat.cast_one]
    linarith
  exact (Nat.find_min' (WindowExhaustion.budget_exists (lo+w) cap w positive) tail).trans_lt
    (Nat.sub_lt nz (by decide))

/-- Runtime recurs only on the next comparison and a single real addition.
The Archimedean measure is confined to the termination proof. -/
def capacity (lo cap w : ℝ) (positive : 0<w) : {n : Nat // cap≤lo+(n:ℝ)*w} := by
  classical
  if done : cap≤lo then
    exact ⟨0,by simpa using done⟩
  else
    let tail := capacity (lo+w) cap w positive
    exact ⟨tail.1+1,by have rem := tail.2; push_cast; linarith⟩
termination_by budget lo cap w positive
decreasing_by exact advances lo cap w positive done

def key (p : Ports A T) (force : Book A T → A → ℝ) (b : Book A T) (a : A) : ℝ :=
  ScalarExecution.current (p.template a).address (force b a) (b.offers.filter (fun o=>o.targetRoot==p.root))

theorem lower_current (s : Model V) (i : Nat) (force : ℝ) (offers : List ProxyCalendar.Offer)
    (floor : s.baseline i ≤ force) (archive : SafeArchive s offers) :
    s.baseline i ≤ ScalarExecution.current i force offers := by
  induction offers with
  | nil => exact floor
  | cons q rest ih =>
    have tail := ih (fun o ho => archive o (List.mem_cons_of_mem _ ho))
    by_cases matchId : q.destination=i
    · have top := archive q (List.mem_cons_self ..)
      rw [matchId] at top
      simpa [ScalarExecution.current,matchId] using le_min top tail
    · simpa [ScalarExecution.current,matchId] using tail

theorem lower (s : Model V) (p : Ports A T) (force : Book A T → A → ℝ) (b : Book A T) (a : A)
    (floor : s.baseline (p.template a).address ≤ force b a) (safe : SafeArchive s b.offers) :
    s.baseline (p.template a).address ≤ key p force b a :=
  lower_current s _ _ _ floor (fun o ho=>safe o (List.mem_filter.mp ho).1)

/-- Extrema cover the registered real sites only. Other addresses receive
the dummy opening and are never probed by this root. -/
def construct (p : Ports A T) (sites : Sites A) (w : ℝ) (positive : 0<w)
    (force : Book A T → A → ℝ) : Root A T := by
  classical
  let span := fun book => extrema sites (key p force book)
  refine ⟨p,sites,fun b=>(span b).1,fun b=>(span b).2,w,positive,
    fun b=>(capacity (span b).1 (span b).2 w positive).1,fun b=>(capacity _ _ w positive).2,
    fun b a=>if sites.Owns a then key p force b a else (span b).1,?_⟩
  intro b a
  by_cases own : sites.Owns a
  · simpa only [if_pos own] using inside sites (key p force b) a own
  · obtain ⟨x,hx⟩ := occupied sites
    have hr := inside sites (key p force b) x hx
    exact ⟨by simp [own],by simp [own,span,hr.1.trans hr.2]⟩

theorem actual_key (p : Ports A T) (sites : Sites A) (w : ℝ) (positive : 0<w) (force : Book A T → A → ℝ)
    (b : Book A T) (a : A) (own : sites.Owns a) :
    (construct p sites w positive force).initialKey b a=key p force b a := by
  classical
  simp [construct,own]

end UndirectedSSSP.ArchiveRoot
