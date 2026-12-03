import NativeRadialEnvelope

/-! A simple envelope path pays boundedly many steps at each body scale.
The first body grows by a fixed local ratio, and every later body fits at
half the departing radius of the preceding body. -/
namespace UndirectedSSSP.RadialAttenuation

open scoped NNReal
open Bottleneck (Path)
open NativeRadialEnvelope (Directed Link SupportWalk)

variable {n m : Nat} {B : Type*} [DecidableEq B]

inductive Trace (edges : List (Link n m)) : Fin n → Fin n → List (Fin n) → ℝ≥0 → Prop
  | nil (x) : Trace edges x x [] 0
  | cons {e : Link n m} {y xs cost} : e∈edges → Trace edges e.head y xs cost →
      Trace edges e.tail y (e.tail::xs) (e.support+cost)

theorem Trace.support {edges : List (Link n m)} {x y : Fin n} {xs : List (Fin n)} {cost : ℝ≥0}
    (walk : Trace edges x y xs cost) : SupportWalk edges x y cost := by
  induction walk with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

private theorem Trace.suffix {edges : List (Link n m)} {x y v : Fin n} {xs : List (Fin n)} {cost : ℝ≥0}
    (walk : Trace edges x y xs cost) (appears : v∈xs) :
    ∃ ys c,ys.Sublist xs ∧ Trace edges v y ys c := by
  induction walk with
  | nil => simp at appears
  | @cons e y xs c ens rest ih =>
    rcases List.mem_cons.mp appears with same | past
    · subst v
      exact ⟨_,_,List.Sublist.refl _,.cons ens rest⟩
    · obtain ⟨ys,c,sub,trace⟩ := ih past
      exact ⟨ys,c,sub.cons _,trace⟩

theorem simple {edges : List (Link n m)} {x y : Fin n} (route : Path (Directed edges) x y) :
    ∃ xs c,xs.Nodup ∧ Trace edges x y xs c := by
  induction route with
  | nil => exact ⟨[],0,List.nodup_nil,.nil _⟩
  | cons arc rest ih =>
    obtain ⟨e,found,rfl,rfl⟩ := arc
    obtain ⟨xs,c,nodup,trace⟩ := ih
    by_cases seen : e.tail∈xs
    · obtain ⟨ys,c,sub,trace⟩ := trace.suffix seen
      exact ⟨ys,c,nodup.sublist sub,trace⟩
    · exact ⟨_,_,List.nodup_cons.mpr ⟨seen,nodup⟩,.cons found trace⟩

structure Geometry (edges : List (Link n m)) (body : Fin n → Option B) (r : Fin n → ℝ≥0)
    (t : Nat) (G C : ℝ≥0) : Prop where
  one : 1≤G
  small : ∀ b, ((List.finRange n).filter (fun x => decide (body x=some b))).length≤t
  tail : ∀ e∈edges, ∃ b,body e.tail=some b
  hard : ∀ x,body x=none → r x=0
  price : ∀ e∈edges, e.support≤C*(r e.tail+r e.head)
  growth : ∀ e∈edges,r e.head≤G*r e.tail
  shrink : ∀ e∈edges, ∀ b,body e.head=some b → body e.tail≠some b → ∀ x,body x=some b → r x≤r e.tail/2

variable {edges : List (Link n m)} {body : Fin n → Option B} {r : Fin n → ℝ≥0} {t : Nat} {G C : ℝ≥0}

private def count (body : Fin n → Option B) (xs : List (Fin n)) (b : B) : Nat :=
  (xs.filter (fun x => decide (body x=some b))).length

private theorem count_cons {x : Fin n} {xs : List (Fin n)} {b : B} (owner : body x=some b) :
    count body (x::xs) b = count body xs b+1 := by simp [count,owner]

private theorem small_count (model : Geometry edges body r t G C) {xs : List (Fin n)} (nd : xs.Nodup) (b : B) :
    count body xs b≤t := by
  apply le_trans _ (model.small b)
  apply (List.subperm_of_subset (nd.filter _ ) ?_).length_le
  intro x hx
  exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hx).2⟩

private theorem hard_empty (model : Geometry edges body r t G C) {x y : Fin n} {xs : List (Fin n)} {cost : ℝ≥0}
    (walk : Trace edges x y xs cost) (hard : body x=none) : cost=0 := by
  cases walk with
  | nil => rfl
  | cons found _ =>
    obtain ⟨b,marked⟩ := model.tail _ found
    rw [hard] at marked
    contradiction

private theorem step_cost (model : Geometry edges body r t G C) {e : Link n m} (found : e∈edges)
    {R : ℝ≥0} (first : r e.tail≤R) (last : r e.head≤R) : e.support≤2*C*R := by
  calc
    e.support ≤ C*(r e.tail+r e.head) := model.price e found
    _ ≤ C*(R+R) := mul_le_mul_of_nonneg_left (add_le_add first last) zero_le
    _ = 2*C*R := by ring

private theorem half_le (R : ℝ≥0) : R/2≤R :=
  div_le_self zero_le (by norm_num)

private theorem cross_tail_cost {N : Nat} {R cost : ℝ≥0}
    (few : N≤t) (bound : cost≤2*C*((N+t : Nat) : ℝ≥0)*(R/2)) : cost≤2*C*(t : ℝ≥0)*R := by
  calc
    cost ≤ 2*C*((N+t : Nat) : ℝ≥0)*(R/2) := bound
    _ ≤ 2*C*((t+t : Nat) : ℝ≥0)*(R/2) := by gcongr
    _ = 2*C*(t : ℝ≥0)*R := by push_cast; ring

private theorem pay_extra (C R : ℝ≥0) (a b : Nat) :
    2*C*R + 2*C*((a+b : Nat):ℝ≥0)*R = 2*C*((a+1+b : Nat):ℝ≥0)*R := by
  push_cast; ring

private theorem homogeneous (model : Geometry edges body r t G C)
    {x y : Fin n} {xs : List (Fin n)} {cost : ℝ≥0} (walk : Trace edges x y xs cost) (uniq : xs.Nodup)
    (b : B) (owner : body x=some b) (R : ℝ≥0) (within : ∀ v,body v=some b → r v≤R) :
    cost≤2*C*((count body xs b+t : Nat):ℝ≥0)*R := by
  induction walk generalizing b R with
  | nil => exact zero_le
  | @cons e y xs c original rest ih =>
    rw [count_cons owner]
    have first := within _ owner
    have nd := (List.nodup_cons.mp uniq).2
    cases next : body e.head with
    | none =>
      rw [hard_empty model rest next,add_zero]
      have last : r e.head≤R := by rw [model.hard _ next]; exact zero_le
      apply (step_cost model original first last).trans
      have a : 1≤count body xs b+1+t := by omega
      have cast : (1:ℝ≥0)≤((count body xs b+1+t : Nat):ℝ≥0) := by exact_mod_cast a
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cast (show 0≤2*C from zero_le))
          (show 0≤R from zero_le)
    | some j =>
      by_cases same : j=b
      · subst j
        have last := within _ next
        exact (add_le_add (step_cost model original first last) (ih nd b next R within)).trans_eq
          (pay_extra C R (count body xs b) t)
      · have different : body e.tail≠some j := by rw [owner]; exact fun h => same (Option.some.inj h).symm
        have nextWithin : ∀ v,body v=some j → r v≤R/2 := fun v h =>
          (model.shrink _ original j next different v h).trans (div_le_div_of_nonneg_right first zero_le)
        have last := (nextWithin _ next).trans (half_le R)
        have onward := cross_tail_cost (C:=C) (small_count model nd j) (ih nd j next (R/2) nextWithin)
        calc
          e.support+c ≤ 2*C*R+2*C*(t:ℝ≥0)*R := add_le_add (step_cost model original first last) onward
          _ ≤ 2*C*R+2*C*((count body xs b+t : Nat):ℝ≥0)*R := by gcongr; omega
          _ = _ := pay_extra C R (count body xs b) t

private theorem initial (model : Geometry edges body r t G C)
    {x y : Fin n} {xs : List (Fin n)} {cost : ℝ≥0} (walk : Trace edges x y xs cost) (uniq : xs.Nodup)
    (b : B) (owner : body x=some b) :
    cost≤2*C*((count body xs b+t : Nat):ℝ≥0)*(G^(count body xs b)*r x) := by
  induction walk generalizing b with
  | nil => exact zero_le
  | @cons e y xs c original rest ih =>
    rw [count_cons owner]
    let L := count body xs b
    let R := G^(L+1)*r e.tail
    have first : r e.tail≤R := le_mul_of_one_le_left zero_le (one_le_pow₀ model.one)
    have growth : G*r e.tail≤R :=
      mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ model.one (show 1≤L+1 by omega)) zero_le
    have last : r e.head≤R := (model.growth _ original).trans growth
    have nd := (List.nodup_cons.mp uniq).2
    apply (add_le_add_left (step_cost model original first last) c).trans
    have leftover : c≤2*C*((L+t : Nat):ℝ≥0)*R := by
      cases next : body e.head with
      | none => rw [hard_empty model rest next]; exact zero_le
      | some j =>
        by_cases same : j=b
        · subst j
          calc
            c ≤ 2*C*((L+t : Nat):ℝ≥0)*(G^L*r e.head) := ih nd b next
            _ ≤ 2*C*((L+t : Nat):ℝ≥0)*(G^L*(G*r e.tail)) := by gcongr; exact model.growth _ original
            _ = _ := by unfold R; rw [pow_succ]; ring
        · have different : body e.tail≠some j := by rw [owner]; exact fun h => same (Option.some.inj h).symm
          have nextWithin : ∀ v,body v=some j → r v≤R/2 := fun v h =>
            (model.shrink _ original j next different v h).trans (div_le_div_of_nonneg_right first zero_le)
          have onward := cross_tail_cost (C:=C) (small_count model nd j) (homogeneous model rest nd j next (R/2) nextWithin)
          exact onward.trans (by gcongr; omega)
    exact (add_le_add_right leftover _).trans_eq (pay_extra C R L t)

/-- `4*C*t*G^t` bounds the total support of an attaining path. -/
theorem attenuation (model : Geometry edges body r t G C) {x y : Fin n} (route : Path (Directed edges) x y) :
    ∃ support,SupportWalk edges x y support ∧ support≤(4*C*(t:ℝ≥0)*G^t)*r x := by
  obtain ⟨xs,c,nd,trace⟩ := simple route
  refine ⟨c,trace.support,?_⟩
  cases owned : body x with
  | none => rw [hard_empty model trace owned]; exact zero_le
  | some b =>
    have q := small_count model nd b
    have p : ((count body xs b+t : Nat):ℝ≥0)≤((t+t : Nat):ℝ≥0) := by exact_mod_cast (Nat.add_le_add_right q t)
    have exp := pow_le_pow_right₀ model.one q
    calc
      c ≤ 2*C*((count body xs b+t : Nat):ℝ≥0)*(G^(count body xs b)*r x) := initial model trace nd b owned
      _ ≤ 2*C*((t+t : Nat):ℝ≥0)*(G^t*r x) := by gcongr
      _ = _ := by push_cast; ring

open NativeRadialEnvelope (Parameters links consult_to_hard eligible_iff physical_from_original hard_radius distance)

variable {s : Fin n} {k : Nat} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}

noncomputable section

def siteRadius (g : HardeningPipeline.Geometry es p) (v : Fin n) : ℝ≥0 :=
  ((NativeRoles.table g).get v).radius

theorem path_link_price (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    {e : Link n m} (inNet : e∈links (HardeningPipeline.edges es) (NativeRoles.table g) params detours) :
    e.support≤max 2 (params.strong+1)*(siteRadius g e.tail+siteRadius g e.head) := by
  rcases List.mem_append.mp inNet with original | virtual
  · obtain ⟨dart,_,found⟩ := List.mem_filterMap.mp original
    obtain ⟨_,_,support,accepted⟩ := physical_from_original _ _ _ _ _ found
    have small := (eligible_iff _ _ _ _ _ _).mp accepted |>.2.2.1
    rw [support]
    calc
      _ ≤ (params.strong+1)*(siteRadius g e.tail+siteRadius g e.head) := by
        unfold distance siteRadius
        calc
          _ ≤ _ + params.strong*((Vector.get (NativeRoles.table g) e.tail).radius +
              (Vector.get (NativeRoles.table g) e.head).radius) + _ :=
            add_le_add_left (add_le_add_right small.le _) _
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
  · obtain ⟨v,_,found⟩ := List.mem_filterMap.mp virtual
    let a := (NativeRoles.table g).get v
    change (if a.hard then none else some ⟨v,a.host,a.radius+a.radius,.host v⟩)=some e at found
    split at found
    · contradiction
    · cases Option.some.inj found
      calc
        _ ≤ (2:ℝ≥0)*(siteRadius g v+siteRadius g a.host) := by
          change a.radius+a.radius≤2*(a.radius+_)
          rw [two_mul]; exact add_le_add (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_right zero_le)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le

theorem path_link_growth (g : HardeningPipeline.Geometry es p) (params : Parameters) (one : 1≤params.comparable)
    (detours : Vector ℝ≥0 m) {e : Link n m}
    (inNet : e∈links (HardeningPipeline.edges es) (NativeRoles.table g) params detours) :
    siteRadius g e.head≤params.comparable*siteRadius g e.tail := by
  rcases List.mem_append.mp inNet with original | virtual
  · obtain ⟨dart,_,found⟩ := List.mem_filterMap.mp original
    obtain ⟨_,_,_,accepted⟩ := physical_from_original _ _ _ _ _ found
    rcases (eligible_iff _ _ _ _ _ _).mp accepted |>.2.2.2 with hard | comp | small
    · have zero := NativeDelays.hard_radius_zero g _ hard
      rw [siteRadius,zero]; exact zero_le
    · have scale := of_decide_eq_true comp
      exact scale.2.2.2
    · exact small.le.trans (le_mul_of_one_le_left zero_le one)
  · obtain ⟨v,_,found⟩ := List.mem_filterMap.mp virtual
    rw [siteRadius,hard_radius g _ (consult_to_hard g v found).2]
    exact zero_le

end

end UndirectedSSSP.RadialAttenuation
