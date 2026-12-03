import OwnerPrim
import RootCertificate

/-! Compile the chronological successful Prim frontier insertions into
the actual original-numbered local parent forest and discharge root
minimality. Unreached components without a requested pivot are represented
by singleton roots; these never meet a positive-radius scanned component. -/
namespace UndirectedSSSP.OwnerForest
open OwnerPrim LocalArms
open OriginalSSSP (Edges)
open Bottleneck (Path)
noncomputable section
variable {n m : Nat}

structure Sound (es : Edges n m) (s : State n m) : Prop where
  unique : s.seen.Nodup
  cold : ∀x, x∉s.seen → s.parent x=none
  roots : ∀x, s.parent x=none → s.raw x=root x
  links : ∀ {x y id}, s.parent x=some (y,id) → x∈s.seen ∧ y∈s.seen ∧
    s.seen.idxOf y<s.seen.idxOf x ∧ Uses es x id y ∧ s.raw x=grow (Price es id) (s.raw y)

theorem start_sound (es : Edges n m) (marked : Fin n → Bool) : Sound es (start marked) where
  unique := List.Nodup.filter _ (List.nodup_finRange n)
  cold := fun _ _ => rfl
  roots := fun _ _ => rfl
  links := fun h => by cases h

theorem add_sound {es : Edges n m} {active : Fin m → Bool} {s : State n m} {d : Row n m}
    (old : Sound es s) (take : pick es active s=some d) : Sound es (add es s d) := by
  obtain ⟨present,⟨tail,fresh⟩,_⟩ := picked take
  have inc := ((rows_iff _ _ _).mp present).2
  have nt : d.tail≠d.head := fun h => fresh (h ▸ tail)
  constructor
  · refine List.nodup_append.mpr ⟨old.unique,by simp,?_⟩
    intro x hx y hy eq
    exact fresh ((eq.trans (List.mem_singleton.mp hy)) ▸ hx)
  · intro x absent
    have no : x∉s.seen := fun h => absent (List.mem_append_left _ h)
    have ne : x≠d.head := fun h => absent (List.mem_append_right _ (List.mem_singleton.mpr h))
    simpa only [add,Function.update_of_ne ne] using old.cold x no
  · intro x rooted
    by_cases eq : x=d.head
    · simp only [add,eq,Function.update_self,reduceCtorEq] at rooted
    · simp only [add,Function.update_of_ne eq] at rooted ⊢
      exact old.roots x rooted
  · intro x y id parent
    by_cases eq : x=d.head
    · subst x
      simp only [add,Function.update_self,Option.some.injEq,Prod.mk.injEq] at parent
      obtain ⟨rfl,rfl⟩ := parent
      refine ⟨List.mem_append_right _ (by simp),List.mem_append_left _ tail,?_,inc.reverse,?_⟩
      · change (s.seen++[d.head]).idxOf d.tail<(s.seen++[d.head]).idxOf d.head
        rw [List.idxOf_append_of_mem tail,List.idxOf_append_of_notMem fresh]
        simpa using List.idxOf_lt_length_iff.mpr tail
      · simp only [add,Function.update_self,Function.update_of_ne nt]
    · simp only [add,Function.update_of_ne eq] at parent
      obtain ⟨sx,sy,idx,pr,raw⟩ := old.links parent
      have ny : y≠d.head := fun h => fresh (h ▸ sy)
      refine ⟨List.mem_append_left _ sx,List.mem_append_left _ sy,?_,pr,?_⟩
      · simpa only [add,List.idxOf_append_of_mem sx,List.idxOf_append_of_mem sy] using idx
      · simpa only [add,Function.update_of_ne eq,Function.update_of_ne ny] using raw

theorem run_sound (es : Edges n m) (active : Fin m → Bool) (marked : Fin n → Bool) (k : Nat) :
    Sound es (run es active marked k) := by
  induction k with
  | zero => exact start_sound _ _
  | succ k ih =>
    change Sound es (pass es active (run es active marked k))
    unfold pass
    split <;> rename_i h
    · exact ih
    · exact add_sound ih h

def orderList (s : State n m) := s.seen++(List.finRange n).filter (fun x => decide (x∉s.seen))

theorem order_complete (s : State n m) (x : Fin n) : x∈orderList s := by
  apply List.mem_append.mpr
  by_cases yes : x∈s.seen
  · exact .inl yes
  · exact .inr (List.mem_filter.mpr ⟨FiniteMetric.member_range _,decide_eq_true yes⟩)

theorem order_unique {es : Edges n m} {s : State n m} (good : Sound es s) : (orderList s).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨good.unique,List.Nodup.filter _ (List.nodup_finRange n),?_⟩
  intro x prev y later eq
  subst y
  exact (of_decide_eq_true (List.mem_filter.mp later).2) prev

theorem order_length {es : Edges n m} {s : State n m} (good : Sound es s) : (orderList s).length=n := by
  have toRange : orderList s⊆List.finRange n := fun _ _ => FiniteMetric.member_range _
  have fromRange : List.finRange n⊆orderList s := fun _ _ => order_complete _ _
  have h := (List.subperm_of_subset (order_unique good) toRange).length_le
  have r := (List.subperm_of_subset (List.nodup_finRange n) fromRange).length_le
  simp only [List.length_finRange] at h r
  exact le_antisymm h r

def order {es : Edges n m} {s : State n m} (good : Sound es s) : Fin n≃Fin n :=
  (List.Nodup.getEquivOfForallMemList (orderList s) (order_unique good) (order_complete s)).symm.trans
    (finCongr (order_length good))

private theorem get_vec {A : Type*} (f : Fin n → A) (x : Fin n) : (Vector.ofFn f).get x=f x := by
  change (Vector.ofFn f)[x.val]=f x
  simp

def forest {es : Edges n m} {s : State n m} (good : Sound es s) : LocalArms.Forest es where
  order := order good
  parent := Vector.ofFn s.parent
  incidence := by
    intro x y id parent
    rw [get_vec] at parent
    exact (good.links parent).2.2.2.1
  earlier := by
    intro x y id parent
    rw [get_vec] at parent
    obtain ⟨sx,sy,early,_⟩ := good.links parent
    change (orderList s).idxOf y<(orderList s).idxOf x
    simpa only [orderList,List.idxOf_append_of_mem sx,List.idxOf_append_of_mem sy] using early

theorem parents {es : Edges n m} {s : State n m} (good : Sound es s) (x : Fin n) :
    (forest good).parent.get x=s.parent x := get_vec _ _

theorem table_eq {es : Edges n m} {s : State n m} (good : Sound es s) (x : Fin n) :
    data es (forest good) x=s.raw x := by
  have eval : ∀ {x d}, Arm (forest good) x d → d=s.raw x := by
    intro u d path
    induction path with
    | stop none =>
      rw [parents] at none
      exact (good.roots _ none).symm
    | step parent _ ih =>
      rw [parents] at parent
      exact (congrArg (grow _) ih).trans (good.links parent).2.2.2.2.symm
  exact eval (computed (forest good) x)

theorem length_le {es : Edges n m} {s : State n m} (good : Sound es s) : s.seen.length≤n := by
  have sub : s.seen⊆List.finRange n := fun _ _ => FiniteMetric.member_range _
  simpa only [List.length_finRange] using (List.subperm_of_subset good.unique sub).length_le

theorem when_live (es : Edges n m) (active : Fin m → Bool) (marked : Fin n → Bool) (k : Nat)
    (live : pick es active (run es active marked k)≠none) : k≤(run es active marked k).seen.length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    change pick es active (pass es active (run es active marked k))≠none at live
    change k+1≤(pass es active (run es active marked k)).seen.length
    cases before : pick es active (run es active marked k) with
    | none => simp [pass,before] at live
    | some d =>
      have old := ih (by simp [before])
      simpa only [pass,before,add,List.length_append,List.length_singleton] using Nat.succ_le_succ old

theorem finished (es : Edges n m) (active : Fin m → Bool) (marked : Fin n → Bool) :
    pick es active (run es active marked n)=none := by
  cases result : pick es active (run es active marked n) with
  | none => rfl
  | some d =>
    have above := when_live es active marked n (by simp [result])
    have inside := length_le (run_sound es active marked (n+1))
    change (pass es active (run es active marked n)).seen.length≤n at inside
    simp only [pass,result,add,List.length_append,List.length_singleton] at inside
    omega

theorem closed {es : Edges n m} {active : Fin m → Bool} {s : State n m} (done : pick es active s=none)
    {x y : Fin n} {a : ℝ} (path : Path (cheap es active a) x y) (old : x∈s.seen) : y∈s.seen := by
  by_contra no
  obtain ⟨d,member,eligible,_⟩ := frontier s path old no
  obtain ⟨q,chosen,_⟩ := (Geometry.cheapest_spec (fun row => decide (Eligible s row))
    (fun row => (es.get row.id).weight) (rows es active)).2 d member (decide_eq_true eligible)
  change pick es active s=some q at chosen
  rw [done] at chosen
  contradiction

def build (es : Edges n m) (active : Fin m → Bool) (marked : Fin n → Bool) : LocalArms.Forest es :=
  forest (run_sound es active marked n)

/-- Every numerical input edge is dominated by a selected tree path.
Taking all original edges is always valid. An original MST allows the
same construction to enumerate just its own frontier incidences. -/
def Covers (es : Edges n m) (active : Fin m → Bool) : Prop :=
  ∀ {x y id}, Uses es x id y → Path (cheap es active (Price es id)) x y

theorem all_covers (es : Edges n m) : Covers es (fun _ => true) :=
  fun {_ _ id} h => .cons ⟨id,rfl,h,le_rfl⟩ (.nil _)

theorem strict_same {es : Edges n m} {active : Fin m → Bool} (cover : Covers es active)
    (marked : Fin n → Bool) {x y id} (inc : Uses es x id y)
    (light : Price es id<(data es (build es active marked) x).radius) :
    sig (data es (build es active marked) x)=sig (data es (build es active marked) y) := by
  let S := run es active marked n
  have sound : Sound es S := run_sound _ _ _ _
  have atX := table_eq sound x
  have atY := table_eq sound y
  change Price es id < (data es (forest sound) x).radius at light
  change sig (data es (forest sound) x) = sig (data es (forest sound) y)
  rw [atX] at light ⊢
  rw [atY]
  have seen : x∈S.seen := by
    by_contra no
    rw [sound.roots x (sound.cold x no)] at light
    exact not_lt_of_ge (es.get id).weight.property light
  have path := cover inc
  have target := closed (finished es active marked) path seen
  exact run_uniform es active marked n (Price es id) (es.get id).weight.property x seen y target path (.inl light)

theorem minimal {es : Edges n m} {active : Fin m → Bool} (cover : Covers es active) (marked : Fin n → Bool) :
    LocalAdmission.RootMinimal es (build es active marked) := by
  apply RootCertificate.minimal_of_edges
  intro x y id inc
  by_cases below : Price es id<(data es (build es active marked) x).radius
  · have eq := congrArg Prod.snd (strict_same cover marked inc below)
    change (data es (build es active marked) x).radius=(data es (build es active marked) y).radius at eq
    rw [eq]; exact le_max_right _ _
  · exact (le_of_not_gt below).trans (le_max_left _ _)

theorem different_pays {es : Edges n m} {active : Fin m → Bool} (cover : Covers es active) (marked : Fin n → Bool)
    {x y id} (inc : Uses es x id y) (different : (data es (build es active marked) x).owner ≠
      (data es (build es active marked) y).owner) :
    max (data es (build es active marked) x).radius (data es (build es active marked) y).radius≤Price es id := by
  apply max_le
  · by_contra! below
    exact different (congrArg Prod.fst (strict_same cover marked inc below))
  · by_contra! below
    exact different (congrArg Prod.fst (strict_same cover marked inc.reverse below)).symm

end
end UndirectedSSSP.OwnerForest
