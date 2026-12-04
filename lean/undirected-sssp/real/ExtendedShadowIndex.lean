import ReferenceShadows

/-! Add independent private shadow stems to an existing owner forest.
Parents and original edge IDs remain in dense arrays, and all private
children precede the saved original upward order. -/
noncomputable section
namespace UndirectedSSSP.ExtendedShadowIndex
open scoped NNReal
open ReferenceShadows (ParentIndex Demand TreeLink)
variable {n e q : Nat} (base : ParentIndex n e) (anchor : Fin q → Fin n)

def parents : Vector (Option (Fin (n+q) × Fin (e+q))) (n+q) :=
  let old := base.parents
  Vector.ofFn (Fin.addCases
    (fun x => (old.get x).map (fun pair => (Fin.castAdd q pair.1,Fin.castAdd q pair.2)))
    (fun x => some (Fin.castAdd q (anchor x),Fin.natAdd e x)))

theorem old_at (x : Fin n) : (parents base anchor).get (Fin.castAdd q x) =
    (base.parents.get x).map (fun pair => (Fin.castAdd q pair.1,Fin.castAdd q pair.2)) := by
  rw [parents,show (Vector.ofFn _).get (Fin.castAdd q x)=_ from Vector.getElem_ofFn _]
  exact Fin.addCases_left x

theorem private_at (x : Fin q) : (parents base anchor).get (Fin.natAdd n x)=
    some (Fin.castAdd q (anchor x),Fin.natAdd e x) := by
  rw [parents,show (Vector.ofFn _).get (Fin.natAdd n x)=_ from Vector.getElem_ofFn _]
  exact Fin.addCases_right x

def order : List (Fin (n+q)) := (List.finRange q).map (Fin.natAdd n) ++ base.order.map (Fin.castAdd q)

private theorem apart (x : Fin q) (y : Fin n) : Fin.natAdd n x ≠ Fin.castAdd q y := by
  intro eq
  have same := congrArg Fin.val eq
  have lo := y.isLt
  simp only [Fin.val_natAdd,Fin.val_castAdd] at same
  omega

private theorem parent_old {x y : Fin n} {id : Fin (e+q)}
    (h : (parents base anchor).get (Fin.castAdd q y)=some (Fin.castAdd q x,id)) :
    ∃ i,base.parents.get y=some (x,i) := by
  rw [old_at] at h
  obtain ⟨⟨z,i⟩,mem,eq⟩ := Option.map_eq_some_iff.mp h
  have same : z=x := Fin.castAdd_inj.mp (congrArg Prod.fst eq)
  subst z
  exact ⟨i,mem⟩

private theorem no_private_parent (x : Fin q) (y : Fin (n+q)) (id : Fin (e+q)) :
    (parents base anchor).get y≠some (Fin.natAdd n x,id) := by
  intro h
  induction y using Fin.addCases with
  | left y =>
    rw [old_at] at h
    obtain ⟨⟨z,i⟩,_,eq⟩ := Option.map_eq_some_iff.mp h
    exact apart _ _ (congrArg Prod.fst eq).symm
  | right y =>
    rw [private_at] at h
    exact apart _ _ (congrArg Prod.fst (Option.some.inj h)).symm

def extend : ParentIndex (n+q) (e+q) where
  parents := parents base anchor
  order := order base
  unique := by
    apply List.nodup_append.mpr
    refine ⟨(List.nodup_finRange q).map (fun a b h => (Fin.natAdd_inj n).mp h),
      base.unique.map (fun a b h => Fin.castAdd_inj.mp h),?_⟩
    intro x a y b eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
    exact apart i j eq
  source x positive := by
    induction x using Fin.addCases with
    | left x =>
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨x,base.source x ?_,rfl⟩
      simpa only [old_at,Option.isSome_map] using positive
    | right x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)
  separate x id := by
    induction x using Fin.addCases with
    | left x =>
      intro h
      obtain ⟨i,mem⟩ := parent_old base anchor h
      exact base.separate x i mem
    | right x => exact no_private_parent base anchor x _ id
  ordered := by
    rw [order,List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨?_,?_,?_⟩
    · exact List.pairwise_of_forall (fun x y id => no_private_parent base anchor x _ id)
    · apply base.ordered.imp
      intro x y safe id h
      obtain ⟨i,mem⟩ := parent_old base anchor h
      exact safe i mem
    · intro x inside y present id
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
      exact no_private_parent base anchor i y id

def radius (old : Fin n → ℝ≥0) (stem : Fin q → ℝ≥0) : Fin (n+q) → ℝ≥0 :=
  Fin.addCases old (fun i => max (old (anchor i)) (stem i))

def weight (old : Fin e → ℝ≥0) (stem : Fin q → ℝ≥0) : Fin (e+q) → ℝ≥0 := Fin.addCases old stem

theorem bounds (old : Fin n → ℝ≥0) (oldWeight : Fin e → ℝ≥0) (stem : Fin q → ℝ≥0)
    (arms : ∀ x y i,base.parents.get x=some (y,i) → oldWeight i≤old x ∧ old y≤old x)
    (x y : Fin (n+q)) (i : Fin (e+q)) (known : (extend base anchor).parents.get x=some (y,i)) :
    weight oldWeight stem i≤radius anchor old stem x ∧ radius anchor old stem y≤radius anchor old stem x := by
  change (parents base anchor).get x=some (y,i) at known
  induction x using Fin.addCases with
  | left x =>
    rw [old_at] at known
    obtain ⟨⟨z,j⟩,mem,eq⟩ := Option.map_eq_some_iff.mp known
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simpa only [weight,radius,Fin.addCases_left] using arms x z j mem
  | right x =>
    rw [private_at] at known
    obtain ⟨rfl,rfl⟩ := Option.some.inj known
    simpa only [weight,radius,Fin.addCases_right,Fin.addCases_left] using
      And.intro (le_max_right (old (anchor x)) (stem x)) (le_max_left (old (anchor x)) (stem x))

theorem paid (old : Fin n → ℝ≥0) (oldWeight : Fin e → ℝ≥0) (stem : Fin q → ℝ≥0)
    (arms : ∀ x y i,base.parents.get x=some (y,i) → oldWeight i≤old x ∧ old y≤old x)
    (demands : List (Demand (n+q))) (supported : ∀ d∈demands,radius anchor old stem d.anchor≤d.price)
    {link : TreeLink (n+q) (e+q)} (found : link∈ReferenceShadows.treeLinks (extend base anchor) demands) :
    weight oldWeight stem link.edge≤(ofLex link.stamp).1 :=
  ReferenceShadows.tree_link_paid _ _ _ _ (bounds base anchor old oldWeight stem arms) supported found

end UndirectedSSSP.ExtendedShadowIndex
