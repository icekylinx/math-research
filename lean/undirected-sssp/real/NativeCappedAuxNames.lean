import NativeCappedSentinels

/-! Global uniqueness of all auxiliary lookup keys. Real leaves use
their physical rank, while a private sentinel uses its original node
number, independently of the first real rank recorded beside it. -/

namespace UndirectedSSSP.NativeCappedAuxNames

open NativeColdAuxiliary (Aux Key Acc collect close root)
open NativeColdGeometry (View)
open NativeColdRegistration (Valid)
open NativeClockBlueprint (size)
open OrderedCuts (rank)
open MarkTree (Site)

inductive Label where
  | leaf (rank : Nat)
  | stop (node : Nat)
  | empty
  deriving DecidableEq

def label : Key → Label
  | .real r => .leaf r
  | .sentinel n _ => .stop n
  | .empty => .empty

def labels : Aux → List Label
  | .tip k => [label k]
  | .fork _ l r => labels l++labels r

def written (s : Acc) := s.reverse.reverse.flatMap (fun q => labels q.2)

def names : View A p t → List Label
  | .quiet _ => []
  | .real _ _ i _ => [.leaf i]
  | .share _ _ _ l r => names l++names r
  | .clock _ _ _ j _ l r => names l++names r++[.stop j]

private theorem folded (xs : List (Nat × Aux)) (t : Aux) :
    labels (xs.foldl (fun t x => .fork x.1 x.2 t) t)=xs.reverse.flatMap (fun x => labels x.2)++labels t := by
  induction xs generalizing t with
  | nil => rfl
  | cons p xs ih => simp [List.foldl,ih,List.reverse_cons,labels,List.append_assoc]

private theorem pushed (s : Acc) (t : Aux) : written (s.push t)=written s++labels t := by
  simp [written,Acc.push,List.reverse_cons]

theorem collect_names (v : View A p t) (a : Acc) : written (collect v a)=written a++names v := by
  induction v generalizing a with
  | quiet => simp [collect,names]
  | real => simp [collect,names,pushed,labels,label]
  | share w id b l r il ir => simp [collect,names,il,ir,List.append_assoc]
  | clock w pos rad id extent l r il ir =>
    simp only [collect,pushed,close,folded,labels,label,names]
    change written a++(written (collect r (collect l {}))++[.stop id])=_
    rw [ir,il];simp [written,List.append_assoc]

def Fits (id n lo count : Nat) : Label → Prop
  | .stop j => id≤j ∧ j<id+n
  | .leaf i => lo≤i ∧ i<lo+count
  | .empty => False

private theorem divided {j : Label} {id lo n m p q : Nat} (left : Fits (id+1) n lo p j)
    (right : Fits (id+1+n) m (lo+p) q j) : False := by
  cases j <;> simp only [Fits] at left right <;> omega

private theorem growLeft {j : Label} {id lo n m p q : Nat} (here : Fits (id+1) n lo p j) :
    Fits id (1+n+m) lo (p+q) j := by cases j <;> simp_all [Fits] <;> omega

private theorem growRight {j : Label} {id lo n m p q : Nat} (here : Fits (id+1+n) m (lo+p) q j) :
    Fits id (1+n+m) lo (p+q) j := by cases j <;> simp_all [Fits] <;> omega

variable {read : Nat → Option A} {reserve : Nat → ℝ} {id lo : Nat}

theorem inventory (v : View A p t) (valid : Valid read reserve id lo v) :
    (names v).Nodup ∧ ∀x∈names v,Fits id (size t) lo (rank.lpack t) x := by
  induction v generalizing id lo with
  | quiet => simp [names]
  | real b j i a =>
    have eq := valid.2.1
    subst i
    simp [names,Fits,rank.lpack]
  | share w j b l r il ir =>
    obtain ⟨ld,lb⟩ := il valid.2.2.1
    obtain ⟨rd,rb⟩ := ir valid.2.2.2
    refine ⟨List.nodup_append.mpr ⟨ld,rd,fun x a y b eq => ?_⟩,?_⟩
    · subst y;exact divided (lb x a) (rb x b)
    · intro x mem
      rcases List.mem_append.mp mem with a|b
      · exact growLeft (lb x a)
      · exact growRight (rb x b)
  | clock w pos rad j extent l r il ir =>
    obtain ⟨rfl,_,_,_,vl,vr⟩ := valid
    obtain ⟨ld,lb⟩ := il vl
    obtain ⟨rd,rb⟩ := ir vr
    have dis : (names l++names r).Nodup := List.nodup_append.mpr ⟨ld,rd,by
      intro x a y b eq;subst y;exact divided (lb x a) (rb x b)⟩
    refine ⟨List.nodup_append.mpr ⟨dis,by simp,?_⟩,?_⟩
    · rintro x hx _ hy rfl
      obtain rfl := List.mem_singleton.mp hy
      rcases List.mem_append.mp hx with a|b
      · have h := (lb (.stop j) a).1;omega
      · have h := (rb (.stop j) b).1;omega
    · intro x hx
      rcases List.mem_append.mp hx with before|last
      · rcases List.mem_append.mp before with left|right
        · exact growLeft (lb x left)
        · exact growRight (rb x right)
      · obtain rfl := List.mem_singleton.mp last;simp [Fits,size]

theorem unique (v : View A none t) (valid : Valid read reserve id lo v) : (labels (root v)).Nodup := by
  have sorted := (inventory v valid).1
  cases v with
  | quiet => simp [root,collect,labels]
  | real => exact sorted
  | clock w pos rad j b l r =>
    change (labels (close j b.first (collect r (collect l {})))).Nodup
    simp only [close,folded,labels,label]
    change (written (collect r (collect l {}))++[Label.stop j]).Nodup
    rw [collect_names,collect_names]
    exact sorted

theorem occurs (t : Aux) (x : Site (NativeColdDirectory.erase t.tree)) : label (t.key x)∈labels t := by
  induction t with
  | tip k => exact List.mem_singleton_self _
  | fork i l r il ir => cases x with
    | left x => exact List.mem_append_left _ (il x)
    | right y => exact List.mem_append_right _ (ir y)

theorem injective (t : Aux) (unique_ : (labels t).Nodup) : Function.Injective (fun x => label (t.key x)) := by
  induction t with
  | tip k => rintro ⟨⟩ ⟨⟩ _;rfl
  | fork i l r il ir =>
    obtain ⟨ld,rd,dis⟩ := List.nodup_append.mp unique_
    intro x y eq
    cases x with
    | left x => cases y with
      | left y => exact congrArg Site.left (il ld eq)
      | right y => exact (dis _ (occurs l x) _ (occurs r y) eq).elim
    | right x => cases y with
      | left y => exact (dis _ (occurs l y) _ (occurs r x) eq.symm).elim
      | right y => exact congrArg Site.right (ir rd eq)

end UndirectedSSSP.NativeCappedAuxNames
