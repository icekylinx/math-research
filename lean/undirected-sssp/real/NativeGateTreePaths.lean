import NativeTreeGates
import ReferenceOwnerRadii

/-! The route relation read by the two gate passes is exactly connectivity
of the numbered selected tree at a cutoff. An actual two-pass Prim tree
supplies both the named binary representation and its membership proofs. -/
noncomputable section
namespace UndirectedSSSP.NativeGateTreePaths

open NativeTreeGates (Port between rootPath)
open MSTTreeBuilder (Named Good Rooted)
open TruncatedPrim (Graph Dart tail head Connected)
open Bottleneck (Path)
variable {n m : Nat} {W D : Type*}

def root : (t : Named n m) → Port t
  | .vertex v => .vertex v
  | .join l _ _ => .left (root l)

theorem root_site (t : Named n m) : (root t).site=t.root := by
  induction t with
  | vertex => rfl
  | join _ _ _ il _ => exact il

variable (price : Fin m → D) (allow : D → Prop)

private theorem self (t : Named n m) (x : Port t) : between price allow x x := by
  induction x with
  | vertex => trivial
  | left _ ih => exact ih
  | right _ ih => exact ih

private theorem reverse {t : Named n m} (x y : Port t) (h : between price allow x y) : between price allow y x := by
  induction t with
  | vertex v => cases x; cases y; trivial
  | join l d r il ir =>
    cases x <;> cases y
    · exact il _ _ h
    · exact ⟨h.2.2,h.2.1,h.1⟩
    · exact ⟨h.2.2,h.2.1,h.1⟩
    · exact ir _ _ h

private theorem root_here (t : Named n m) : rootPath price allow (root t) := by
  induction t with
  | vertex => trivial
  | join _ _ _ il _ => exact il

private theorem from_root {t : Named n m} (x : Port t) : between price allow (root t) x ↔ rootPath price allow x := by
  induction x with
  | vertex => rfl
  | left _ ih => exact ih
  | @right l r d y ih =>
    change rootPath price allow (root l) ∧ allow (price d.1) ∧ rootPath price allow y ↔ _
    exact and_iff_right (root_here price allow l)

private theorem same_root {t : Named n m} (x y : Port t) (link : between price allow x y)
    (near : rootPath price allow x) : rootPath price allow y := by
  induction t with
  | vertex v => cases y; trivial
  | join l d r il ir =>
    cases x <;> cases y
    · exact il _ _ link near
    · exact link.2
    · exact link.2.2
    · exact ⟨near.1,ir _ _ link near.2⟩

private theorem through {t : Named n m} (x y : Port t) (a : rootPath price allow x) (b : rootPath price allow y) :
    between price allow x y := by
  induction t with
  | vertex v => cases x; cases y; trivial
  | join l d r il ir =>
    cases x <;> cases y
    · exact il _ _ a b
    · exact ⟨a,b⟩
    · exact ⟨a.2,a.1,b⟩
    · exact ir _ _ a.2 b.2

private theorem trans {t : Named n m} (x y z : Port t) (a : between price allow x y) (b : between price allow y z) :
    between price allow x z := by
  induction t with
  | vertex v => cases x; cases z; trivial
  | join l d r il ir =>
    cases x <;> cases y <;> cases z
    · exact il _ _ _ a b
    · exact ⟨same_root price allow _ _ (reverse price allow _ _ a) b.1,b.2⟩
    · exact through price allow (t:=l) _ _ a.1 b.2.2
    · exact ⟨a.1,a.2.1,same_root price allow _ _ b a.2.2⟩
    · exact ⟨a.1,a.2.1,same_root price allow _ _ b a.2.2⟩
    · exact through price allow (t:=r) _ _ a.1 b.2.2
    · exact ⟨same_root price allow _ _ (reverse price allow _ _ a) b.1,b.2⟩
    · exact ir _ _ _ a b

theorem in_tree {t : Named n m} (a : Port t) : a.site∈t.sites := by
  induction a with
  | vertex => simp [Port.site,Named.sites]
  | left _ ih => exact Finset.mem_union_left _ ih
  | right _ ih => exact Finset.mem_union_right _ ih

theorem port_of {t : Named n m} {x : Fin n} (inT : x∈t.sites) : ∃ a : Port t,a.site=x := by
  induction t with
  | vertex v => exact ⟨.vertex v,(Finset.mem_singleton.mp inT).symm⟩
  | join l d r il ir =>
    rcases Finset.mem_union.mp inT with a | b
    · obtain ⟨p,atP⟩ := il a; exact ⟨.left p,atP⟩
    · obtain ⟨p,atP⟩ := ir b; exact ⟨.right p,atP⟩

variable {g : Graph n m W} {selected : List (Fin m)}
theorem unique {t : Named n m} (good : Good g selected t) : Function.Injective (@Port.site n m t) := by
  induction good with
  | vertex => intro x y _; cases x; cases y; rfl
  | join gl gr id kept l r distinct il ir =>
    intro x y eq
    cases x <;> cases y
    · exact congrArg Port.left (il eq)
    · rename_i a b
      change a.site=b.site at eq
      exact False.elim (Finset.disjoint_left.mp distinct (in_tree a) (eq.symm ▸ in_tree b))
    · rename_i a b
      change a.site=b.site at eq
      exact False.elim (Finset.disjoint_left.mp distinct (in_tree b) (eq ▸ in_tree a))
    · exact congrArg Port.right (ir eq)

def Step (g : Graph n m W) (ids : List (Fin m)) (x y : Fin n) : Prop :=
  ∃ d : Dart m,d.1∈ids ∧ allow (price d.1) ∧ tail g d=x ∧ head g d=y

private theorem flip {ids : List (Fin m)} {x y : Fin n} (e : Step price allow g ids x y) : Step price allow g ids y x := by
  obtain ⟨⟨i,d⟩,inTree,w,h,k⟩ := e
  exact ⟨(i,!d),inTree,w,by cases d <;> exact k,by cases d <;> exact h⟩

private theorem physical {t : Named n m} (good : Good g selected t) (x y : Port t) (h : between price allow x y) :
    Path (Step price allow g t.ids) x.site y.site := by
  induction good with
  | vertex => cases x; cases y; exact .nil _
  | @join l r gl gr d kept a b distinct il ir =>
    have fromLeft {x y : Fin n} (route : Path (Step price allow g l.ids) x y) :
        Path (Step price allow g (Named.join l d r).ids) x y := by
      apply route.mono
      rintro u v ⟨f,mem,ok,atU,atV⟩
      exact ⟨f,List.mem_cons_of_mem _ (List.mem_append_left _ mem),ok,atU,atV⟩
    have fromRight {x y : Fin n} (route : Path (Step price allow g r.ids) x y) :
        Path (Step price allow g (Named.join l d r).ids) x y := by
      apply route.mono
      rintro u v ⟨f,mem,ok,atU,atV⟩
      exact ⟨f,List.mem_cons_of_mem _ (List.mem_append_right _ mem),ok,atU,atV⟩
    have cross (u : Port l) (v : Port r) (aT : rootPath price allow u) (w : allow (price d.1)) (aH : rootPath price allow v) :
        Path (Step price allow g (Named.join l d r).ids) u.site v.site := by
      have one := fromLeft (il u (root l) (reverse price allow _ _ ((from_root price allow _).mpr aT)))
      have two := fromRight (ir (root r) v ((from_root price allow _).mpr aH))
      exact one.append (.cons ⟨d,List.mem_cons_self,w,a.trans (root_site l).symm,b.trans (root_site r).symm⟩ two)
    cases x <;> cases y
    · exact fromLeft (il _ _ h)
    · exact cross _ _ h.1 h.2.1 h.2.2
    · exact Kruskal.reverse_path (fun e => flip price allow e) (cross _ _ h.2.2 h.2.1 h.1)
    · exact fromRight (ir _ _ h)

private theorem named {t : Named n m} (good : Good g selected t) (d : Dart m) (mem : d.1∈t.ids) (ok : allow (price d.1)) :
    ∃ x y : Port t, x.site=tail g d ∧ y.site=head g d ∧ between price allow x y := by
  induction good with
  | vertex => contradiction
  | @join l r gl gr e kept a b distinct il ir =>
    rcases List.mem_cons.mp mem with same | part
    · have direct : between price allow (Port.left (d:=e) (root l)) (Port.right (root r)) :=
        ⟨root_here price allow _,same ▸ ok,root_here price allow _⟩
      obtain ⟨i,x⟩ := d
      obtain ⟨j,y⟩ := e
      obtain rfl := same
      cases x <;> cases y
      · exact ⟨.left (root l),.right (root r),(root_site l).trans a.symm,(root_site r).trans b.symm,direct⟩
      · exact ⟨.right (root r),.left (root l),(root_site r).trans b.symm,(root_site l).trans a.symm,reverse price allow _ _ direct⟩
      · exact ⟨.right (root r),.left (root l),(root_site r).trans b.symm,(root_site l).trans a.symm,reverse price allow _ _ direct⟩
      · exact ⟨.left (root l),.right (root r),(root_site l).trans a.symm,(root_site r).trans b.symm,direct⟩
    · rcases List.mem_append.mp part with left | right
      · obtain ⟨x,y,h,k,s⟩ := il left
        exact ⟨.left x,.left y,h,k,s⟩
      · obtain ⟨x,y,h,k,s⟩ := ir right
        exact ⟨.right x,.right y,h,k,s⟩

theorem exact_path {t : Named n m} (good : Good g selected t) (x y : Port t) :
    between price allow x y ↔ Path (Step price allow g t.ids) x.site y.site := by
  refine ⟨physical price allow good x y,?_⟩
  intro path
  have follow {u v : Fin n} (walk : Path (Step price allow g t.ids) u v) :
      ∀ a b : Port t,a.site=u → b.site=v → between price allow a b := by
    induction walk with
    | nil =>
      intro a b l r
      obtain rfl := unique good (l.trans r.symm)
      exact self price allow _ _
    | cons edge _ ih =>
      intro a b l r
      obtain ⟨d,inside,ok,atA,atM⟩ := edge
      obtain ⟨e,f,h,k,go⟩ := named price allow good d inside ok
      obtain rfl := unique good (l.trans (atA.symm.trans h.symm))
      exact trans price allow _ _ _ go (ih f b (k.trans atM) r)
  exact follow path x y rfl rfl

end UndirectedSSSP.NativeGateTreePaths
