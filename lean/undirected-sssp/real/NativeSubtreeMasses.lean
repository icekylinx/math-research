import NativeCertificateBounds
import NativeMergePointers

/-! One postorder computes every actual subtree charge and its
original preorder address. Later groups read an array slot; they do not
resum the containing tree or reconstruct its physical certificate. -/
noncomputable section
namespace UndirectedSSSP.NativeSubtreeMasses
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
variable {n : Nat} {I W : Type*}
set_option maxHeartbeats 2400000

def size : Tree n I W→Nat
  | .leaf _ => 1
  | .join l _ r => 1+size l+size r

def number : {t : Tree n I W}→Node t→Nat
  | _,.root => 0
  | _,.left u => 1+number u
  | .join l _ _,.right u => 1+size l+number u

theorem positive (t : Tree n I W) : 0<size t := by cases t <;> simp [size]

theorem below {t : Tree n I W} (u : Node t) : number u<size t := by
  induction u with
  | root => exact positive _
  | left u ih => simp only [number,size];omega
  | right u ih => simp only [number,size];omega

theorem injective (t : Tree n I W) : Function.Injective (number (t:=t)) := by
  induction t with
  | leaf => intro a b _;cases a;cases b;rfl
  | join l e r il ir =>
    intro a b eq
    cases a with
    | root => cases b <;> simp_all [number] <;> omega
    | left a =>
      cases b with
      | root => simp [number] at eq
      | left b => exact congrArg Node.left (il (by simpa only [number,Nat.add_left_cancel_iff] using eq))
      | right b => have bound := below a;simp only [number] at eq;omega
    | right a =>
      cases b with
      | root => simp [number] at eq
      | left b => have bound := below b;simp only [number] at eq;omega
      | right b => exact congrArg Node.right (ir (by simpa only [number,Nat.add_left_cancel_iff] using eq))

structure Pass where
  next : Nat
  mass : ℝ
  rows : List (Nat × ℝ)

def run (fee : Link n I W→ℝ) : Tree n I W→Nat→List (Nat × ℝ)→Pass
  | .leaf _,base,tail => ⟨base+1,0,(base,0)::tail⟩
  | .join l e r,base,tail =>
    let left := run fee l (base+1) tail
    let right := run fee r left.next left.rows
    let mass := left.mass+fee e+right.mass
    ⟨right.next,mass,(base,mass)::right.rows⟩

theorem next (fee : Link n I W→ℝ) (t : Tree n I W) (base : Nat) (tail : List (Nat × ℝ)) :
    (run fee t base tail).next=base+size t := by
  induction t generalizing base tail with
  | leaf => rfl
  | join l e r il ir => simp only [run,il,ir,size];omega

theorem mass (fee : Link n I W→ℝ) (t : Tree n I W) (base : Nat) (tail : List (Nat × ℝ)) :
    (run fee t base tail).mass=(t.links.map fee).sum := by
  induction t generalizing base tail with
  | leaf => rfl
  | join l e r il ir =>
    simp only [run,il,ir,Tree.links,List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    ring

theorem writes (fee : Link n I W→ℝ) (t : Tree n I W) (base : Nat) (tail : List (Nat × ℝ)) :
    (run fee t base tail).rows.length=size t+tail.length := by
  induction t generalizing base tail with
  | leaf => simp only [run,size,List.length_cons];omega
  | join l e r il ir => simp only [run,List.length_cons,il,ir,size];omega

theorem rows (fee : Link n I W→ℝ) (t : Tree n I W) (base : Nat) (tail : List (Nat × ℝ)) (key : Nat) (value : ℝ) :
    (key,value)∈(run fee t base tail).rows ↔
      (∃u : Node t,base+number u=key ∧ (u.tree.links.map fee).sum=value) ∨ (key,value)∈tail := by
  induction t generalizing base tail with
  | leaf x =>
    simp only [run,List.mem_cons]
    constructor
    · rintro (eq|old)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .inl ⟨.root,rfl,rfl⟩
      · exact .inr old
    · rintro (⟨u,atU,val⟩|old)
      · cases u
        exact .inl (Prod.ext (by simpa [number] using atU.symm) val.symm)
      · exact .inr old
  | join l e r il ir =>
    simp only [run,List.mem_cons]
    rw [ir,il,next,mass,mass]
    constructor
    · rintro (eq|⟨u,atU,value⟩|⟨u,atU,value⟩|old)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        refine .inl ⟨.root,rfl,?_⟩
        simp only [Node.tree,Tree.links,List.map_cons,List.map_append,List.sum_cons,List.sum_append]
        ring
      · exact .inl ⟨.right u,by simp only [number];omega,value⟩
      · exact .inl ⟨.left u,by simp only [number];omega,value⟩
      · exact .inr old
    · rintro (⟨u,atU,value⟩|old)
      · cases u with
        | root =>
          refine .inl (Prod.ext (by simpa [number] using atU.symm) ?_)
          simp only [Node.tree,Tree.links,List.map_cons,List.map_append,List.sum_cons,List.sum_append] at value
          linarith only [value]
        | left u => exact .inr (.inr (.inl ⟨u,by simp only [number] at atU;omega,value⟩))
        | right u => exact .inr (.inl ⟨u,by simp only [number] at atU;omega,value⟩)
      · exact .inr (.inr (.inr old))

def encode (total : Nat) (row : Nat × ℝ) : Option (Fin total × ℝ) :=
  if bound : row.1<total then some (⟨row.1,bound⟩,row.2) else none

def table (fee : Link n I W→ℝ) (t : Tree n I W) :=
  let raw := run fee t 0 []
  NativeMergePointers.scatter (raw.rows.filterMap (encode raw.next))

theorem read (fee : Link n I W→ℝ) (t : Tree n I W) (u : Node t) :
    let atU : Fin (run fee t 0 []).next := ⟨number u,by rw [next];simpa using below u⟩
    (table fee t).get atU=some (u.tree.links.map fee).sum := by
  intro atU
  let amount := (u.tree.links.map fee).sum
  have inside : (number u,amount)∈(run fee t 0 []).rows := (rows fee t 0 [] _ _).mpr (.inl ⟨u,by simp,rfl⟩)
  have present : (atU,amount)∈(run fee t 0 []).rows.filterMap (encode (run fee t 0 []).next) :=
    List.mem_filterMap.mpr ⟨(number u,amount),inside,by
      have bound : number u < (run fee t 0 []).next := atU.isLt
      rw [encode, dite_eq_left bound]⟩
  apply NativeMergePointers.scatter_read _ atU amount present
  intro other found
  obtain ⟨row,emitted,same⟩ := List.mem_filterMap.mp found
  have eq : row=(number u,other) := by
    unfold encode at same
    split at same
    · have hit := Option.some.inj same
      exact Prod.ext (congrArg (fun z : Fin (run fee t 0 []).next × ℝ => z.1.val) hit)
        (congrArg (fun z : Fin (run fee t 0 []).next × ℝ => z.2) hit)
    · contradiction
  subst row
  obtain ⟨v,key,value⟩ := ((rows fee t 0 [] _ _).mp emitted).resolve_right (by simp)
  have equal : v=u := injective t (by simpa using key)
  exact value.symm.trans (congrArg (fun z : Node t => (z.tree.links.map fee).sum) equal)

end UndirectedSSSP.NativeSubtreeMasses
