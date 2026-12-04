import NativePhysicalReserveTree
import NativeMergePointers
import AffordablePlacement

/-! Direct physical reserve slots, built by one postorder and one scatter.
Every slot belongs to an original subtree. Its radius pays real routes
from named leaves to the first named leaf; twice the radius pays every
pair of genuinely named leaves of that same subtree. -/

noncomputable section
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativePhysicalReserveTable
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeCappedForest (ClockTree)
open NativeClockBlueprint (size)
open NativePhysicalReserveTree (Cell data run)
open AffordablePlacement (Container)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

def subtree : {t : ClockTree}→Container t→ClockTree
  | t,.here => t
  | _,.left c => subtree c
  | _,.right c => subtree c

def embed : {t : ClockTree}→(c : Container t)→Site (subtree c)→Site t
  | _,.here,x => x
  | _,.left c,x => .left (embed c x)
  | _,.right c,x => .right (embed c x)

def number : {t : ClockTree}→Container t→Nat
  | _,.here => 0
  | _,.left c => 1+number c
  | .join l _ _,.right c => 1+size l+number c

theorem positive (t : ClockTree) : 0<size t := by cases t <;> simp [size]

theorem below {t : ClockTree} (c : Container t) : number c<size t := by
  induction c with
  | here => exact positive _
  | left c ih => simp only [number,size];omega
  | right c ih => simp only [number,size];omega

theorem injective (t : ClockTree) : Function.Injective (number (t:=t)) := by
  induction t with
  | vertex => intro a b _;cases a;cases b;rfl
  | join l w r il ir =>
    intro a b eq
    cases a with
    | here => cases b <;> simp_all [number] <;> omega
    | left a =>
      cases b with
      | here => simp [number] at eq
      | left b => exact congrArg Container.left (il (by simpa only [number,Nat.add_left_cancel_iff] using eq))
      | right b => have bound := below a;simp only [number] at eq;omega
    | right a =>
      cases b with
      | here => simp [number] at eq
      | left b => have bound := below b;simp only [number] at eq;omega
      | right b => exact congrArg Container.right (ir (by simpa only [number,Nat.add_left_cancel_iff] using eq))

variable (roads : ∀a b,Leg G pts a b)

theorem rows (t : ClockTree) (name : Site t→Option A) (base : Nat) (tail : List (Nat×Cell A))
    (key : Nat) (value : Cell A) :
    (key,value)∈(run roads t name base tail).rows ↔
      (∃c : Container t,base+number c=key ∧ data roads (subtree c) (name ∘ embed c)=value) ∨ (key,value)∈tail := by
  induction t generalizing base tail with
  | vertex b =>
    simp only [run,List.mem_cons]
    constructor
    · rintro (eq|old)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .inl ⟨.here,rfl,rfl⟩
      · exact .inr old
    · rintro (⟨c,atC,val⟩|old)
      · cases c
        exact .inl (Prod.ext (by simpa [number] using atC.symm) val.symm)
      · exact .inr old
  | join l w r il ir =>
    have next := (NativePhysicalReserveTree.measured roads l (name ∘ Site.left) (base+1) tail).1
    have vl := (NativePhysicalReserveTree.measured roads l (name ∘ Site.left) (base+1) tail).2.1
    have vr := (NativePhysicalReserveTree.measured roads r (name ∘ Site.right)
      (run roads l (name ∘ Site.left) (base+1) tail).next
      (run roads l (name ∘ Site.left) (base+1) tail).rows).2.1
    simp only [run,List.mem_cons]
    rw [ir,il,vr,vl,next]
    constructor
    · rintro (eq|⟨c,atC,val⟩|⟨c,atC,val⟩|old)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .inl ⟨.here,rfl,rfl⟩
      · exact .inl ⟨.right c,by simp only [number];omega,val⟩
      · exact .inl ⟨.left c,by simp only [number];omega,val⟩
      · exact .inr old
    · rintro (⟨c,atC,val⟩|old)
      · cases c with
        | here => exact .inl (Prod.ext (by simpa [number] using atC.symm) val.symm)
        | left c => exact .inr (.inr (.inl ⟨c,by simp only [number] at atC;omega,val⟩))
        | right c => exact .inr (.inl ⟨c,by simp only [number] at atC;omega,val⟩)
      · exact .inr (.inr (.inr old))

def encode (total : Nat) (row : Nat×Cell A) : Option (Fin total×Cell A) :=
  if bound : row.1<total then some (⟨row.1,bound⟩,row.2) else none

def table (t : ClockTree) (name : Site t→Option A) : Vector (Option (Cell A)) (size t) :=
  NativeMergePointers.scatter ((run roads t name 0 []).rows.filterMap (encode (size t)))

theorem read (t : ClockTree) (name : Site t→Option A) (c : Container t) :
    (table roads t name).get ⟨number c,below c⟩=some (data roads (subtree c) (name ∘ embed c)) := by
  let atC : Fin (size t) := ⟨number c,below c⟩
  let value := data roads (subtree c) (name ∘ embed c)
  have inside : (number c,value)∈(run roads t name 0 []).rows :=
    (rows roads t name 0 [] _ _).mpr (.inl ⟨c,by simp,rfl⟩)
  have present : (atC,value)∈(run roads t name 0 []).rows.filterMap (encode (size t)) :=
    List.mem_filterMap.mpr ⟨(number c,value),inside,by simp [encode,below c,atC]⟩
  apply NativeMergePointers.scatter_read _ atC value present
  intro other found
  obtain ⟨row,emitted,same⟩ := List.mem_filterMap.mp found
  have eq : row=(number c,other) := by
    unfold encode at same
    split at same
    · have hit := Option.some.inj same
      exact Prod.ext (congrArg (fun z : Fin (size t)×Cell A => z.1.val) hit)
        (congrArg (fun z : Fin (size t)×Cell A => z.2) hit)
    · contradiction
  subst row
  obtain ⟨d,key,val⟩ := ((rows roads t name 0 [] _ _).mp emitted).resolve_right (by simp)
  have equal : d=c := injective t (by simpa using key)
  exact val.symm.trans (congrArg (fun u : Container t => data roads (subtree u) (name ∘ embed u)) equal)

def get {n : Nat} (cells : Vector (Option (Cell A)) n) (i : Nat) : Cell A :=
  if bound : i<n then (cells.get ⟨i,bound⟩).getD ⟨none,0⟩ else ⟨none,0⟩

def lookup (t : ClockTree) (name : Site t→Option A) : Nat→Cell A :=
  let cells := table roads t name
  get cells

theorem located (t : ClockTree) (name : Site t→Option A) (c : Container t) :
    lookup roads t name (number c)=data roads (subtree c) (name ∘ embed c) := by
  simp only [lookup,get,dite_eq_left (below c),read,Option.getD_some]

def spare (t : ClockTree) (name : Site t→Option A) (i : Nat) : ℝ≥0 := (lookup roads t name i).radius

def reserve (t : ClockTree) (name : Site t→Option A) (i : Nat) : ℝ := 2*(spare roads t name i:ℝ)

theorem nonnegative (t : ClockTree) (name : Site t→Option A) (i : Nat) :
    0≤reserve roads t name i := mul_nonneg (by norm_num) (NNReal.coe_nonneg _)

theorem reaches (t : ClockTree) (name : Site t→Option A) (c : Container t)
    (x : Site (subtree c)) (a : A) (named : name (embed c x)=some a) :
    ∃b,(lookup roads t name (number c)).first=some b ∧
      ∃path : Leg G pts a b,path.cost≤(spare roads t name (number c):ℝ) := by
  simpa only [spare,located,NativePhysicalReserveTree.Reaches] using
    NativePhysicalReserveTree.reached roads (subtree c) (name ∘ embed c) x a named

theorem pairs (t : ClockTree) (name : Site t→Option A) (c : Container t)
    (x y : Site (subtree c)) (a b : A) (atA : name (embed c x)=some a) (atB : name (embed c y)=some b) :
    ∃path : Leg G pts a b,path.cost≤reserve roads t name (number c) := by
  obtain ⟨z,first,p,paid⟩ := reaches roads t name c x a atA
  obtain ⟨u,second,q,cost⟩ := reaches roads t name c y b atB
  have same : u=z := Option.some.inj (second.symm.trans first)
  subst u
  refine ⟨NativeCertificateTrace.join p q.back,?_⟩
  rw [NativeCertificateTrace.join_cost,NativeCertificateTrace.back_cost,reserve]
  linarith only [paid,cost]

theorem allocated (t : ClockTree) (name : Site t→Option A) :
    (run roads t name 0 []).rows.length=size t := by
  simpa using (NativePhysicalReserveTree.measured roads t name 0 []).2.2

end UndirectedSSSP.NativePhysicalReserveTable
