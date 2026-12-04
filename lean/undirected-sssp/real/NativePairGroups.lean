import NativeIntegerBuckets
import BodyRootVolume

/-! Sparse runs of bounded integer pairs. The code is used only for
constant-size equality comparisons; the two sorting arrays have the two
individual key ranges, never their Cartesian product. -/
noncomputable section
namespace UndirectedSSSP.NativePairGroups
open BodyRootVolume (Run)
variable {A : Type*} {h n : Nat}

def code (p : Fin h × Fin n) := p.1.val*n+p.2.val

theorem code_lt (p q : Fin h × Fin n) (less : p.1<q.1) : code p<code q := by
  have step : p.1.val+1≤q.1.val := less
  have blocks := Nat.mul_le_mul_right n step
  have low := p.2.isLt
  unfold code
  nlinarith

theorem code_injective : Function.Injective (code (h:=h) (n:=n)) := by
  intro p q same
  have first : p.1=q.1 := by
    rcases lt_trichotomy p.1 q.1 with less|equal|more
    · exact ((code_lt p q less).ne same).elim
    · exact equal
    · exact ((code_lt q p more).ne same.symm).elim
  apply Prod.ext first
  apply Fin.ext
  simp only [code] at same
  rw [first] at same
  omega

def ordered (key : A → Fin h × Fin n) (xs : List A) := NativeIntegerBuckets.pair (fun x => (key x).1) (fun x => (key x).2) xs
def groups (key : A → Fin h × Fin n) (xs : List A) := BodyRootVolume.runs (fun x => code (key x)) (ordered key xs)

theorem perm (key : A → Fin h × Fin n) (xs : List A) : (ordered key xs).Perm xs := NativeIntegerBuckets.pair_perm _ _ _

theorem sorted (key : A → Fin h × Fin n) (xs : List A) :
    (ordered key xs).Pairwise (fun x y => code (key x)≤code (key y)) := by
  apply (NativeIntegerBuckets.pair_sorted (fun x => (key x).1) (fun x => (key x).2) xs).imp
  intro x y before
  rcases before with strict|⟨equal,weak⟩
  · exact (code_lt _ _ strict).le
  · unfold code
    rw [equal]
    exact Nat.add_le_add_left weak _

theorem flatten (key : A → Fin h × Fin n) (xs : List A) :
    (groups key xs).flatMap Run.members=ordered key xs := BodyRootVolume.runs_flatten _ _

theorem unique (key : A → Fin h × Fin n) (xs : List A) :
    ((groups key xs).map (fun g => code (key g.first))).Nodup := by
  apply List.pairwise_map.mpr
  exact (BodyRootVolume.run_separation _ _ (sorted key xs)).imp fun less => less.ne

theorem homogeneous (key : A → Fin h × Fin n) (xs : List A) (g : Run A) (seen : g∈groups key xs)
    (x : A) (member : x∈g.members) : key x=key g.first :=
  code_injective (BodyRootVolume.run_homogeneous _ _ seen x member)

theorem contains (key : A → Fin h × Fin n) (xs : List A) (x : A) (present : x∈xs) :
    ∃g∈groups key xs,x∈g.members := by
  apply List.mem_flatMap.mp
  rw [flatten]
  exact (perm key xs).mem_iff.mpr present

theorem member (key : A → Fin h × Fin n) (xs : List A) (g : Run A) (seen : g∈groups key xs)
    (x : A) (present : x∈xs) : x∈g.members ↔ key x=key g.first := by
  constructor
  · exact homogeneous key xs g seen x
  · intro equal
    obtain ⟨d,listed,inside⟩ := contains key xs x present
    have sameKey : key d.first=key g.first := (homogeneous key xs d listed x inside).symm.trans equal
    have same : d=g := List.inj_on_of_nodup_map (unique key xs) listed seen (congrArg code sameKey)
    exact same ▸ inside

theorem origin (key : A → Fin h × Fin n) (xs : List A) (g : Run A) (seen : g∈groups key xs)
    (x : A) (inside : x∈g.members) : x∈xs := by
  apply (perm key xs).mem_iff.mp
  rw [←flatten]
  exact List.mem_flatMap.mpr ⟨g,seen,inside⟩

theorem volume (key : A → Fin h × Fin n) (xs : List A) :
    ((groups key xs).map (fun g => g.members.length)).sum=xs.length := by
  rw [←List.length_flatMap,flatten,(perm key xs).length_eq]

theorem sorting_cells (key : A → Fin h × Fin n) (xs : List A) :
    NativeIntegerBuckets.cells (fun x => (key x).2) xs+
      NativeIntegerBuckets.cells (fun x => (key x).1) (NativeIntegerBuckets.order (fun x => (key x).2) xs)=
      h+n+4*xs.length := NativeIntegerBuckets.pair_cells _ _ _

end UndirectedSSSP.NativePairGroups
