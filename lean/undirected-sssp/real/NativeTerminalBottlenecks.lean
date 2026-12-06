import NativeMergeHierarchy
import Mathlib.Data.Finset.Max

/-! Distinct bottleneck names between terminals. Adding a terminal to a
nonempty set introduces at most its distance to its closest old terminal:
all larger bottlenecks already occur between old terminals. The weights
can include a secondary integer edge ID to distinguish physical ties. -/
noncomputable section
namespace UndirectedSSSP.NativeTerminalBottlenecks
variable {V W : Type*} [DecidableEq V] [LinearOrder W]
structure Metric (V W : Type*) [LinearOrder W] where
  zero : W
  value : V → V → W
  self : ∀a,value a a=zero
  symm : ∀a b,value a b=value b a
  strong : ∀a b c,value a c≤max (value a b) (value b c)

variable (d : Metric V W)

omit [DecidableEq V] in
theorem transfer {x a b : V} (cheaper : d.value x a<d.value x b) : d.value a b=d.value x b := by
  apply le_antisymm
  · exact (d.strong a x b).trans_eq (by rw [d.symm a x,max_eq_right cheaper.le])
  · exact (le_max_iff.mp (d.strong x a b)).resolve_left cheaper.not_ge

def names (S : Finset V) : Finset W :=
  (S.biUnion (fun x => S.image (d.value x))).erase d.zero

omit [DecidableEq V] in
theorem member (S : Finset V) (p : W) : p∈names d S ↔ p≠d.zero ∧ ∃x∈S,∃y∈S,d.value x y=p := by
  simp only [names,Finset.mem_erase,Finset.mem_biUnion,Finset.mem_image]

theorem new_name {S : Finset V} (z : V) (nonempty : S.Nonempty) :
    ∃a∈S,names d (insert z S)⊆insert (d.value z a) (names d S) := by
  obtain ⟨a,atA,near⟩ := Finset.exists_min_image S (d.value z) nonempty
  have ext (b : V) (atB : b∈S) (nz : d.value z b≠d.zero) :
      d.value z b∈insert (d.value z a) (names d S) := by
    rcases (near _ atB).lt_or_eq with lt|eq
    · exact Finset.mem_insert_of_mem ((member d S _).mpr ⟨nz,a,atA,b,atB,transfer d lt⟩)
    · exact Finset.mem_insert.mpr (.inl eq.symm)
  refine ⟨a,atA,?_⟩
  intro p hp
  obtain ⟨nz,x,hx,y,hy,rfl⟩ := (member d (insert z S) p).mp hp
  rcases Finset.mem_insert.mp hx with rfl|ox
  · rcases Finset.mem_insert.mp hy with rfl|oy
    · exact (nz (d.self _)).elim
    · exact ext y oy nz
  · rcases Finset.mem_insert.mp hy with rfl|oy
    · rw [d.symm x y] at nz ⊢
      exact ext x ox nz
    · exact Finset.mem_insert_of_mem ((member d S _).mpr ⟨nz,x,ox,y,oy,rfl⟩)

theorem count (S : Finset V) : (names d S).card≤S.card-1 := by
  induction S using Finset.induction_on with
  | empty => simp [names]
  | @insert z S fresh ih =>
    by_cases empty : S=∅
    · subst S
      simp [names,d.self]
    · obtain ⟨a,_,sub⟩ := new_name d z (Finset.nonempty_iff_ne_empty.mpr empty)
      have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
      rw [Finset.card_insert_of_notMem fresh]
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      omega

/-- A finite threshold bank induces a proof-only bottleneck metric.
The physical algorithm need only emit the named maximizer of its own
tree arm; this witness supplies the cardinality argument. -/
def minimum (keys : Finset W) (reach : W → V → V → Prop) [∀w x y,Decidable (reach w x y)]
    (connected : ∀x y,∃w∈keys,reach w x y) (x y : V) : W :=
  (keys.filter (fun w => reach w x y)).min' (by
    obtain ⟨w,member,yes⟩ := connected x y
    exact ⟨w,Finset.mem_filter.mpr ⟨member,yes⟩⟩)

omit [DecidableEq V] in
theorem minimum_data (keys : Finset W) (reach : W → V → V → Prop) [∀w x y,Decidable (reach w x y)]
    (connected : ∀x y,∃w∈keys,reach w x y) (x y : V) :
    let p := minimum keys reach connected x y
    p∈keys ∧ reach p x y ∧ ∀w∈keys,reach w x y → p≤w := by
  let set := keys.filter (fun w => reach w x y)
  have nonempty : set.Nonempty := by
    obtain ⟨w,h,hit⟩ := connected x y
    exact ⟨_,Finset.mem_filter.mpr ⟨h,hit⟩⟩
  have best := Finset.mem_filter.mp (Finset.min'_mem set nonempty)
  exact ⟨best.1,best.2,fun w h hit => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨h,hit⟩)⟩

def from_thresholds (keys : Finset W) (z : W) (atZ : z∈keys) (lower : ∀w∈keys,z≤w)
    (edge : W → V → V → Prop) (refl : ∀w x,edge w x x) (reverse : ∀w a b,edge w a b → edge w b a)
    (append : ∀w a b c,edge w a b → edge w b c → edge w a c) (mono : ∀w q,w≤q → ∀a b,edge w a b → edge q a b)
    (connected : ∀x y,∃w∈keys,edge w x y) : Metric V W := by
  classical
  let f := minimum keys edge connected
  have law := minimum_data keys edge connected
  refine ⟨z,f,?_,?_,?_⟩
  · intro a
    exact le_antisymm ((law a a).2.2 z atZ (refl z a)) (lower _ (law a a).1)
  · intro a b
    exact le_antisymm ((law a b).2.2 _ (law b a).1 (reverse _ _ _ (law b a).2.1))
      ((law b a).2.2 _ (law a b).1 (reverse _ _ _ (law a b).2.1))
  · intro a b c
    let cap := max (f a b) (f b c)
    have present : cap∈keys := by
      change max (f a b) (f b c)∈keys
      rcases le_total (f a b) (f b c) with l|r
      · rw [max_eq_right l]; exact (law b c).1
      · rw [max_eq_left r]; exact (law a b).1
    exact (law a c).2.2 _ present (append cap a b c (mono _ _ (le_max_left _ _) _ _ (law a b).2.1)
      (mono _ _ (le_max_right _ _) _ _ (law b c).2.1))

end UndirectedSSSP.NativeTerminalBottlenecks
