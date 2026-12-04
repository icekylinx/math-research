import NativeSplitBank

/-! The exact partition made by the addresses at which cuts have been
requested. An interior block cut creates two upper boundaries and one
local boundary. These predicates are logical descriptions of the stored
registers and do not run during updates or queries. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitScopes

open NativeSplitBlocks (Index Block Slot inner outer block slot embed last)
open NativeSplitBase (origin)

def Same (cuts : Fin n → Prop) (x y : Fin n) := ∀c,cuts c → (c.val≤x.val ↔ c.val≤y.val)
def Span (cuts : Fin n → Prop) (a z : Fin n) := ∀x,Same cuts a x ↔ a.val≤x.val ∧ x.val≤z.val
def insert (cuts : Fin n → Prop) (i j : Fin n) := j=i ∨ cuts j

theorem self (cuts : Fin n → Prop) (i : Fin n) : Same cuts i i := fun _ _ => Iff.rfl
theorem reverse {cuts : Fin n → Prop} {i j : Fin n} (rel : Same cuts i j) : Same cuts j i := fun x h => (rel x h).symm
theorem compose {cuts : Fin n → Prop} {i j k : Fin n} (l : Same cuts i j) (r : Same cuts j k) :
    Same cuts i k := fun x h => (l x h).trans (r x h)

theorem added {cuts : Fin n → Prop} {i x y : Fin n} :
    Same (insert cuts i) x y ↔ Same cuts x y ∧ (i.val≤x.val ↔ i.val≤y.val) := by
  refine ⟨fun s => ⟨fun j used => s j (.inr used),s i (.inl rfl)⟩,?_⟩
  rintro ⟨s,edge⟩ j (eq|old)
  · exact eq ▸ edge
  · exact s j old

def fragment (cuts : Index h → Prop) (b : Block h) (j : Slot h) := 0<j.val ∧ cuts (embed b j)
def broken (cuts : Index h → Prop) (b : Block h) := ∃j,fragment cuts b j
def upper (cuts : Index h → Prop) (j : Block h) := ∃c,cuts c ∧
  (block c=j ∨ (0<(slot c).val ∧ (block c).val+1=j.val))

theorem embed_lt (b d : Block h) (i j : Slot h) :
    (embed b i).val<(embed d j).val ↔ b.val<d.val ∨ (b=d ∧ i.val<j.val) := by
  have bounded (a t : Block h) (smaller : a.val<t.val) (x y : Slot h) :
      (embed a x).val<(embed t y).val := by
    have major := Nat.mul_le_mul_right (2^(inner h)) smaller
    rw [Nat.succ_mul] at major
    change a.val*2^(inner h)+x.val<t.val*2^(inner h)+y.val
    have := x.isLt
    omega
  rcases lt_trichotomy b.val d.val with lt|eq|gt
  · exact ⟨fun _ => .inl lt,fun _ => bounded b d lt i j⟩
  · have together : b=d := Fin.ext eq
    subst d
    change b.val*2^(inner h)+i.val<b.val*2^(inner h)+j.val ↔ _
    simp
  · have rev := bounded d b gt j i
    have diff : b≠d := fun eq => (ne_of_gt gt) (congrArg Fin.val eq)
    simp [not_lt_of_ge rev.le,not_lt_of_ge gt.le,diff]

theorem embed_le (b d : Block h) (i j : Slot h) :
    (embed b i).val≤(embed d j).val ↔ b.val<d.val ∨ (b=d ∧ i.val≤j.val) := by
  rw [←not_lt,embed_lt]
  rcases lt_trichotomy b.val d.val with lt|eq|gt
  · have neq : d≠b := fun eq => lt.ne (congrArg Fin.val eq.symm)
    simp [lt,lt.asymm,neq]
  · have together : b=d := Fin.ext eq
    subst d;simp
  · have neq : b≠d := fun eq => gt.ne (congrArg Fin.val eq.symm)
    simp [gt,gt.asymm,neq]

theorem order (x y : Index h) : x.val≤y.val ↔
    (block x).val<(block y).val ∨ (block x=block y ∧ (slot x).val≤(slot y).val) := by
  simpa only [NativeSplitBlocks.embed_parts] using embed_le (block x) (block y) (slot x) (slot y)

theorem restricted {cuts : Index h → Prop} {b : Block h} {x y : Slot h} :
    Same cuts (embed b x) (embed b y) ↔ Same (fragment cuts b) x y := by
  constructor
  · intro global c held
    have e := global (embed b c) held.2
    simpa only [embed_le,lt_irrefl,false_or,true_and] using e
  · intro sub c exists_
    rw [order c (embed b x),order c (embed b y)]
    simp only [NativeSplitBlocks.block_embed,NativeSplitBlocks.slot_embed]
    by_cases same : block c=b
    · have candidate : cuts (embed b (slot c)) := by simpa [←same] using exists_
      by_cases zero : (slot c).val=0
      · simp [same,zero]
      · simpa [same] using sub (slot c) ⟨Nat.pos_of_ne_zero zero,candidate⟩
    · simp [same]

theorem interval (s : Span cuts a z) : a.val≤z.val ∧ Same cuts a z := by
  have edge := ((s a).mp (self cuts a)).2
  exact ⟨edge,(s z).mpr ⟨edge,le_rfl⟩⟩

theorem one {cuts : Index h → Prop} {a z : Index h} (s : Span cuts a z) (equal : block a=block z) :
    Span (fragment cuts (block a)) (slot a) (slot z) := by
  intro x
  rw [←restricted,NativeSplitBlocks.embed_parts,s]
  rw [order a _,order _ z]
  simp [NativeSplitBlocks.block_embed,NativeSplitBlocks.slot_embed,equal]

theorem left {cuts : Index h → Prop} {a z : Index h} (s : Span cuts a z) (across : (block a).val<(block z).val) :
    Span (fragment cuts (block a)) (slot a) (last (inner h)) := by
  intro x
  rw [←restricted,NativeSplitBlocks.embed_parts,s]
  rw [order a _,order _ z]
  have bound : x.val≤(last (inner h)).val := by change x.val≤2^(inner h)-1;have := x.isLt;omega
  simp [NativeSplitBlocks.block_embed,NativeSplitBlocks.slot_embed,across,bound]

theorem right {cuts : Index h → Prop} {a z : Index h} (s : Span cuts a z) (across : (block a).val<(block z).val) :
    Span (fragment cuts (block z)) (origin (inner h)) (slot z) := by
  let head := embed (block z) (origin (inner h))
  have at_ : Same cuts a head := (s head).mpr (by
    rw [order a head,order head z]
    simp [head,origin,across])
  intro x
  rw [←restricted]
  change Same cuts head (embed (block z) x) ↔ _
  have go : Same cuts head (embed (block z) x) ↔ Same cuts a (embed (block z) x) :=
    ⟨compose at_,compose (reverse at_)⟩
  rw [go,s,order a _,order _ z]
  simp [origin,across]

end UndirectedSSSP.NativeSplitScopes
