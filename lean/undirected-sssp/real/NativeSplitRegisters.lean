import NativeSplitPieces

/-! Handled decreases and attained minima for split--findmin. Each leaf
points to a piece and each active piece points to its current interval.
A decrease follows these two registers and compares just their old winners
with the updated leaf. This also supports unopened virtual leaves at infinity. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitRegisters

abbrev Price := WithTop ℝ

def put (v : Vector X n) (i : Fin n) (x : X) := v.set i.val x i.isLt

@[simp] theorem at_put (v : Vector X n) (i j : Fin n) (x : X) :
    (put v i x).get j=if i=j then x else v.get j := by
  change (v.set i.val x i.isLt)[j.val]=_
  simp only [Vector.getElem_set,Fin.val_inj]
  rfl

structure State (n : Nat) where
  price : Vector Price n
  member : Vector (Fin n) n
  interval : Vector (Fin n) n
  pieceMin : Vector (Fin n) n
  intervalMin : Vector (Fin n) n

def State.group (s : State n) (i : Fin n) := s.interval.get (s.member.get i)

/-- Winner registers store physical leaf handles. Querying a virtual-only
group returns infinity, with no fabricated finite offer. -/
def lookup (s : State n) (i : Fin n) : Fin n × Price :=
  let win := s.intervalMin.get (s.group i)
  (win,s.price.get win)

def Correct (values : Vector Price n) (group : Fin n → Fin n) (winners : Vector (Fin n) n) : Prop :=
  ∀ i,group (winners.get (group i))=group i ∧ values.get (winners.get (group i))≤values.get i

def Ready (s : State n) :=
  Correct s.price s.member.get s.pieceMin ∧ Correct s.price s.group s.intervalMin

theorem minimum (s : State n) (ready : Ready s) (i : Fin n) :
    let got := lookup s i
    s.group got.1=s.group i ∧ s.price.get got.1=got.2 ∧
      (∀ j,s.group j=s.group i → got.2≤s.price.get j) := by
  refine ⟨(ready.2 i).1,rfl,?_⟩
  intro j same
  change s.price.get (s.intervalMin.get (s.group i))≤_
  rw [←same]
  exact (ready.2 j).2

def refresh (value : Vector Price n) (wins : Vector (Fin n) n) (group i : Fin n) :=
  let prev := wins.get group
  if value.get i ≤ value.get prev then put wins group i else wins

def decrease (s : State n) (i : Fin n) (candidate : ℝ) : State n :=
  let price := put s.price i (min (s.price.get i) (candidate:Price))
  {s with
    price := price
    pieceMin := refresh price s.pieceMin (s.member.get i) i
    intervalMin := refresh price s.intervalMin (s.group i) i}

private theorem adjusted (value : Vector Price n) (wins : Vector (Fin n) n) (group : Fin n → Fin n)
    (good : Correct value group wins) (i : Fin n) (candidate : ℝ) :
    let value' := put value i (min (value.get i) (candidate:Price))
    Correct value' group (refresh value' wins (group i) i) := by
  let fresh := min (value.get i) (candidate:Price)
  let value' := put value i fresh
  have reduced (x : Fin n) : value'.get x≤value.get x := by
    by_cases eq : i=x
    · subst x;simp [value',fresh]
    · simp [value',eq]
  change Correct value' group (refresh value' wins (group i) i)
  intro x
  by_cases same : group x=group i
  · let old := wins.get (group i)
    have oldIn : group old=group x := (good i).1.trans same.symm
    have lower := (good x).2
    rw [same] at lower
    change value.get old≤value.get x at lower
    change group ((refresh value' wins (group i) i).get (group x))=group x ∧
      value'.get ((refresh value' wins (group i) i).get (group x))≤value'.get x
    rw [same]
    by_cases low : value'.get i≤value'.get old
    · simp only [refresh,show value'.get i≤value'.get (wins.get (group i)) from low,↓reduceIte,at_put]
      refine ⟨trivial,?_⟩
      by_cases hx : i=x
      · rw [hx]
      · have untouched : value'.get x=value.get x := by simp [value',hx]
        exact low.trans ((reduced old).trans (untouched ▸ lower))
    · simp only [refresh,show ¬value'.get i≤value'.get (wins.get (group i)) from low,↓reduceIte]
      refine ⟨(good i).1,?_⟩
      by_cases hx : i=x
      · subst x;exact (le_of_not_ge low)
      · have untouched : value'.get x=value.get x := by simp [value',hx]
        exact (reduced old).trans (untouched ▸ lower)
  · have different : group i≠group x := Ne.symm same
    have hx : i≠x := fun h => same (congrArg group h.symm)
    have untouched : value'.get x=value.get x := by simp [value',hx]
    have retain : (refresh value' wins (group i) i).get (group x)=wins.get (group x) := by
      by_cases low : value'.get i≤value'.get (wins.get (group i)) <;> simp [refresh,low,different]
    change group ((refresh value' wins (group i) i).get (group x))=group x ∧
      value'.get ((refresh value' wins (group i) i).get (group x))≤value'.get x
    rw [retain,untouched]
    exact ⟨(good x).1,(reduced _).trans (good x).2⟩

/-- The physical update touches just its raw price, one piece winner and
one interval winner. No path of logarithmic length is traversed. -/
theorem decreased (s : State n) (ready : Ready s) (i : Fin n) (candidate : ℝ) :
    let out := decrease s i candidate
    Ready out ∧ out.price.get i=min (s.price.get i) (candidate:Price) ∧
      (∀ j,j≠i → out.price.get j=s.price.get j) ∧ out.member=s.member ∧ out.interval=s.interval := by
  exact ⟨⟨adjusted s.price s.pieceMin s.member.get ready.1 i candidate,
    adjusted s.price s.intervalMin s.group ready.2 i candidate⟩,
    by simp [decrease],fun j h => by simp [decrease,Ne.symm h],rfl,rfl⟩

end UndirectedSSSP.NativeSplitRegisters
