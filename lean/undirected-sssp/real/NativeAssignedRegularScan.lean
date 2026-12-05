import NativeAssignedRegularGeometry
import NativeSoftBodyEulerQueries
import NativeDonorBank

/-! One shared direct-address scan keeps the highest ancestor actually
assigned to each endpoint. Comparisons use the retained numerical entry
word. Ancestor witnesses occur only in proofs; there is no per-endpoint
walk to a root and no per-root dense endpoint array. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularScan
open NativeCappedForest (ClockTree)
open NativeSoftBodyEulerWords (Word name)
open NativeDonorBank (set read_set)
open AffordablePlacement (Container front rear)
open MarkTree (Site)
open OrderedCuts (Location)
variable {t : ClockTree}

theorem nested_self (c : Container t) : c.Nested c := by
  induction c with
  | here => trivial
  | left c ih | right c ih => exact ih

theorem nested_trans {c d e : Container t} (first : c.Nested d) (last : d.Nested e) : c.Nested e := by
  induction e with
  | here => cases c <;> trivial
  | left e ih => cases d <;> cases c <;> first | exact ih first last | contradiction
  | right e ih => cases d <;> cases c <;> first | exact ih first last | contradiction

theorem contains {c d : Container t} (below : c.Nested d) {x : Site t} (on : c.Holds x) : d.Holds x := by
  induction d with
  | here => trivial
  | left d ih => cases c <;> cases x <;> first | exact ih below on | contradiction
  | right d ih => cases c <;> cases x <;> first | exact ih below on | contradiction

theorem ancestors (x : Site t) (c d : Container t) (inC : c.Holds x) (inD : d.Holds x)
    (earlier : front d≤front c) : c.Nested d := by
  rcases AffordablePlacement.laminar c d with yes|back|apart|apart
  · exact yes
  · by_cases same : d=c
    · rw [same];exact nested_self c
    · exact (not_lt_of_ge earlier (AffordablePlacement.nested_strict back same).1).elim
  · have a := AffordablePlacement.old_between inC
    have b := AffordablePlacement.old_between inD
    omega
  · have a := AffordablePlacement.old_between inC
    have b := AffordablePlacement.old_between inD
    omega

def choose (old next : Word) : Word := if next.enter≤old.enter then next else old

theorem chooses (x : Site t) (allowance : ℝ) (a b : Container t)
    (onA : a.Holds x) (onB : b.Holds x) (fitsA : a.height≤allowance) (fitsB : b.height≤allowance) :
    ∃c : Container t,choose (name 0 0 a) (name 0 0 b)=name 0 0 c ∧ c.Holds x ∧
      c.height≤allowance ∧ a.Nested c ∧ b.Nested c := by
  by_cases later : front b≤front a
  · refine ⟨b,?_,onB,fitsB,ancestors x a b onA onB later,nested_self b⟩
    simp [choose,name,later]
  · refine ⟨a,?_,onA,fitsA,nested_self a,ancestors x b a onB onA (le_of_lt (lt_of_not_ge later))⟩
    simp [choose,name,later]

variable {d : Nat} {trees : Nat→ClockTree}
  (whereAt : Fin d→Location trees) (allowance : Fin d→ℝ)

def Valid (words : Vector (Option Word) d) : Prop :=
  ∀i w,words.get i=some w→∃c : Container (trees (whereAt i).tree),
    w=name 0 0 c ∧ c.Holds (whereAt i).site ∧ c.height≤allowance i

structure Request where
  id : Fin d
  word : Word
  checked : ∃c : Container (trees (whereAt id).tree),
    word=name 0 0 c ∧ c.Holds (whereAt id).site ∧ c.height≤allowance id

structure State (d : Nat) where
  words : Vector (Option Word) d
  reads : Nat
  comparisons : Nat
  writes : Nat

def empty : State d := ⟨Vector.replicate d none,0,0,d⟩

def step (s : State d) (r : Request whereAt allowance) : State d :=
  match s.words.get r.id with
  | none => ⟨set s.words r.id (some r.word),s.reads+1,s.comparisons,s.writes+1⟩
  | some old => ⟨set s.words r.id (some (choose old r.word)),s.reads+1,s.comparisons+1,s.writes+1⟩

theorem step_valid (s : State d) (valid : Valid whereAt allowance s.words) (r : Request whereAt allowance) :
    Valid whereAt allowance (step whereAt allowance s r).words := by
  intro i w hit
  by_cases same : i=r.id
  · subst i
    obtain ⟨b,bword,inB,budgetB⟩ := r.checked
    cases old : s.words.get r.id with
    | none =>
      simp only [step,old,read_set,ite_true,Option.some.injEq] at hit
      exact ⟨b,hit.symm.trans bword,inB,budgetB⟩
    | some prior =>
      obtain ⟨a,aword,inA,budgetA⟩ := valid _ _ old
      simp only [step,old,read_set,ite_true,Option.some.injEq] at hit
      obtain ⟨c,cword,inside,priced,_,_⟩ := chooses (whereAt r.id).site (allowance r.id) a b inA inB budgetA budgetB
      exact ⟨c,hit.symm.trans (by rw [aword,bword];exact cword),inside,priced⟩
  · apply valid i w
    cases old : s.words.get r.id <;> simpa only [step,old,read_set,ite_eq_right same] using hit

def Retains (s : State d) (i : Fin d) (c : Container (trees (whereAt i).tree)) : Prop :=
  ∃p : Container (trees (whereAt i).tree),s.words.get i=some (name 0 0 p) ∧ c.Nested p

theorem kept (s : State d) (valid : Valid whereAt allowance s.words) (r : Request whereAt allowance)
    (i : Fin d) (c : Container (trees (whereAt i).tree)) (before : Retains whereAt s i c) :
    Retains whereAt (step whereAt allowance s r) i c := by
  obtain ⟨a,stored,below⟩ := before
  by_cases same : i=r.id
  · subst i
    obtain ⟨a',same,inA,budgetA⟩ := valid _ _ stored
    obtain ⟨b,bword,inB,budgetB⟩ := r.checked
    have exactA : a'=a := by
      have entry := congrArg Word.enter same
      have exit := congrArg Word.leave same
      have pair : front a=front a' ∧ rear a=rear a' := by simpa only [name,Nat.zero_add] using And.intro entry exit
      rcases AffordablePlacement.laminar a a' with sub|sub|apart|apart
      · by_contra ne
        have strict := (AffordablePlacement.nested_strict sub (Ne.symm ne)).1
        omega
      · by_contra ne
        have strict := (AffordablePlacement.nested_strict sub ne).1
        omega
      · have bounds := AffordablePlacement.slots a;omega
      · have bounds := AffordablePlacement.slots a';omega
    subst a'
    obtain ⟨p,pword,onP,priceP,above,_⟩ := chooses (whereAt r.id).site (allowance r.id) a b inA inB budgetA budgetB
    refine ⟨p,?_,nested_trans below above⟩
    simp only [step,stored,read_set,ite_true]
    rw [bword,pword]
  · refine ⟨a,?_,below⟩
    cases old : s.words.get r.id <;> simpa only [step,old,read_set,ite_eq_right same] using stored

theorem installed (s : State d) (valid : Valid whereAt allowance s.words) (r : Request whereAt allowance)
    (c : Container (trees (whereAt r.id).tree)) (word : r.word=name 0 0 c)
    (inside : c.Holds (whereAt r.id).site) (price : c.height≤allowance r.id) :
    Retains whereAt (step whereAt allowance s r) r.id c := by
  cases old : s.words.get r.id with
  | none => exact ⟨c,by simp only [step,old,read_set,ite_true,word],nested_self c⟩
  | some prior =>
    obtain ⟨a,aword,inA,budgetA⟩ := valid _ _ old
    obtain ⟨p,pword,onP,priceP,_,above⟩ := chooses (whereAt r.id).site (allowance r.id) a c inA inside budgetA price
    exact ⟨p,by simp only [step,old,read_set,ite_true];rw [aword,word,pword],above⟩

def run (requests : List (Request whereAt allowance)) := requests.foldl (step whereAt allowance) empty

theorem valid_from (requests : List (Request whereAt allowance)) (s : State d) (good : Valid whereAt allowance s.words) :
    Valid whereAt allowance (requests.foldl (step whereAt allowance) s).words := by
  induction requests generalizing s with
  | nil => exact good
  | cons r xs ih => exact ih _ (step_valid whereAt allowance s good r)

theorem valid (requests : List (Request whereAt allowance)) : Valid whereAt allowance (run whereAt allowance requests).words :=
  valid_from whereAt allowance requests empty (by
    intro i w h
    have no : (empty : State d).words.get i=none := Vector.getElem_replicate ..
    rw [no] at h
    cases h)

theorem retained (requests : List (Request whereAt allowance)) (s : State d) (good : Valid whereAt allowance s.words)
    (i : Fin d) (c : Container (trees (whereAt i).tree)) (before : Retains whereAt s i c) :
    Retains whereAt (requests.foldl (step whereAt allowance) s) i c := by
  induction requests generalizing s with
  | nil => exact before
  | cons r xs ih => exact ih _ (step_valid whereAt allowance s good r) (kept whereAt allowance s good r i c before)

theorem issued (requests : List (Request whereAt allowance)) (r : Request whereAt allowance) (present : r∈requests)
    (c : Container (trees (whereAt r.id).tree)) (word : r.word=name 0 0 c)
    (inside : c.Holds (whereAt r.id).site) (price : c.height≤allowance r.id) :
    Retains whereAt (run whereAt allowance requests) r.id c := by
  have loop (xs : List (Request whereAt allowance)) (s : State d) (good : Valid whereAt allowance s.words)
      (present : r∈xs) : Retains whereAt (xs.foldl (step whereAt allowance) s) r.id c := by
    induction xs generalizing s with
    | nil => contradiction
    | cons a xs ih =>
      rcases List.mem_cons.mp present with rfl|later
      · exact retained whereAt allowance xs _ (step_valid whereAt allowance s good r) r.id c
          (installed whereAt allowance s good r c word inside price)
      · exact ih _ (step_valid whereAt allowance s good a) later
  exact loop requests empty (by
    intro i w h
    have no : (empty : State d).words.get i=none := Vector.getElem_replicate ..
    rw [no] at h
    cases h) present

theorem work (requests : List (Request whereAt allowance)) :
    (run whereAt allowance requests).reads=requests.length ∧
    (run whereAt allowance requests).writes=d+requests.length ∧
    (run whereAt allowance requests).comparisons≤requests.length := by
  have loop (xs : List (Request whereAt allowance)) (s : State d) :
      let out := xs.foldl (step whereAt allowance) s
      out.reads=s.reads+xs.length ∧ out.writes=s.writes+xs.length ∧ out.comparisons≤s.comparisons+xs.length := by
    induction xs generalizing s with
    | nil => simp
    | cons r xs ih =>
      have next := ih (step whereAt allowance s r)
      simp only [List.foldl_cons,List.length_cons]
      cases old : s.words.get r.id <;> simp only [step,old] at next ⊢ <;> omega
  simpa only [run,empty,Nat.zero_add] using loop requests empty

/-- A selected word precedes every request retained at that endpoint. -/
theorem issued_word (requests : List (Request whereAt allowance)) (r : Request whereAt allowance) (present : r∈requests) :
    ∃w,(run whereAt allowance requests).words.get r.id=some w ∧ w.enter≤r.word.enter := by
  obtain ⟨c,word,inside,priced⟩ := r.checked
  obtain ⟨p,stored,nested⟩ := issued whereAt allowance requests r present c word inside priced
  refine ⟨name 0 0 p,stored,?_⟩
  rw [word]
  simp only [name,Nat.zero_add]
  by_cases same : c=p
  · rw [same]
  · exact (AffordablePlacement.nested_strict nested same).1.le

end UndirectedSSSP.NativeAssignedRegularScan
