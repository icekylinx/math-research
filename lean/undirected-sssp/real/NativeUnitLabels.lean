import NativeScaleDivergence

/-! Number normalized physical joins in postorder using a shared price
array. A second top-down pass reuses the parent's integer key exactly
across equal-unit edges. Unrelated branches never compare real heights. -/

noncomputable section
set_option maxHeartbeats 950000
namespace UndirectedSSSP.NativeUnitLabels
open NativeMergeHierarchy (Tree Link)
variable {n : Nat} {I : Type*}

structure Tag where
  slot : Nat
  unit : ℝ

structure Numbered (n : Nat) (I : Type*) where
  tree : Tree n I Tag
  values : Array ℝ

def post : Tree n I ℝ→Array ℝ→Numbered n I
  | .leaf x,values => ⟨.leaf x,values⟩
  | .join l e r,values =>
    let L := post l values
    let R := post r L.values
    ⟨.join L.tree ⟨e.tail,e.head,e.id,⟨R.values.size,e.height⟩⟩ R.tree,R.values.push e.height⟩

def Extends (a b : Array ℝ) := a.size≤b.size ∧ ∀i,i<a.size → b[i]?=a[i]?

theorem Extends.comp {a b c : Array ℝ} (ab : Extends a b) (bc : Extends b c) : Extends a c :=
  ⟨ab.1.trans bc.1,fun i hi => (bc.2 i (hi.trans_le ab.1)).trans (ab.2 i hi)⟩

theorem push (a : Array ℝ) (v : ℝ) : Extends a (a.push v) := by
  refine ⟨by simp,fun i hi => ?_⟩
  simp [Array.getElem?_push,hi,Nat.ne_of_lt hi]

def Valid (data : Array ℝ) (t : Tree n I Tag) := ∀e∈t.links,data[e.height.slot]?=some e.height.unit

theorem Valid.later {a b : Array ℝ} {t : Tree n I Tag} (values : Valid a t) (extends_ : Extends a b) : Valid b t := by
  intro e seen
  have read := values e seen
  have fits : e.height.slot<a.size := (Array.getElem?_eq_some_iff.mp read).1
  exact (extends_.2 _ fits).trans read

def Below (t : Tree n I Tag) (bound : Nat) := ∀e∈t.links,e.height.slot<bound

def Numbering : Tree n I Tag→Prop
  | .leaf _ => True
  | .join l e r => Below l e.height.slot ∧ Below r e.height.slot ∧ Numbering l ∧ Numbering r

theorem built (t : Tree n I ℝ) (a : Array ℝ) :
    let out := post t a
    Extends a out.values ∧ Valid out.values out.tree ∧ Below out.tree out.values.size ∧ Numbering out.tree := by
  induction t generalizing a with
  | leaf x => exact ⟨⟨le_rfl,fun _ _ => rfl⟩,by simp [post,Valid,Tree.links],by simp [post,Below,Tree.links],trivial⟩
  | join l e r il ir =>
    let L := post l a
    let R := post r L.values
    obtain ⟨al,validL,lowL,orderedL⟩ := il a
    obtain ⟨lr,validR,lowR,orderedR⟩ := ir L.values
    have tail := push R.values e.height
    have left : Below L.tree R.values.size := fun f mem => (lowL f mem).trans_le lr.1
    refine ⟨(al.comp lr).comp tail,?_,?_,left,lowR,orderedL,orderedR⟩
    · intro f seen
      rcases List.mem_cons.mp seen with rfl | rest
      · simp [post]
      · rcases List.mem_append.mp rest with here | there
        · exact validL.later (lr.comp tail) f here
        · exact validR.later tail f there
    · intro f seen
      rcases List.mem_cons.mp seen with rfl | rest
      · simp [post]
      · rcases List.mem_append.mp rest with here | there
        · exact (left f here).trans_le tail.1
        · exact (lowR f there).trans_le tail.1

theorem slots (t : Tree n I ℝ) (a : Array ℝ) : (post t a).values.size=a.size+t.links.length := by
  induction t generalizing a with
  | leaf => simp [post,Tree.links]
  | join l e r il ir => simp [post,Tree.links,il,ir];omega

theorem names (t : Tree n I ℝ) (a : Array ℝ) : (post t a).tree.leaves=t.leaves := by
  induction t generalizing a with
  | leaf => rfl
  | join l e r il ir => simp [post,Tree.leaves,il,ir]

def owner (p : Option Tag) (current : Tag) : Tag :=
  match p with
  | none => current
  | some before => if before.unit=current.unit then before else current

theorem value (p : Option Tag) (current : Tag) : (owner p current).unit=current.unit := by
  cases p with
  | none => rfl
  | some p => by_cases eq : p.unit=current.unit <;> simp [owner,eq]

def assign : Tree n I Tag→Option Tag→Tree n I Nat
  | .leaf x,_ => .leaf x
  | .join l e r,p =>
    let a := owner p e.height
    .join (assign l (some a)) ⟨e.tail,e.head,e.id,a.slot⟩ (assign r (some a))

def Above (p : Option Tag) (t : Tree n I Tag) := ∀parent,p=some parent → Below t parent.slot

theorem ordered (t : Tree n I Tag) (numbered : Numbering t) (p : Option Tag) (outer : Above p t) :
    (assign t p).Ordered ∧ (∀parent,p=some parent → ∀e∈(assign t p).links,e.height≤parent.slot) := by
  induction t generalizing p with
  | leaf x => exact ⟨trivial,by simp [assign,Tree.links]⟩
  | join l e r il ir =>
    let a := owner p e.height
    have before : e.height.slot≤a.slot := by
      cases p with
      | none => exact le_rfl
      | some parent =>
        by_cases same : parent.unit=e.height.unit
        · exact (show e.height.slot<parent.slot from outer _ rfl e List.mem_cons_self).le.trans_eq (by simp [a,owner,same])
        · simp [a,owner,same]
    have leftOuter : Above (some a) l := by
      rintro q h
      obtain rfl := Option.some.inj h
      exact fun f mem => (numbered.1 f mem).trans_le before
    have rightOuter : Above (some a) r := by
      rintro q h
      obtain rfl := Option.some.inj h
      exact fun f mem => (numbered.2.1 f mem).trans_le before
    obtain ⟨left,lb⟩ := il numbered.2.2.1 (some a) leftOuter
    obtain ⟨right,rb⟩ := ir numbered.2.2.2 (some a) rightOuter
    have child : ∀f∈(assign l (some a)).links++(assign r (some a)).links,f.height≤a.slot := by
      intro f mem
      exact (List.mem_append.mp mem).elim (lb a rfl f) (rb a rfl f)
    refine ⟨⟨left,right,child⟩,?_⟩
    rintro parent rfl f mem
    have limit : a.slot≤parent.slot := by
      by_cases same : parent.unit=e.height.unit
      · simp [a,owner,same]
      · simpa [a,owner,same] using (outer parent rfl e List.mem_cons_self).le
    rcases List.mem_cons.mp mem with rfl | later
    · exact limit
    · exact (child f later).trans limit

theorem equal_iff (p current : Tag) (fresh : current.slot<p.slot) :
    (owner (some p) current).slot=p.slot ↔ p.unit=current.unit := by
  by_cases eq : p.unit=current.unit <;> simp [owner,eq,Nat.ne_of_lt fresh]

end UndirectedSSSP.NativeUnitLabels
