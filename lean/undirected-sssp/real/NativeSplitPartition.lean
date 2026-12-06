import NativeSplitScopes

/-! The stored base-tape group labels coincide exactly with separation
by the requested cuts. This holds for every interleaving and permits the
upper proxy and all lower fragment queries to share one cut history. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitPartition

open NativeSplitScopes (Same insert)
open NativeSplitBlocks (Index)
open NativeSplitBase (Tape split)
open NativeSplitLayout (Full Inside)
open NativeSplitCorrect (Safe)
open NativeSplitService (Pool)

abbrev group (s : Tape h) := s.cells.regs.group

theorem fixed (s : Tape h) (full : Full s) (x : Index h) : group s (group s x)=group s x := by
  obtain ⟨g,end_,range,hit⟩ := full x
  have e := (range.find x hit).1
  change group s x=g at e
  rw [e];exact (range.find g ⟨le_rfl,range.nonempty⟩).1

theorem owner (s : Tape h) (valid : Safe s) (i x : Index h) :
    group (split s i).state x=if group s x=group s i ∧ i.val≤x.val then i else group s x := by
  obtain ⟨g,stop,range,site⟩ := valid.1 i
  have home : group s i=g := (range.find i site).1
  by_cases fresh : g.val<i.val
  · have inside : g.val<i.val ∧ i.val<stop := ⟨fresh,site.2⟩
    by_cases together : group s x=g
    · have inRegion := (NativeSplitLayout.group_iff valid.1 range x).mp together
      obtain ⟨l,r,_,_⟩ := NativeSplitCorrect.divided valid range i inside
      rw [home,together]
      by_cases end_ : i.val≤x.val
      · simp only [true_and,end_,↓reduceIte]
        exact NativeSplitBinding.membership r x ⟨end_,inRegion.2⟩
      · simp only [true_and,end_,↓reduceIte]
        exact NativeSplitBinding.membership l x ⟨inRegion.1,lt_of_not_ge end_⟩
    · obtain ⟨b,z,other,there⟩ := valid.1 x
      have know : group s x=b := (other.find x there).1
      have away : b≠g := fun eq => together (know.trans eq)
      have same := NativeSplitCorrect.unaffected valid range i inside other away
      rw [home,ite_eq_right (fun yes => together yes.1),know]
      exact NativeSplitBinding.membership same.1 x there
  · have equal : i=g := Fin.ext (by have le := site.1;omega)
    subst i
    rw [NativeSplitCorrect.boundary range,home]
    split
    · rename_i yes;exact yes.1
    · rfl

theorem pulls (s : Tape h) (valid : Safe s) (i x : Index h) :
    group s (group (split s i).state x)=group s x := by
  rw [owner s valid i x]
  split
  · rename_i together;exact together.1.symm
  · exact fixed s valid.1 x

theorem separated (s : Tape h) (valid : Safe s) (i x y : Index h)
    (lo : x.val<i.val) (hi : i.val≤y.val) (old : group s x=group s y) :
    group (split s i).state x≠group (split s i).state y := by
  obtain ⟨g,stop,range,site⟩ := valid.1 x
  have start : group s x=g := (range.find x site).1
  have other : group s y=g := old.symm.trans start
  have end_ := (NativeSplitLayout.group_iff valid.1 range y).mp other
  have here : group s i=g := (range.find i ⟨site.1.trans lo.le,hi.trans_lt end_.2⟩).1
  rw [owner s valid i x,owner s valid i y,start,other,here]
  simp only [true_and,not_le_of_gt lo,hi,↓reduceIte]
  exact fun eq => (ne_of_lt (site.1.trans_lt lo)) (congrArg Fin.val eq)

theorem refines (s : Tape h) (valid : Safe s) (i x y : Index h) :
    group (split s i).state x=group (split s i).state y ↔
      group s x=group s y ∧ (i.val≤x.val ↔ i.val≤y.val) := by
  constructor
  · intro eq
    have same := (pulls s valid i x).symm.trans ((congrArg (group s) eq).trans (pulls s valid i y))
    refine ⟨same,⟨fun hx => ?_,fun hy => ?_⟩⟩
    · by_contra hy
      exact separated s valid i y x (lt_of_not_ge hy) hx same.symm eq.symm
    · by_contra hx
      exact separated s valid i x y (lt_of_not_ge hx) hy same eq
  · rintro ⟨same,side⟩;rw [owner s valid i x,owner s valid i y,same];simp [side]

structure Matches (p : Pool h) (cuts : Index h → Prop) : Prop where
  seen : ∀i,p.visited.get i=true ↔ cuts i
  groups : ∀x y,group p.tape x=group p.tape y ↔ Same cuts x y

theorem initial (h : Nat) (v : Vector NativeSplitRegisters.Price (2^h)) :
    Matches (NativeSplitService.initial h v) (fun _ => False) := by
  constructor
  · intro i
    change (Vector.replicate (2^h) false)[i.val]=true ↔ False
    simp
  · intro x y
    have constant (i : Index h) : group (NativeSplitService.initial h v).tape i=NativeSplitBase.origin h :=
      Vector.getElem_replicate _
    exact ⟨fun _ _ no => no.elim,fun _ => (constant x).trans (constant y).symm⟩

theorem lowered {p : Pool h} {cuts : Index h → Prop} (prior : Matches p cuts) (i : Index h) (v : ℝ) :
    Matches (NativeSplitService.lower p i v) cuts := ⟨prior.seen,prior.groups⟩

theorem divided {p : Pool h} {cuts : Index h → Prop} (prior : Matches p cuts) (i : Index h) :
    Matches (NativeSplitService.cut p i).state (insert cuts i) := by
  by_cases used : p.visited.get i=true
  · have old := (prior.seen i).mp used
    have identical : insert cuts i=cuts := by
      funext j;apply propext;exact ⟨fun h => h.elim (fun eq => eq ▸ old) id,Or.inr⟩
    rw [identical]
    simpa only [NativeSplitService.cut,used,↓reduceIte] using prior
  · simp only [NativeSplitService.cut,used]
    constructor
    · intro j
      change (NativeSplitRegisters.put p.visited i true).get j=true ↔ _
      rw [NativeSplitRegisters.at_put]
      by_cases eq : i=j
      · subst j;simp [NativeSplitScopes.insert]
      · simp [eq,Ne.symm eq,NativeSplitScopes.insert,prior.seen]
    · intro x y
      rw [NativeSplitScopes.added,←prior.groups]
      exact refines p.tape p.valid i x y

theorem minimum {p : Pool h} {cuts : Index h → Prop} (rep : Matches p cuts) (i : Index h) :
    let got := NativeSplitService.find p i
    Same cuts i got.1 ∧ p.tape.cells.regs.price.get got.1=got.2 ∧
      ∀j,Same cuts i j → got.2≤p.tape.cells.regs.price.get j := by
  have win := NativeSplitRegisters.minimum p.tape.cells.regs p.valid.2 i
  exact ⟨(rep.groups _ _).mp win.1.symm,win.2.1,fun j r => win.2.2 j ((rep.groups _ _).mpr r).symm⟩

end UndirectedSSSP.NativeSplitPartition
