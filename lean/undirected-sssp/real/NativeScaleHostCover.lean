import NativePreplacementClocks

/-! A priced source fork can read its unique numerical denomination
even when an equal-unit ancestor, rather than this fork, emitted the
host. The witness covers the leaves of the original physical source
subtree, including old names suppressed in the positive view. -/
noncomputable section
namespace UndirectedSSSP.NativeScaleHostCover
open NativeMergeHierarchy (Tree Link)
open NativeGraftPositiveScale (Input Edge view)
open NativeScaleRoots (Level Header)
open NativePreplacementClocks (Host hosts scan)
open NativeCertificateRestrictions (Node)
open NativeScaleClocks (owns)
variable {n : Nat} {t raw : Input n}
local notation "Levels" => Tree n (Edge n) Level

def level : {u : Input n}→Node u→Levels→Option Level
  | _,_,.leaf _ => none
  | .leaf _,.root,.join _ _ _ => none
  | .join _ _ _,.root,.join _ e _ => some e.height
  | _,.left x,.join l _ _ => level x l
  | _,.right x,.join _ _ r => level x r

private theorem appended (u : Input n) (loc : Node u→Node t) (levels : Levels)
    (p : Option Header) (tail : List (Host t)) :
    scan u loc levels p tail=scan u loc levels p []++tail := by
  induction u generalizing levels p tail with
  | leaf => cases levels <;> rfl
  | join l a r il ir =>
    cases levels with
    | leaf => rfl
    | join L e R =>
      simp only [scan]
      rw [il _ _ _ (scan r _ R _ tail),ir _ R _ tail,il _ L _ (scan r _ R _ [])]
      split <;> simp [List.append_assoc]

private def Prior (roster : List (Host t)) (u : Input n) (p : Option Header) :=
  ∀q,p=some q → ∃h∈roster,h.level.now.tape.unit=q.tape.unit ∧ u.leaves⊆h.source.tree.leaves

private theorem cover (u : Input n) (a : Node u) (loc : Node u→Node t) (here : ∀v,(loc v).tree=v.tree)
    (levels : Levels) (p : Option Header) (roster : List (Host t))
    (issued : scan u loc levels p []⊆roster) (prior : Prior roster u p)
    (z : Level) (look : level a levels=some z) :
    ∃h∈roster,h.level.now.tape.unit=z.now.tape.unit ∧ a.tree.leaves⊆h.source.tree.leaves := by
  induction a generalizing levels p with
  | @root g =>
    cases levels with
    | leaf => contradiction
    | join L e R =>
      cases g with
      | leaf x => contradiction
      | join l a r =>
        obtain rfl := Option.some.inj look
        by_cases owned : owns p e.height=true
        · refine ⟨⟨loc .root,e.height⟩,issued ?_,rfl,?_⟩
          · simp [scan,owned]
          · rw [here]
        · cases p with
          | none => simp [owns] at owned
          | some q =>
            have same : q.tape.unit=e.height.now.tape.unit := by simpa [owns] using owned
            obtain ⟨h,mem,unit,inside⟩ := prior q rfl
            exact ⟨h,mem,unit.trans same,inside⟩
  | @left l r edge a ih =>
    cases levels with
    | leaf => contradiction
    | join L e R =>
      let head : Host t := ⟨loc .root,e.height⟩
      let left := scan l (loc ∘ Node.left) L (some e.height.now) []
      let right := scan r (loc ∘ Node.right) R (some e.height.now) []
      have flatten : scan (.join l edge r) loc (.join L e R) p []=
          (if owns p e.height then [head] else [])++left++right := by
        rw [scan,appended l]
        split <;> simp_all only [head,left,right,Bool.not_eq_true,List.cons_append,List.nil_append,ite_true,ite_false]
      rw [flatten] at issued
      have top : ∃h∈roster,h.level.now.tape.unit=e.height.now.tape.unit ∧
          (Tree.join l edge r).leaves⊆h.source.tree.leaves := by
        by_cases yes : owns p e.height=true
        · refine ⟨head,issued (by simp [yes]),rfl,?_⟩
          change _⊆(loc .root).tree.leaves
          rw [here]
          exact fun _ h => h
        · cases p with
          | none => simp [owns] at yes
          | some q =>
            obtain ⟨h,mem,same,inside⟩ := prior q rfl
            exact ⟨h,mem,same.trans (by simpa [owns] using yes),inside⟩
      obtain ⟨h,mem,same,inside⟩ := top
      apply ih (loc ∘ Node.left) (fun z => here (.left z)) L (some e.height.now) ?_ ?_ look
      · exact fun c hc => issued (List.mem_append_left _ (List.mem_append_right _ hc))
      · intro q atQ
        obtain rfl := Option.some.inj atQ
        exact ⟨h,mem,same,fun x hx => inside (List.mem_append_left _ hx)⟩
  | @right l r edge a ih =>
    cases levels with
    | leaf => contradiction
    | join L e R =>
      let head : Host t := ⟨loc .root,e.height⟩
      let left := scan l (loc ∘ Node.left) L (some e.height.now) []
      let right := scan r (loc ∘ Node.right) R (some e.height.now) []
      have flatten : scan (.join l edge r) loc (.join L e R) p []=
          (if owns p e.height then [head] else [])++left++right := by
        rw [scan,appended l]
        split <;> simp_all only [head,left,right,Bool.not_eq_true,List.cons_append,List.nil_append,ite_true,ite_false]
      rw [flatten] at issued
      have top : ∃h∈roster,h.level.now.tape.unit=e.height.now.tape.unit ∧
          (Tree.join l edge r).leaves⊆h.source.tree.leaves := by
        by_cases yes : owns p e.height=true
        · refine ⟨head,issued (by simp [yes]),rfl,?_⟩
          change _⊆(loc .root).tree.leaves
          rw [here]
          exact fun _ h => h
        · cases p with
          | none => simp [owns] at yes
          | some q =>
            obtain ⟨h,mem,same,inside⟩ := prior q rfl
            exact ⟨h,mem,same.trans (by simpa [owns] using yes),inside⟩
      obtain ⟨h,mem,same,inside⟩ := top
      apply ih (loc ∘ Node.right) (fun z => here (.right z)) R (some e.height.now) ?_ ?_ look
      · exact fun c hc => issued (List.mem_append_right _ hc)
      · intro q atQ
        obtain rfl := Option.some.inj atQ
        exact ⟨h,mem,same,fun x hx => inside (List.mem_append_right _ hx)⟩

theorem actual (C : Nat) (cp : 0<C) (u : Node t) (z : Level)
    (hit : level u (NativeScaleMass.native C cp (view t))=some z) :
    ∃h∈hosts C cp t,h.level.now.tape.unit=z.now.tape.unit ∧ u.tree.leaves⊆h.source.tree.leaves :=
  cover t u id (fun _ => rfl) _ none (hosts C cp t) (fun _ h => h) (fun _ h => by contradiction) z hit

end UndirectedSSSP.NativeScaleHostCover
