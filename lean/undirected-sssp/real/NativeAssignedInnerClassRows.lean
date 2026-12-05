import NativeAssignedAtomClassCatalogue

/-! Promotion along an intrinsic constant-unit chain either reaches
the inherited boundary or lands on a materialized row of the same
clock. The promoted row contains every physical leaf of the original
fork. Starting with an empty boundary always produces a stored row. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedInnerClassRows
open NativeMergeHierarchy (Tree Link)
open NativeGraftPositiveScale (Input Edge)
open NativeCertificateRestrictions (Node)
open NativeInnerScaleOwners (amount)
open NativeAssignedAtomClassCatalogue (Entry rows)
variable {n : Nat}
local notation "Clock" => Tree n (Edge n) ℝ

private theorem root_case (l r : Input n) (e : Edge n) (L R : Clock)
    (f : Link n (Edge n) ℝ) (p : Option ℝ) (missing : p≠some f.height) :
    (⟨.root,f.height⟩ : Entry (.join l e r))∈rows (.join l e r) (.join L f R) p := by
  simp [rows,missing]

private theorem left_row {l r : Input n} {e : Edge n} {L R : Clock}
    {f : Link n (Edge n) ℝ} (p : Option ℝ) {a : Entry l} (held : a∈rows l L (some f.height)) :
    a.before (r:=r) (e:=e)∈rows (.join l e r) (.join L f R) p :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem held))

private theorem right_row {l r : Input n} {e : Edge n} {L R : Clock}
    {f : Link n (Edge n) ℝ} (p : Option ℝ) {a : Entry r} (held : a∈rows r R (some f.height)) :
    a.after (l:=l) (e:=e)∈rows (.join l e r) (.join L f R) p :=
  List.mem_append_right _ (List.mem_map_of_mem held)

theorem cover {t : Input n} (u : Node t) (T : Clock) (p : Option ℝ) (w : ℝ)
    (read : amount u T=some w) : p=some w ∨
    ∃a∈rows t T p,a.unit=w ∧ u.tree.leaves⊆a.node.tree.leaves := by
  induction u generalizing T p with
  | @root t =>
    cases t with
    | leaf => cases T <;> simp [amount] at read
    | join l e r =>
      cases T with
      | leaf => simp [amount] at read
      | join L f R =>
        have eq : f.height=w := Option.some.inj read
        subst w
        by_cases inherited : p=some f.height
        · exact .inl inherited
        · exact .inr ⟨_,root_case l r e L R f p inherited,rfl,fun _ h=>h⟩
  | @left l r e u ih =>
    cases T with
    | leaf => simp [amount] at read
    | join L f R =>
      rcases ih L (some f.height) read with same|⟨a,held,price,within⟩
      · have eq := Option.some.inj same
        subst w
        by_cases inherited : p=some f.height
        · exact .inl inherited
        · exact .inr ⟨_,root_case l r e L R f p inherited,rfl,
            fun x hx=>List.mem_append_left _ (u.subset hx)⟩
      · exact .inr ⟨a.before,left_row p held,price,within⟩
  | @right l r e u ih =>
    cases T with
    | leaf => simp [amount] at read
    | join L f R =>
      rcases ih R (some f.height) read with same|⟨a,held,price,within⟩
      · have eq := Option.some.inj same
        subst w
        by_cases inherited : p=some f.height
        · exact .inl inherited
        · exact .inr ⟨_,root_case l r e L R f p inherited,rfl,
            fun x hx=>List.mem_append_right _ (u.subset hx)⟩
      · exact .inr ⟨a.after,right_row p held,price,within⟩

theorem promoted {t : Input n} (u : Node t) (T : Clock) (w : ℝ) (read : amount u T=some w) :
    ∃a∈rows t T none,a.unit=w ∧ u.tree.leaves⊆a.node.tree.leaves :=
  (cover u T none w read).resolve_left (by simp)

theorem fork {t : Input n} {T : Clock} {l r : Input n} {L R : Clock} {e : Edge n}
    {f : Link n (Edge n) ℝ} (inside : NativeInnerScaleOwners.Slice t T (.join l e r) (.join L f R)) :
    ∃a∈rows t T none,a.unit=f.height ∧ (Tree.join l e r).leaves⊆a.node.tree.leaves := by
  obtain ⟨u,atU,read⟩ := inside.fork rfl rfl
  simpa only [atU] using promoted u T f.height read

end UndirectedSSSP.NativeAssignedInnerClassRows
