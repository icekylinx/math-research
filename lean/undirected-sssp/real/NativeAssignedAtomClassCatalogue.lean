import NativeAssignedAtomDirectoryBudget
import NativeCertificateRestrictions

/-! Enumerate the actual positive-unit changes inside one atom. Entries
carry paths in the uncontracted physical source. Their fares sum to the
dyadic potential bill, with separate entries at separate fork paths. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedAtomClassCatalogue
open NativeMergeHierarchy (Tree Link)
open NativeGraftPositiveScale (Input Edge view)
open NativePreplacementClocks (weight)
open NativeCertificateRestrictions (Node)
open NativeAssignedDyadicMass (bill)
variable {n : Nat}
local notation "Clock" => Tree n (Edge n) ℝ

structure Entry (t : Input n) where
  node : Node t
  unit : ℝ

def Entry.before {l r : Input n} {e : Edge n} (a : Entry l) : Entry (.join l e r) :=
  ⟨.left a.node,a.unit⟩

def Entry.after {l r : Input n} {e : Edge n} (a : Entry r) : Entry (.join l e r) :=
  ⟨.right a.node,a.unit⟩

def fare {t : Input n} (a : Entry t) : ℝ := weight a.node.tree/a.unit

def rows : (t : Input n)→Clock→Option ℝ→List (Entry t)
  | .join l e r,.join L h R,p =>
    ((if p=some h.height then [] else [⟨.root,h.height⟩])++
      (rows l L (some h.height)).map (Entry.before (r:=r) (e:=e)))++
      (rows r R (some h.height)).map (Entry.after (l:=l) (e:=e))
  | _,_,_ => []

theorem sum (t : Input n) (T : Clock) (p : Option ℝ) :
    ((rows t T p).map fare).sum=bill t T p := by
  induction t generalizing T p with
  | leaf x => cases T <;> rfl
  | join l e r il ir =>
    cases T with
    | leaf x => rfl
    | join L h R =>
      have before : (fare ∘ Entry.before (r:=r) (e:=e))=(@fare n l) := rfl
      have after : (fare ∘ Entry.after (l:=l) (e:=e))=(@fare n r) := rfl
      simp only [rows,List.map_append,List.sum_append,List.map_map,before,after,il,ir,bill]
      split <;> simp [fare,Node.tree]

/-- A row is generated at a real positive fork, whose rounded unit and
raw height compare by the alignment of the particular source clock. -/
theorem actual (t : Input n) (T : Clock) (rel : NativeScaleDivergence.Aligned (view t) T)
    (p : Option ℝ) (a : Entry t) (atA : a∈rows t T p) :
    ∃l r e,a.node.tree=.join l e r ∧ 0<e.height ∧ a.unit≤e.height ∧ e.height<2*a.unit := by
  induction t generalizing T p with
  | leaf x => cases T <;> simp [rows] at atA
  | join l e r il ir =>
    by_cases pos : 0<e.height
    swap
    · rw [view,dif_neg pos] at rel
      cases rel
      simp [rows] at atA
    rw [view,dif_pos pos] at rel
    cases rel with
    | @join _ _ L R raw unit low high left right =>
      simp only [rows,List.mem_append,List.mem_map] at atA
      rcases atA with ((here|⟨v,hv,rfl⟩)|⟨v,hv,rfl⟩)
      · split at here
        · simp at here
        · simp only [List.mem_singleton] at here
          subst a
          exact ⟨l,r,e,rfl,pos,low,high⟩
      · exact il L left (some unit) v hv
      · exact ir R right (some unit) v hv

theorem positive (t : Input n) (T : Clock) (rel : NativeScaleDivergence.Aligned (view t) T)
    (p : Option ℝ) (a : Entry t) (atA : a∈rows t T p) : 0<a.unit := by
  obtain ⟨_,_,_,_,pos,_,above⟩ := actual t T rel p a atA
  linarith

theorem nonnegative (t : Input n) (T : Clock) (rel : NativeScaleDivergence.Aligned (view t) T)
    (p : Option ℝ) (a : Entry t) (atA : a∈rows t T p) : 0≤fare a := by
  refine div_nonneg ?_ (positive t T rel p a atA).le
  exact List.sum_nonneg (fun x hx=>by obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx;exact e.id.coe_nonneg)

def path {I W : Type*} {t : Tree n I W} : Node t→List Bool
  | .root => []
  | .left v => false::path v
  | .right v => true::path v

private theorem apart (xs ys : List (List Bool)) :
    List.Disjoint (xs.map (false :: ·)) (ys.map (true :: ·)) := by
  intro a left right
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp left
  obtain ⟨v,_,eq⟩ := List.mem_map.mp right
  cases eq

theorem unique (t : Input n) (T : Clock) (p : Option ℝ) :
    ((rows t T p).map (fun a=>path a.node)).Nodup := by
  induction t generalizing T p with
  | leaf x => cases T <;> simp [rows]
  | join l e r il ir =>
    cases T with
    | leaf x => simp [rows]
    | join L h R =>
      let X := (rows l L (some h.height)).map (fun a=>path a.node)
      let Y := (rows r R (some h.height)).map (fun a=>path a.node)
      have hx : (X.map (false :: ·)).Nodup := (il L (some h.height)).map (fun _ _ eq=>List.cons.inj eq |>.2)
      have hy : (Y.map (true :: ·)).Nodup := (ir R (some h.height)).map (fun _ _ eq=>List.cons.inj eq |>.2)
      have both := List.nodup_append'.mpr ⟨hx,hy,apart X Y⟩
      have before : (((rows l L (some h.height)).map (Entry.before (r:=r) (e:=e))).map (fun a=>path a.node))=
          X.map (false :: ·) := by simp only [X,List.map_map,Function.comp_def,Entry.before,path]
      have after : (((rows r R (some h.height)).map (Entry.after (l:=l) (e:=e))).map (fun a=>path a.node))=
          Y.map (true :: ·) := by simp only [Y,List.map_map,Function.comp_def,Entry.after,path]
      simp only [rows,List.map_append,before,after]
      split
      · simpa using both
      · simpa [path,List.nodup_cons,List.mem_map] using both

end UndirectedSSSP.NativeAssignedAtomClassCatalogue
