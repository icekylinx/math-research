import NativeGraftCallbacks

/-! Numbered operations and administrative turns in the physical name
directory of the copied executor. Every location belongs to an actual job
and returns the specified name from its own installed callback leaf. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftLocations
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex Row role)
open NativeWideBlocks (index)
open NativeWideRows (edges mesh macroRow)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (book Directory)
open NativeGraftMoves (Port)
open NativeMemoryGraft (Output Fees install Piece optTree optName)
open NativeOldRegistration (base test localTest_exact)
open OrderedCuts (Location permits Hierarchy)
open MarkTree (Site)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {b : NativeAtomBank.Bank q limit p idx ε}
  {f : Forest b} {d : Directory b f} {fees : Fees q ε} (out : Output f d fees) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
local notation "D" => out.forest eps

def view {slot : Option (Piece fees b)} {z : Piece fees b} (eq : slot=some z) (x : Site z.tree) : Site (optTree slot) :=
  eq.symm ▸ x

theorem view_name {slot : Option (Piece fees b)} {z : Piece fees b} (eq : slot=some z) (x : Site z.tree) :
    optName slot (view eq x)=z.name x := by cases eq;rfl

theorem view_move {slot : Option (Piece fees b)} {z : Piece fees b} (eq : slot=some z) (u v : Site z.tree) (w : ℝ)
    (paid : permits w u v) : permits w (view eq u) (view eq v) := by cases eq;exact paid

theorem shapes (i : Nat) : Hierarchy ((D).trees i) := by
  change Hierarchy (optTree out.roots[i]?)
  cases atI : out.roots[i]? with
  | none => trivial
  | some z => exact z.hierarchy

def location {v : Vertex q} (x : Port f v) : Location (D).trees :=
  let r := f.roots[x.root]
  let old := book r
  let whereAt := NativeGraftCallbacks.port fees old (r.site x.pocket v) (role q v) (old.mark x.pocket v x.inside)
  ⟨x.root.val,view (out.get x.root) whereAt⟩

theorem name {v : Vertex q} (x : Port f v) :
    (D).names (location out eps x).tree (location out eps x).site=some (role q v) := by
  unfold location
  apply (view_name (out.get x.root) _).trans
  apply NativeGraftCallbacks.named

theorem bounded {v : Vertex q} (x : Port f v) : (location out eps x).tree<(D).count := x.root.isLt

theorem base_base {k : Nat} (a : NativeRoles.Address k) : base (base a)=base a := by cases a with | mk s role => cases role <;> rfl

theorem tail_base (e : NativeDemandWords.Request q.numerical) : base e.tail=e.tail := by
  cases e with | original _ a => exact base_base a.tail | host => rfl

theorem head_base (e : NativeDemandWords.Request q.numerical) : base e.head=e.head := by
  cases e with | original _ a => exact base_base a.head | host => rfl

theorem numbered (i : NativeWideRows.Id q) (x y : LocalCopies.Copy (8*N)) (e : NativeDemandWords.Request q.numerical)
    (listed : (⟨x,some i,y⟩ : Row q)∈LocalCopies.rows (edges q 4) (mesh q 4) (macroRow q))
    (label : NativeWideWordLifts.label q i x.site y.site e) (l : Port f (index x)) (r : Port f (index y)) :
    test (e.fee ε (P).guard T) (location out eps l) (location out eps r)=true := by
  obtain ⟨iL,u,atU⟩ := l
  obtain ⟨iR,v,atV⟩ := r
  by_cases roots : iL=iR
  · subst iR
    change (if h : iL.val=iL.val then _ else _)=true
    rw [dite_eq_left rfl]
    apply (localTest_exact ..).mpr
    apply view_move (out.get iL)
    have gen : e.Generated (P).guard T := label.1 ▸ (NativeBaseForest.demands_exact G (P).guard _).mp (List.get_mem _ i)
    apply NativeGraftCallbacks.paid fees (book f.roots[iL]) e gen
    · simp only [role,NativeWideBlocks.decode_index,label.2.1,NativeRoles.Address.decode_index,tail_base]
    · exact NativeGraftMoves.numbered _ (f.member iL) u v i x y e listed label atU atV
  · have ahead := NativeGraftMoves.root_forward f ⟨x,some i,y⟩ (List.mem_append_left _ listed)
      ⟨iL,u,atU⟩ ⟨iR,v,atV⟩ roots
    change (if h : iL.val=iR.val then _ else decide (iL.val<iR.val))=true
    rw [dite_eq_right (fun eq => roots (Fin.ext eq))]
    exact decide_eq_true ahead

theorem switch (x y : LocalCopies.Copy (8*N)) (listed : (⟨x,none,y⟩ : Row q)∈LocalCopies.switches (mesh q 4))
    (l : Port f (index x)) (r : Port f (index y)) :
    test 0 (location out eps l) (location out eps r)=true := by
  obtain ⟨iL,u,atU⟩ := l
  obtain ⟨iR,v,atV⟩ := r
  by_cases roots : iL=iR
  · subst iR
    change (if h : iL.val=iL.val then _ else _)=true
    rw [dite_eq_left rfl]
    apply (localTest_exact ..).mpr
    apply view_move (out.get iL)
    have eq : role q (index x)=role q (index y) := by
      simp only [role,NativeWideBlocks.decode_index]
      rw [(NativeSwitchBlocks.turn (mesh q 4) listed).2.2]
    have move := NativeGraftMoves.switch _ (f.member iL) u v x y listed atU atV
    have go (a z : NativeRoles.Address N) (left : a∈(book f.roots[iL]).atLeaf (f.roots[iL].site u (index x)))
        (right : z∈(book f.roots[iL]).atLeaf (f.roots[iL].site v (index y))) (same : a=z) :
        permits 0 (NativeGraftCallbacks.port fees _ _ a left) (NativeGraftCallbacks.port fees _ _ z right) := by
      subst z
      exact NativeGraftCallbacks.zero fees _ _ _ a left right move
    exact go _ _ _ _ eq
  · have ahead := NativeGraftMoves.root_forward f ⟨x,none,y⟩ (List.mem_append_right _ listed)
      ⟨iL,u,atU⟩ ⟨iR,v,atV⟩ roots
    change (if h : iL.val=iR.val then _ else decide (iL.val<iR.val))=true
    rw [dite_eq_right (fun eq => roots (Fin.ext eq))]
    exact decide_eq_true ahead

end UndirectedSSSP.NativeGraftLocations
