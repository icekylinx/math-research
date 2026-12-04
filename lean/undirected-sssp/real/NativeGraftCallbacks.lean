import NativeGraftMoves

/-! Resolve the actual cached names of each grafted old leaf. Equal
names at the same leaf share a chosen occurrence for the word proof.
The program itself retains every callback allocated by its packet. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftCallbacks
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRoles (Address)
open NativeGraftedNames (Book)
open NativeMemoryGraft (Fees install row)
open NativeZeroGraft (plain item)
open NativeCallbackLeaves (anchor number)
open NativeCappedForest (ClockTree)
open NativeOldRegistration (base)
open OrderedCuts (permits rank)
open MarkTree (Site)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {b : NativeAtomBank.Bank q limit p idx ε}
local notation "N" => q.addresses.size
local notation "P" => NativeRadialCompiler.parameters N
local notation "G" => NativeGroupedSolve.geometry q P
local notation "T" => NativeRoles.table G
variable (fees : Fees q ε) (one : Book b)
local notation "data" => row fees one
local notation "sh" => (number data one.root.tree 0).2
local notation "whereAt" => anchor data one.root.tree 0

theorem anchor_injective {k : Nat} (values : Nat→NativeCallbackLeaves.Slot k) (t : ClockTree) (lo : Nat) :
    Function.Injective (anchor values t lo) := by
  intro x y eq
  induction t generalizing lo with
  | vertex => cases x;cases y;rfl
  | join l h r il ir =>
    cases x <;> cases y
    · exact congrArg Site.left (il _ (Site.left.inj eq))
    · contradiction
    · contradiction
    · exact congrArg Site.right (ir _ (Site.right.inj eq))

theorem roster (u : Site one.root.tree) : (item sh (whereAt u)).names=(one.atLeaf u).toArray := by
  rw [NativeCallbackLeaves.indexed,Nat.zero_add,NativeMemoryGraft.names_at]

def callbackId (u : Site one.root.tree) (a : Address N) (hit : a∈one.atLeaf u) :
    Fin (item sh (whereAt u)).names.size :=
  ⟨(one.atLeaf u).idxOf a,by rw [roster];simpa only [List.size_toArray] using List.idxOf_lt_length_iff.mpr hit⟩

def port (u : Site one.root.tree) (a : Address N) (hit : a∈one.atLeaf u) : Site (install fees one).tree :=
  NativeCallbackLeaves.location sh (whereAt u) (callbackId fees one u a hit)

theorem named (u : Site one.root.tree) (a : Address N) (hit : a∈one.atLeaf u) :
    (install fees one).name (port fees one u a hit)=some a := by
  apply (NativeCallbackLeaves.name_at sh (whereAt u) _).trans
  apply congrArg some
  change (item sh (whereAt u)).names[(one.atLeaf u).idxOf a]'(callbackId fees one u a hit).isLt=a
  simp only [roster, List.getElem_toArray]
  exact List.getElem_idxOf ..

private theorem reflexive (t : ClockTree) (fee : ℝ) (x : Site t) : permits fee x x := by
  induction x with
  | vertex => trivial
  | left _ ih => exact ih
  | right _ ih => exact ih

theorem zero (u v : Site one.root.tree) (a : Address N) (left : a∈one.atLeaf u) (right : a∈one.atLeaf v)
    (forward : permits 0 u v) : permits 0 (port fees one u a left) (port fees one v a right) := by
  by_cases eq : u=v
  · subst v; exact reflexive _ _ _
  · apply NativeCallbackLeaves.across
    · exact fun h => eq (anchor_injective data one.root.tree 0 h)
    · exact NativeCallbackLeaves.ordered data _ _ _ _ _ forward

theorem paid (e : NativeDemandWords.Request q.numerical) (generated : e.Generated (P).guard T)
    (u v : Site one.root.tree) (a z : Address N) (left : a∈one.atLeaf u) (right : z∈one.atLeaf v)
    (tail : base a=e.tail) (move : permits (e.fee ε (P).guard T) u v) :
    permits (e.fee ε (P).guard T) (port fees one u a left) (port fees one v z right) := by
  by_cases eq : u=v
  · subst v
    apply NativeCallbackLeaves.within
    rw [NativeCallbackLeaves.indexed,Nat.zero_add]
    have fits : rank u<one.names.toArray.size := by simpa only [Vector.size_toArray] using OrderedCuts.rank_lt u
    simp only [row,Array.getElem?_eq_getElem fits,Option.getD_some,Fees.charge_eq]
    obtain ⟨i,atI⟩ := List.mem_iff_get.mp left
    exact NativeFiberGatePrices.pays G ε (P).guard 1 generated (one.atLeaf u) i ((congrArg base atI).trans tail)
  · apply NativeCallbackLeaves.across
    · exact fun h => eq (anchor_injective data one.root.tree 0 h)
    · exact NativeCallbackLeaves.ordered data _ _ _ _ _ move

end UndirectedSSSP.NativeGraftCallbacks
