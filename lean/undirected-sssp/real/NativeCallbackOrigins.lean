import NativeCallbackLeaves

/-! Preserve the source of every named callback through balanced leaf
refinement. The source arrays use the very same occurrence indices as
the installed role arrays; repeated roles keep their distinct sources.
These sources can be scattered into the shared physical leaf table. -/

noncomputable section
namespace UndirectedSSSP.NativeCallbackOrigins
open NativeCallbackLeaves (Slot number output name)
open NativeZeroGraft (plain item)
open NativeCappedForest (ClockTree)
open MarkTree (Site)
open OrderedCuts (rank)
variable {n : Nat} {V : Type*} (data : Nat→Slot n)

def old : (t : ClockTree)→(lo : Nat)→Site (plain (number data t lo).2)→Site t
  | .vertex b,_,.vertex _ => .vertex b
  | .join l _ _,lo,.left x => .left (old l lo x)
  | .join l _ r,lo,.right y => .right (old r (number data l lo).1 y)

theorem anchor (t : ClockTree) (lo : Nat) (x : Site t) :
    old data t lo (NativeCallbackLeaves.anchor data t lo x)=x := by
  induction x generalizing lo with
  | vertex => rfl
  | left x ih => exact congrArg Site.left (ih lo)
  | @right l r h y ih => exact congrArg Site.right (ih (number data l lo).1)

theorem indexed (t : ClockTree) (lo : Nat) (x : Site (plain (number data t lo).2)) :
    item (number data t lo).2 x=data (lo+rank (old data t lo x)) := by
  induction t generalizing lo with
  | vertex b => cases x; exact congrArg data (Nat.add_zero lo).symm
  | join l h r il ir =>
    cases x with
    | left x => exact il lo x
    | right y =>
      change item (number data r (number data l lo).1).2 y=
        data (lo+(rank.lpack l+rank (old data r (number data l lo).1 y)))
      rw [ir]
      apply congrArg data
      exact (congrArg (fun k => k+rank (old data r (number data l lo).1 y))
        (NativeCallbackLeaves.extent data l lo)).trans (Nat.add_assoc ..)

def read (sources : Nat→Array V) (t : ClockTree) (lo : Nat)
    (u : Site (output (number data t lo).2)) : Option V :=
  let pos := NativePocketOrigin.find Slot.tree (number data t lo).2 none u
  let leaf := old data t lo pos.1
  (sources (lo+rank leaf))[rank pos.2]?

theorem named (sources : Nat→Array V) (label : V→NativeRoles.Address n)
    (same : ∀j,(sources j).map label=(data j).names) (t : ClockTree) (lo : Nat)
    (u : Site (output (number data t lo).2)) :
    (read data sources t lo u).map label=name (number data t lo).2 u := by
  let pos := NativePocketOrigin.find Slot.tree (number data t lo).2 none u
  change ((sources (lo+rank (old data t lo pos.1)))[rank pos.2]?).map label=
    (item (number data t lo).2 pos.1).names[rank pos.2]?
  rw [←Array.getElem?_map]
  exact congrArg (fun xs : Array (NativeRoles.Address n) => xs[rank pos.2]?)
    ((same _).trans (congrArg Slot.names (indexed data t lo pos.1)).symm)

theorem loaded (sources : Nat→Array V) (t : ClockTree) (lo : Nat) (x : Site t)
    (i : Fin (item (number data t lo).2 (NativeCallbackLeaves.anchor data t lo x)).names.size) :
    read data sources t lo (NativeCallbackLeaves.location (number data t lo).2
      (NativeCallbackLeaves.anchor data t lo x) i)=(sources (lo+rank x))[i.val]? := by
  unfold read NativeCallbackLeaves.location
  rw [NativePocketOrigin.exact]
  dsimp only
  rw [anchor,Slot.rank]

end UndirectedSSSP.NativeCallbackOrigins
