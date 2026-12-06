import NativeAssignedStableForks
import NativeGraftContainerOrigins

/-! Decompose a source-shell fork into an exterior branch or a unique
pocket site and an intrinsic atom position. At an atom fork all actual
names arrive through precisely that pocket. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedBuriedForks
open NativeZeroGraft (Shell plain item)
open NativeGraftPlateauOrigins (Fork Contains width whereAt)
open NativeGraftContainerOrigins (address)
open NativeAssignedStableForks (Stable)
open NativeCappedForest (ClockTree)
open NativePlateauHosts (promote)
open AffordablePlacement (Container)
open MarkTree (Site)
variable {A : Type*} {patch : A→ClockTree}

def buried : (s : Shell A)→(x : Site (plain s))→Container (patch (item s x))→Fork patch s
  | .pocket _,.vertex _,d => .inner d
  | .branch l _ _,.left x,d => .left (buried l x d)
  | .branch _ _ r,.right x,d => .right (buried r x d)

def Exterior : {s : Shell A}→Fork patch s→Prop
  | _,.inner _ => False
  | _,.top => True
  | _,.left f | _,.right f => Exterior f

theorem source {s : Shell A} (f : Fork patch s) :
    Exterior f ∨ ∃x d,f=buried s x d := by
  induction f with
  | inner d => exact .inr ⟨.vertex false,d,rfl⟩
  | top => exact .inl trivial
  | left f ih =>
    rcases ih with on|⟨x,d,same⟩
    · exact .inl on
    · exact .inr ⟨.left x,d,congrArg Fork.left same⟩
  | right f ih =>
    rcases ih with on|⟨x,d,same⟩
    · exact .inl on
    · exact .inr ⟨.right x,d,congrArg Fork.right same⟩

theorem intrinsic (s : Shell A) (x : Site (plain s)) (d : Container (patch (item s x))) :
    width (buried s x d)=d.height ∧ (Stable (buried s x d) ↔ promote d=d) := by
  induction s with
  | pocket a => cases x;exact ⟨rfl,Iff.rfl⟩
  | branch l w r il ir => cases x with
    | left x => exact il x d
    | right x => exact ir x d

theorem pocket (s : Shell A) (x v : Site (plain s)) (d : Container (patch (item s x)))
    (y : Site (patch (item s v))) (inFork : Contains (buried s x d) v y) : v=x := by
  induction s with
  | pocket a => cases x;cases v;rfl
  | branch l w r il ir =>
    cases x with
    | left x =>
      cases v with
      | left v => exact congrArg Site.left (il x v d y inFork)
      | right => exact False.elim inFork
    | right x =>
      cases v with
      | left => exact False.elim inFork
      | right v => exact congrArg Site.right (ir x v d y inFork)

theorem holds (s : Shell A) (x : Site (plain s)) (d : Container (patch (item s x))) (y : Site (patch (item s x))) :
    Contains (buried s x d) x y ↔ d.Holds y := by
  induction s with
  | pocket a => cases x;rfl
  | branch l w r il ir =>
    cases x with
    | left x => exact il x d y
    | right x => exact ir x d y

def «prefix» : {s : Shell A}→Site (plain s)→List Bool
  | .pocket _,.vertex _ => []
  | .branch l _ _,.left x => false::«prefix» (s:=l) x
  | .branch _ _ r,.right x => true::«prefix» (s:=r) x

private theorem capped (h : ℝ) {t : ClockTree} (c : Container t) :
    address (NativeGraftPlateauOrigins.capNode h c)=address c := by
  induction c with
  | here => rfl
  | left c ih => exact congrArg (false :: ·) ih
  | right c ih => exact congrArg (true :: ·) ih

theorem location (s : Shell A) (x : Site (plain s)) (d : Container (patch (item s x))) (b : Option ℝ) :
    address (whereAt (buried s x d) b)=«prefix» (s:=s) x++address d := by
  induction s generalizing b with
  | pocket a =>
    cases x
    cases b with
    | none => rfl
    | some h => exact capped h d
  | branch l w r il ir =>
    cases x with
    | left x => exact congrArg (false :: ·) (il x d _)
    | right x => exact congrArg (true :: ·) (ir x d _)

end UndirectedSSSP.NativeAssignedBuriedForks
