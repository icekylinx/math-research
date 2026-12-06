import NativeAssignedRegularBank

/-! Recover a typed callback by direct lookup in a stored page of new
physical leaves. The page pointer and the leaf slot are precisely the
two integer words emitted by the assigned first adjustment. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularLocations
open NativeCappedForest (ClockTree)
open NativeAssignedRegularBank (Page)
open MarkTree (Site)
open OrderedCuts (Location original rank)
variable {c : Nat} (pages : Vector Page c) (outside : Nat→ClockTree)

def trees (i : Nat) : ClockTree :=
  if ok : i<c then (pages.get ⟨i,ok⟩).output.tree else outside i

theorem inside (i : Fin c) : trees pages outside i.val=(pages.get i).output.tree := by
  rw [trees,dite_eq_left i.isLt]

def selected (i : Fin c) (k : Nat) (fallback : Unit→Location (trees pages outside)) : Location (trees pages outside) :=
  match (pages.get i).leaves[k]? with
  | none => fallback ()
  | some leaf => ⟨i.val,(inside pages outside i).symm ▸ leaf⟩

def locate (xy : Nat×Nat) (fallback : Unit→Location (trees pages outside)) : Location (trees pages outside) :=
  if ok : xy.1<c then selected pages outside ⟨xy.1,ok⟩ xy.2 fallback else fallback ()

private theorem castRank {s t : ClockTree} (eq : s=t) (x : Site s) : rank (eq ▸ x : Site t)=rank x := by
  cases eq;rfl

private theorem roundtrip {s t : ClockTree} (eq : s=t) (x : Site s) : (eq.symm ▸ (eq ▸ x : Site t) : Site s)=x := by
  cases eq;rfl

theorem found (i : Fin c) (x : Site (trees pages outside i.val)) (fallback : Unit→Location (trees pages outside)) :
    selected pages outside i (rank x) fallback=⟨i.val,x⟩ := by
  let align := inside pages outside i
  let x' : Site (pages.get i).output.tree := align ▸ x
  have saved := (pages.get i).leaf_exact x'
  rw [show rank x'=rank x from castRank align x] at saved
  rw [selected,saved]
  exact congrArg (Location.mk i.val) (roundtrip align x)

theorem exact_location (xy : Nat×Nat) (f : Unit→Location (trees pages outside)) (eq : xy=original (f ())) :
    locate pages outside xy f=f () := by
  rw [eq]
  generalize answer : f ()=p
  obtain ⟨r,x⟩ := p
  unfold locate
  change (if h : r<c then selected pages outside ⟨r,h⟩ (rank x) f else f ())=_
  split
  · exact found pages outside _ _ f
  · exact answer

end UndirectedSSSP.NativeAssignedRegularLocations
