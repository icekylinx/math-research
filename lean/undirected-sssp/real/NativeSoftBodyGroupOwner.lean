import NativeSoftBodyGroupPacket
import NativeCappedFrameOwners

/-! Resolve the clock of a warm branch from the indexed physical
frame-owner directory. Equal-unit joins inherit the active ancestor's
packet, even if several are suppressed in the compressed view. -/
namespace UndirectedSSSP.NativeSoftBodyGroupOwner
open NativeClockLCA (size)
open NativeColdGeometry (View)
open NativeSoftBodyGroupPacket (Inside)
open NativeSoftBodyPacketAncestry (signs)
open NativeGroupLookup (box)
open NativeGroupCuts (Group)
open NativeCutPatches (Index)
open MarkTree (Site)

def owner : {p : Option ℝ}→{t : MarkTree.Tree ℝ}→View A p t→Group t→Nat→Nat
  | _,_,.quiet _,_,parent => parent
  | _,_,.clock _ _ _ id _ _ _,.first,_ | _,_,.clock _ _ _ id _ _ _,.last,_ => id
  | _,_,.clock _ _ _ id _ a _,.left g,_ => owner a g id
  | _,_,.clock _ _ _ id _ _ b,.right g,_ => owner b g id
  | _,_,.share ..,.first,parent | _,_,.share ..,.last,parent => parent
  | _,_,.share _ _ _ a _,.left g,parent => owner a g parent
  | _,_,.share _ _ _ _ b,.right g,parent => owner b g parent

theorem read {data : Array Nat} (v : View A mode t) (g : Group t) (x : Site t) (h : Inside g x)
    (live : (signs v x).2=true) (idx : Index t) (addr parent : Nat)
    (ok : NativeCappedFrameOwners.Correct v addr parent data) :
    data[(box g idx addr).middle]?=some (owner v g parent) := by
  induction v generalizing addr parent with
  | quiet => contradiction
  | real => cases g
  | @clock mode l r w pos span id band a b il ir | @share l r w id band a b il ir =>
    cases idx with
    | node lw rw li ri =>
      cases g with
      | first | last => simpa only [box,NativeCutTable.extent_exact,owner] using ok.1
      | left child =>
        cases x with
        | right => contradiction
        | left y => exact il child y h live li _ _ ok.2.1
      | right child =>
        cases x with
        | left => contradiction
        | right y => simpa only [box,owner,NativeCutTable.extent_exact] using ir child y h live ri _ _ ok.2.2

def carried (tag : Option ℝ) (parent : Nat) (path : List (Nat×ℝ)) :=
  ∀w,tag=some w→(parent,w)∈path

/-- The storing packet has the precise annotated unit at that branch
on every registered inside leaf. -/
theorem width (v : View A mode t) (g : Group t) (x : Site t) (inside : Inside g x)
    (live : (signs v x).2=true) (parent : Nat) (past : List (Nat×ℝ)) (old : carried mode parent past) :
    (owner v g parent,NativeWarmHook.pitch g)∈past++(signs v x).1 := by
  induction v generalizing parent past with
  | quiet => contradiction
  | real => cases g
  | @clock mode l r w pos span id band a b il ir =>
    have valid : carried (some w) id (past++[(id,w)]) := by
      intro u eq;obtain rfl := Option.some.inj eq;simp
    cases g with
    | first | last => cases x <;> exact List.mem_append_right _ List.mem_cons_self
    | left g =>
      cases x with
      | right => contradiction
      | left y =>
        simpa only [owner,NativeWarmHook.pitch,signs,List.append_assoc,List.singleton_append] using il g y inside live id _ valid
    | right g =>
      cases x with
      | left => contradiction
      | right y =>
        simpa only [owner,NativeWarmHook.pitch,signs,List.append_assoc,List.singleton_append] using ir g y inside live id _ valid
  | @share l r w id band a b il ir =>
    cases g with
    | first | last => exact List.mem_append_left _ (old w rfl)
    | left g =>
      cases x with
      | right => contradiction
      | left y => exact il g y inside live parent past old
    | right g =>
      cases x with
      | left => contradiction
      | right y => exact ir g y inside live parent past old

theorem upper {read : Nat → Option A} {reserve : Nat → ℝ} {id pos parent : Nat}
    (v : View A mode t) (valid : NativeColdRegistration.Valid read reserve id pos v) (earlier : parent≤id)
    (g : Group t) (x : Site t) (inside : Inside g x) (live : (signs v x).2=true) :
    parent≤owner v g parent ∧ ∀j∈NativeSoftBodyGroupPacket.chain v g,j≤owner v g parent := by
  induction v generalizing id pos parent with
  | quiet => contradiction
  | real => cases g
  | @clock mode l r w positive span num band a b il ir =>
    obtain rfl := valid.1
    cases g with
    | first | last => exact ⟨earlier,by simp [NativeSoftBodyGroupPacket.chain,owner]⟩
    | left g =>
      cases x with
      | right => contradiction
      | left y =>
        obtain ⟨before,rest⟩ := il valid.2.2.2.2.1 (Nat.le_succ _) g y inside live
        exact ⟨earlier.trans before,fun j mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ before) (rest j)⟩
    | right g =>
      cases x with
      | left => contradiction
      | right y =>
        obtain ⟨before,rest⟩ := ir valid.2.2.2.2.2 (show num≤num+1+NativeClockBlueprint.size l by omega) g y inside live
        exact ⟨earlier.trans before,fun j mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ before) (rest j)⟩
  | @share l r w num band a b il ir =>
    cases g with
    | first | last => exact ⟨le_rfl,by simp [NativeSoftBodyGroupPacket.chain]⟩
    | left g =>
      cases x with
      | right => contradiction
      | left y => exact il valid.2.2.1 (earlier.trans (Nat.le_succ _)) g y inside live
    | right g =>
      cases x with
      | left => contradiction
      | right y => exact ir valid.2.2.2 (by omega) g y inside live

theorem root (v : View A none t) (g : Group t) (x : Site t) (inside : Inside g x) (live : (signs v x).2=true) :
    let num := owner v g 0
    let dir := NativeCappedFrameOwners.build v (NativeCutPatches.index t)
    dir[(box g (NativeCutPatches.index t) 0).middle]?=some num ∧ (num,NativeWarmHook.pitch g)∈(signs v x).1 :=
  ⟨read v g x inside live _ 0 0 (NativeCappedFrameOwners.valid v _),width v g x inside live 0 [] (by simp [carried])⟩

end UndirectedSSSP.NativeSoftBodyGroupOwner
