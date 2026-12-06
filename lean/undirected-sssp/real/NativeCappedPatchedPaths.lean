import NativeCappedKernel
import NativePatchedRun

/-! The capped interpreter descends a packed equal-width route using
the precomputed physical child sizes. At a real terminal, its resulting
patch program writes exactly the native cut at every root site. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedPatchedPaths
open NativeClockMachine (Frame)
open NativeColdTerminal (Route)
open NativeCutPatches (Index Path)
open MarkTree (Site)

structure Position (full t : MarkTree.Tree ℝ) where
  widths : Index t
  frame : NativePatchedRun.Frame full t

def Position.native (pos : Position full t) : NativeClockPhysical.Path full t :=
  ⟨pos.frame.view.embed,pos.frame.view.cuts⟩

def origin (t : MarkTree.Tree ℝ) : Position t t := ⟨NativeCutPatches.index t,.origin t⟩

def Position.left (f : Frame w) (pos : Position full (.join l w r)) : Position full l :=
  match pos.widths with
  | .node lw rw li _ => ⟨li,pos.frame.left f.slice lw rw⟩

def Position.right (f : Frame w) (pos : Position full (.join l w r)) : Position full r :=
  match pos.widths with
  | .node lw rw _ ri => ⟨ri,pos.frame.right f.slice lw rw⟩

theorem Position.left_native (f : Frame w) (pos : Position full (.join l w r)) :
    (pos.left f).native=pos.native.left f := by
  obtain ⟨idx,frame⟩ := pos
  cases idx
  rfl

theorem Position.right_native (f : Frame w) (pos : Position full (.join l w r)) :
    (pos.right f).native=pos.native.right f := by
  obtain ⟨idx,frame⟩ := pos
  cases idx
  rfl

def down (f : Frame w) : Route w g sub → Position full g → Position full sub
  | .here _,p => p
  | .left r,p => (down f r p).left f
  | .right r,p => (down f r p).right f

theorem down_exact (f : Frame w) (r : Route w g sub) (p : Position full g) :
    (down f r p).native=NativeColdTerminal.descend f r p.native := by
  induction r with
  | here => rfl
  | left _ ih => rw [down,Position.left_native,ih];rfl
  | right _ ih => rw [down,Position.right_native,ih];rfl

def leaf (p : Position full (.vertex b)) (cut : NativeCuts.Cut ℝ) : Path full := p.frame.wrap (.leaf b cut)

theorem leaf_site (p : Position full (.vertex b)) (cut : NativeCuts.Cut ℝ) : (leaf p cut).site=p.native.embed (.vertex b) :=
  p.frame.site_exact _

theorem leaf_cuts (p : Position full (.vertex b)) (cut : NativeCuts.Cut ℝ) : (leaf p cut).cuts=p.native.lift (fun _ => cut) :=
  p.frame.cuts_exact _

end UndirectedSSSP.NativeCappedPatchedPaths
