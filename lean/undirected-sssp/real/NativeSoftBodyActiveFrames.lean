import NativeNumericalIndexCost
import NativeSoftBodyFrameRead

/-! A retained descent writes the two tagged faces upon entering each
native branch and the terminal face when it visits the observer. The
observer's numerical offset is advanced alongside the cached child widths. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyActiveFrames
open NativeCutPatches (Path)
open NativeCutTable (Face paint)
open NativeClockLCA (offset size)
open NativeClockMachine (Frame)
open NativeColdTerminal (Route)
open MarkTree (Site)
open NativeCuts (Cut)

structure Source (g : MarkTree.Tree ℝ) where
  index : NativeSoftBodyEulerQueries.Index
  exact : index=NativeSoftBodyEulerQueries.build g

def source (g : MarkTree.Tree ℝ) : Source g := ⟨(NativeNumericalIndexCost.build g).index,NativeNumericalIndexCost.exact _⟩

structure Position (full t : MarkTree.Tree ℝ) extends NativeCappedPatchedPaths.Position full t where
  base : Nat
  data : Array Face
  prior : Array Face
  room : size full≤prior.size
  aligned : ∀(p : Path t),paint p base data=paint (frame.wrap p) 0 prior
  atSite : ∀(p : Path t),base+offset p.site=offset (frame.wrap p).site

def Position.native (p : Position full t) := p.toPosition.native

def origin (g : MarkTree.Tree ℝ) (source : Source g) : Position g g :=
  let blank := Array.replicate source.index.samples.size (⟨⟨0,false⟩,⟨0,false⟩,0⟩ : Face)
  ⟨NativeCappedPatchedPaths.origin g,0,blank,blank,by
    simp [blank,source.exact,NativeSoftBodyEulerQueries.build,NativeSoftBodyEulerWords.emit_exact,NativeClockLCA.length],fun _ => rfl,fun _ => Nat.zero_add _⟩

def Position.left (f : Frame w) (p : Position full (.join l w r)) : Position full l := by
  obtain ⟨⟨idx,frame⟩,base,data,prior,room,aligned,atSite⟩ := p
  cases idx with
  | node lw rw li ri =>
    exact ⟨⟨li,frame.left f.slice lw rw⟩,base+1,NativeCutTable.enter data base lw f.slice,prior,room,
      fun q => aligned (.left f.slice lw rw q),fun q => by
        have h := atSite (.left f.slice lw rw q)
        simpa only [NativePatchedRun.Frame.left,Path.site,offset,Nat.add_assoc] using h⟩

def Position.right (f : Frame w) (p : Position full (.join l w r)) : Position full r := by
  obtain ⟨⟨idx,frame⟩,base,data,prior,room,aligned,atSite⟩ := p
  cases idx with
  | node lw rw li ri =>
    exact ⟨⟨ri,frame.right f.slice lw rw⟩,base+NativeCutTable.extent lw+2,NativeCutTable.enter data base lw f.slice,prior,room,
      fun q => aligned (.right f.slice lw rw q),fun q => by
        have h := atSite (.right f.slice lw rw q)
        simpa only [NativePatchedRun.Frame.right,Path.site,offset,Nat.add_assoc,NativeCutTable.extent_exact] using h⟩

theorem Position.left_native (f : Frame w) (p : Position full (.join l w r)) : (p.left f).native=p.native.left f := by
  obtain ⟨⟨idx,frame⟩,rest⟩ := p
  cases idx;rfl

theorem Position.right_native (f : Frame w) (p : Position full (.join l w r)) : (p.right f).native=p.native.right f := by
  obtain ⟨⟨idx,frame⟩,rest⟩ := p
  cases idx;rfl

def down (f : Frame w) : Route w t sub → Position full t → Position full sub
  | .here _,p => p
  | .left r,p => (down f r p).left f
  | .right r,p => (down f r p).right f

theorem down_exact (f : Frame w) (r : Route w t sub) (p : Position full t) :
    (down f r p).native=NativeColdTerminal.descend f r p.native := by
  induction r with
  | here => rfl
  | left _ ih => rw [down,Position.left_native,ih];rfl
  | right _ ih => rw [down,Position.right_native,ih];rfl

structure Snapshot where
  address : Nat
  frames : Array Face

def observe (p : Position full (.vertex b)) (cut : Cut ℝ) : Snapshot := ⟨p.base,NativeCutTable.leaf p.data p.base cut⟩

def read (idx : NativeSoftBodyEulerQueries.Index) (s : Snapshot) (target : Nat) (fallback : Cut ℝ) :=
  let owner := (NativeSoftBodyEulerQueries.query idx s.address target).ownerSlot
  (NativeCutTable.read s.frames owner s.address target).getD fallback

theorem actual (src : Source full) (p : Position full (.vertex b)) (cut : Cut ℝ) (y : Site full) :
    read src.index (observe p cut) (offset y) cut=p.native.lift (fun _ => cut) y := by
  let path := NativeCappedPatchedPaths.leaf p.toPosition cut
  have observer : p.base=offset path.site := by simpa only [path,NativeCappedPatchedPaths.leaf,Path.site,offset,Nat.add_zero] using p.atSite (.leaf b cut)
  have painted : NativeCutTable.leaf p.data p.base cut=paint path 0 p.prior := p.aligned (.leaf b cut)
  have exact := NativeCutTable.paint_read path y 0 p.prior (Nat.zero_add _ ▸ p.room)
  simp only [Nat.zero_add] at exact
  unfold read
  simp only [observe,src.exact,observer,NativeSoftBodyEulerQueries.query_exact,NativeSoftBodyEulerWords.name,
    Nat.zero_add,NativeSoftBodyFrameRead.indexed]
  rw [←observer,painted,observer,exact]
  exact congrFun (NativeCappedPatchedPaths.leaf_cuts p.toPosition cut) y

end UndirectedSSSP.NativeSoftBodyActiveFrames
