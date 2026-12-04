import NativeCallbackVolume
import NativeVirtualRosters

/-! Compile the matched light exits of a compressed body tree against the shared
physical root's live frames. Suppressed unary chains consume no callback probes.
The two stored offsets select a small local donor and its actual old ancestor. -/

noncomputable section
namespace UndirectedSSSP.NativeCompressedHooks

open MarkTree (Site)
open NativeVirtualTree (View)
open NativeClockLCA (size)
open NativePassiveDeltas (leaves)
open NativeCutPatches (Path index)
open NativeCutTable (Face fromCell)
open NativeFrameRun (Frames)
open NativeMatchRows (Match)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Hook where
  group : Match
  frame : Nat

private def forkWalk {l r : MarkTree.Tree ℝ} {w : ℝ} (left : Site l → List Hook) (right : Site r → List Hook) :
    Site (.join l w r) → List Hook
  | .left x => left x
  | .right x => right x

/-- Compile a role's row. `physical` counts Euler slots in the old tree and
`donor` counts slots in the compressed tree. The rank interval counts retained
leaves. The row is installed once at the registered real address. -/
def walk : {g : MarkTree.Tree ℝ} → (v : View g) → Site v.tree → Nat → Nat → Nat → List Hook
  | _,.leaf _,_,_,_,_ => []
  | _,.left v,x,physical,donor,lo => walk v x (physical+1) donor lo
  | .join l _ _,.right v,x,physical,donor,lo => walk v x (physical+size l+2) donor lo
  | .join l _ _,.fork a b,x,physical,donor,lo =>
    let count := lo+leaves a.tree
    let frame := physical+size l+1
    let slot := donor+size a.tree+1
    let heavy := decide (leaves b.tree≤leaves a.tree)
    forkWalk (fun child =>
      let rest := walk a child (physical+1) (donor+1) lo
      if heavy then rest else ⟨⟨slot,(lo,count)⟩,frame⟩ :: rest) (fun child =>
      let rest := walk b child (physical+size l+2) (donor+size a.tree+2) count
      if heavy then ⟨⟨slot,(count,count+leaves b.tree)⟩,frame⟩ :: rest else rest) x

theorem local_route {g : MarkTree.Tree ℝ} (v : View g) (x : Site v.tree) (physical donor lo : Nat) :
    (walk v x physical donor lo).map Hook.group=NativeMatchRows.route (index v.tree) x donor lo := by
  induction v generalizing physical donor lo with
  | leaf => cases x; rfl
  | left v ih => exact ih x (physical+1) donor lo
  | @right l _ _ v ih => exact ih x (physical+size l+2) donor lo
  | @fork l r w a b il ir =>
    cases x <;> by_cases heavy : leaves b.tree≤leaves a.tree <;>
      simp [walk,forkWalk,NativeMatchRows.route,View.tree,index,NativeCutTable.extent_exact,NativeCutPatches.Width.exact_count,
        heavy,il,ir]

theorem row_length {g : MarkTree.Tree ℝ} (v : View g) (x : Site v.tree) (physical donor lo : Nat) :
    (walk v x physical donor lo).length≤(leaves v.tree).log2 := by
  have row := congrArg List.length (local_route v x physical donor lo)
  have light := congrArg List.length (NativeMatchRows.light_exits (index v.tree) x donor lo)
  simp only [List.length_map] at row light
  exact row ▸ light ▸ NativeWarmPaths.light_count _ _ _

/-- At an observation of a registered old leaf, every stored physical slot
holds an ancestor cell from this visit, including open/closed endpoint data. -/
theorem actual_frame {g : MarkTree.Tree ℝ} (v : View g) (x : Site v.tree) (p : Path g)
    (atSite : p.site=v.site x) (physical donor lo : Nat) (data : Array Face) (active : Frames p physical data)
    (h : Hook) (present : h∈walk v x physical donor lo) : ∃ cell : NativeCuts.Slice ℝ, data[h.frame]?=some (fromCell cell) := by
  induction v generalizing physical donor lo with
  | leaf => cases x; contradiction
  | left v ih =>
    cases p with
    | left c wl wr sub =>
      exact ih x sub (Site.left.inj atSite) _ _ _ active.2 present
    | right => contradiction
  | @right l r w v ih =>
    cases p with
    | left => contradiction
    | right c wl wr sub =>
      have right := active.2
      rw [NativeCutTable.extent_exact] at right
      exact ih x sub (Site.right.inj atSite) _ _ _ right present
  | @fork l r w a b il ir =>
    cases x with
    | left x =>
      cases p with
      | right => contradiction
      | left cell wl wr sub =>
        have same : sub.site=a.site x := Site.left.inj atSite
        by_cases heavy : leaves b.tree≤leaves a.tree
        · apply il x sub same _ _ _ active.2
          simpa [walk,forkWalk,heavy] using present
        · simp [walk,forkWalk,heavy] at present
          rcases present with rfl | tail
          · exact ⟨cell,by simpa only [NativeCutTable.extent_exact] using active.1⟩
          · exact il x sub same _ _ _ active.2 tail
    | right x =>
      cases p with
      | left => contradiction
      | right cell wl wr sub =>
        have same : sub.site=b.site x := Site.right.inj atSite
        have live := active.2
        rw [NativeCutTable.extent_exact] at live
        by_cases heavy : leaves b.tree≤leaves a.tree
        · simp [walk,forkWalk,heavy] at present
          rcases present with rfl | tail
          · exact ⟨cell,by simpa only [NativeCutTable.extent_exact] using active.1⟩
          · exact ir x sub same _ _ _ live tail
        · apply ir x sub same _ _ _ live
          simpa [walk,forkWalk,heavy] using present

end UndirectedSSSP.NativeCompressedHooks
