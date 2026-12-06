import NativeCappedFrameOwners
import NativeCappedPatchedPaths

/-! One shared RMQ and two indexed word reads select a ticket's tagged
deadline from the current packed clock frames. A collapsed binary
wrapper never needs its own dynamic frame write. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedFrameQuery
open NativeCutTable (Face fromCell)
open NativeColdGeometry (View)
open NativeCutPatches (Path)
open NativeCuts (Cut)
open NativeClockLCA (offset size)
open NativeFrameIndex (slot)
open NativeCappedFrameOwners (Correct Table)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def word (directory : Table) (frames : Array Face) (i : Nat) := directory[i]?.bind (fun j => frames[j]?)

def compareAt (get : Nat→Option Face) (i observer target : Nat) : Option (Cut ℝ) :=
  (get i).map fun f => if target≤observer then f.earlier else f.later

def query {t : MarkTree.Tree ℝ} (oracle : NativeClockLCA.Index t) (directory : Table)
    (frames : Array Face) (observer target : Nat) : Option (Cut ℝ) :=
  compareAt (word directory frames) (NativeClockLCA.sampleIndex oracle observer target) observer target

def Located (read : Nat→Option Face) : {t : MarkTree.Tree ℝ}→Path t→Nat→Prop
  | _,.leaf _ c,base => read base=some ⟨c,c,c.endpoint⟩
  | .join l _ _,.left c _ _ path,base => read (base+size l+1)=some (fromCell c) ∧ Located read path (base+1)
  | .join l _ _,.right c _ _ path,base => read (base+size l+1)=some (fromCell c) ∧ Located read path (base+size l+2)

theorem lookup (get : Nat→Option Face) {t : MarkTree.Tree ℝ} (path : Path t) (base : Nat)
    (live : Located get path base) (target : Site t) :
    compareAt get (base+slot path.site target) (offset path.site) (offset target)=some (path.cuts target) := by
  induction path generalizing base with
  | leaf _ cut =>
    cases target
    change get base=some ⟨cut,cut,cut.endpoint⟩ at live
    simp [compareAt,Path.site,slot,live,Path.cuts,offset]
  | @left l r c lw rw sub ih =>
    cases target with
    | left target =>
      simpa only [Path.site,slot,offset,Path.cuts,NativeCalendarCoverage.View.left,NativeCalendarCoverage.View.identity,
        PhysicalBusiness.leftView,PhysicalBusiness.rightView,id_eq,compareAt,Nat.add_le_add_iff_left,Nat.add_assoc] using ih (base+1) live.2 target
    | right target =>
      have side : ¬size l+2+offset target≤1+offset sub.site := by have := NativeClockLCA.offset_lt sub.site;omega
      simp only [Path.site,slot,offset,compareAt,side,ite_false,Path.cuts,NativeCalendarCoverage.View.left,NativeCalendarCoverage.View.identity]
      rw [show base+(size l+1)=base+size l+1 by omega,live.1]
      rfl
  | @right l r c lw rw sub ih =>
    cases target with
    | left target =>
      have side : 1+offset target≤size l+2+offset sub.site := by have := NativeClockLCA.offset_lt target;omega
      simp only [Path.site,slot,offset,compareAt,side,ite_true,Path.cuts,NativeCalendarCoverage.View.right,NativeCalendarCoverage.View.identity]
      rw [show base+(size l+1)=base+size l+1 by omega,live.1]
      rfl
    | right target =>
      simpa only [Path.site,slot,offset,Path.cuts,NativeCalendarCoverage.View.right,NativeCalendarCoverage.View.identity,
        PhysicalBusiness.leftView,PhysicalBusiness.rightView,id_eq,compareAt,Nat.add_le_add_iff_left,Nat.add_assoc] using ih (base+size l+2) live.2 target

inductive Live {A : Type*} (frames : Array Face) : {t : MarkTree.Tree ℝ} → {p : Option ℝ} → View A p t → Path t → Nat → Prop
  | leaf {id rank parent : Nat} {b : Bool} {name : A} {p : Option ℝ} (c : Cut ℝ) (now : frames[id]?=some ⟨c,c,c.endpoint⟩) :
    Live frames (View.real (p:=p) b id rank name) (.leaf b c) parent
  | clockL {id parent : Nat} {l r : MarkTree.Tree ℝ} (cell : NativeCuts.Slice ℝ)
      {a : View A (some cell.width) l} {b : View A (some cell.width) r} {sub : Path l}
      {lw : NativeCutPatches.Width l} {rw : NativeCutPatches.Width r} {band : NativeColdGeometry.Segment} {p : Option ℝ} {pos : 0<cell.width} {reserve : ℝ} (now : frames[id]?=some (fromCell cell)) (next : Live frames a sub id) :
    Live frames (View.clock (p:=p) cell.width pos reserve id band a b) (.left cell lw rw sub) parent
  | clockR {id parent : Nat} {l r : MarkTree.Tree ℝ} (cell : NativeCuts.Slice ℝ)
      {a : View A (some cell.width) l} {b : View A (some cell.width) r} {sub : Path r}
      {lw : NativeCutPatches.Width l} {rw : NativeCutPatches.Width r} {band : NativeColdGeometry.Segment} {p : Option ℝ} {pos : 0<cell.width} {reserve : ℝ} (now : frames[id]?=some (fromCell cell)) (next : Live frames b sub id) :
    Live frames (View.clock (p:=p) cell.width pos reserve id band a b) (.right cell lw rw sub) parent
  | sharedL {id parent : Nat} {l r : MarkTree.Tree ℝ} (cell : NativeCuts.Slice ℝ)
      {a : View A (some cell.width) l} {b : View A (some cell.width) r} {sub : Path l}
      {lw : NativeCutPatches.Width l} {rw : NativeCutPatches.Width r} {band : NativeColdGeometry.Segment} (now : frames[parent]?=some (fromCell cell)) (next : Live frames a sub parent) :
    Live frames (View.share cell.width id band a b) (.left cell lw rw sub) parent
  | sharedR {id parent : Nat} {l r : MarkTree.Tree ℝ} (cell : NativeCuts.Slice ℝ)
      {a : View A (some cell.width) l} {b : View A (some cell.width) r} {sub : Path r}
      {lw : NativeCutPatches.Width l} {rw : NativeCutPatches.Width r} {band : NativeColdGeometry.Segment} (now : frames[parent]?=some (fromCell cell)) (next : Live frames b sub parent) :
    Live frames (View.share cell.width id band a b) (.right cell lw rw sub) parent

theorem located (directory : Table) (frames : Array Face) {t p} (v : View A p t) (path : Path t) (base parent : Nat)
    (table : Correct v base parent directory) (live : Live frames v path parent) :
    Located (word directory frames) path base := by
  induction live generalizing base with
  | leaf c now =>
    simp only [Correct] at table
    simp only [Located,word,table,Option.bind_some,now]
  | clockL _ now _ ih | sharedL _ now _ ih =>
    exact ⟨by unfold word;rw [table.1];exact now,ih _ table.2.1⟩
  | clockR _ now _ ih | sharedR _ now _ ih =>
    exact ⟨by unfold word;rw [table.1];exact now,ih _ table.2.2⟩

theorem actual {t : MarkTree.Tree ℝ} (v : View A none t) (idx : NativeCutPatches.Index t)
    (frames : Array Face) (path : Path t) (live : Live frames v path 0) (target : Site t) :
    query (NativeClockLCA.prepare t) (NativeCappedFrameOwners.build v idx) frames (offset path.site) (offset target)=some (path.cuts target) := by
  unfold query;rw [NativeFrameIndex.query_slot]
  simpa only [Nat.zero_add] using lookup _ path 0 (located _ frames v path 0 0 (NativeCappedFrameOwners.valid v idx) live) target

end UndirectedSSSP.NativeCappedFrameQuery
