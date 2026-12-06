import NativeGroupCuts
import NativeReceiptDispatch

/-! Constant-size physical lookup for a warm group. Inside its static branching
interval, the cached ancestor frame gives both the actual dispatch and its nominal
base. Outside, one true-LCA query with a registered representative supplies the
common cut and its own coordinate. The directory uses cached native child widths. -/

namespace UndirectedSSSP.NativeGroupLookup

open NativeCuts (Cut)
open NativeCutPatches (Index Path Visit)
open NativeCutTable (Face extent)
open NativeClockLCA (size offset)
open NativeFrameRun (Frames Snapshot Located)
open NativeGroupCuts (Group hanging)
open MarkTree (Site)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Window where
  nominal : ℝ
  cut : Cut ℝ

structure Box where
  first : Nat
  middle : Nat
  stop : Nat
  left : Bool

/-- This specification follows the branch address once during preparation.
The runtime probe receives the four cached machine words. -/
def box : {g : MarkTree.Tree ℝ} → Group g → Index g → Nat → Box
  | _,.first,.node lw rw _ _,a => ⟨a,a+extent lw+1,a+extent lw+extent rw+3,true⟩
  | _,.last,.node lw rw _ _,a => ⟨a,a+extent lw+1,a+extent lw+extent rw+3,false⟩
  | _,.left child,.node _ _ i _,a => box child i (a+1)
  | _,.right child,.node lw _ _ i,a => box child i (a+extent lw+2)

def Box.peek (b : Box) (whereAt : Nat) (data : Array Face) : Option Window :=
  if b.first ≤ whereAt ∧ whereAt < b.stop then
    data[b.middle]?.map fun f => ⟨f.nominal,if b.left || b.middle<whereAt then f.earlier else f.later⟩
  else none

def localFrame : {g : MarkTree.Tree ℝ} → Group g → Path g → Option Window
  | _,.first,.left cell .. | _,.first,.right cell .. => some ⟨cell.nominal,cell.rightCut⟩
  | _,.last,.left cell .. => some ⟨cell.nominal,NativeSchedule.lowerCut cell.lower⟩
  | _,.last,.right cell .. => some ⟨cell.nominal,cell.rightCut⟩
  | _,.left child,.left _ _ _ path | _,.right child,.right _ _ _ path => localFrame child path
  | _,.left _,.right .. | _,.right _,.left .. => none

theorem box_bounds {g : MarkTree.Tree ℝ} (a : Group g) (idx : Index g) (base : Nat) :
    base ≤ (box a idx base).first ∧ (box a idx base).stop ≤ base+size g := by
  induction a generalizing base with
  | first | last => cases idx; simp [box,size,NativeCutTable.extent_exact]; omega
  | left a ih =>
    cases idx with
    | node lw rw il ir =>
      obtain ⟨low,high⟩ := ih il (base+1)
      simp only [box,size]
      exact ⟨by omega,by omega⟩
  | right a ih =>
    cases idx with
    | node lw rw il ir =>
      obtain ⟨low,high⟩ := ih ir (base+extent lw+2)
      simp only [box,size]
      rw [NativeCutTable.extent_exact] at low high ⊢
      exact ⟨by omega,by omega⟩

/-- One interval test and one stored branch record recover the genuine current
cell; stale cached entries at branches outside the observer's path are ignored. -/
theorem peek_exact {g : MarkTree.Tree ℝ} (a : Group g) (idx : Index g) (path : Path g)
    (base : Nat) (data : Array Face) (active : Frames path base data) :
    (box a idx base).peek (base+offset path.site) data = localFrame a path := by
  induction a generalizing base with
  | @first l r w | @last l r w =>
    cases idx with
    | node lw rw il ir =>
      cases path with
      | left cell wl wr sub =>
        have inL := NativeClockLCA.offset_lt sub.site
        have seen := active.1
        rw [NativeCutTable.extent_exact] at seen
        simp only [box,Box.peek,localFrame,Path.site,offset,NativeCutTable.extent_exact]
        rw [ite_eq_left (by omega),seen]
        simp [NativeCutTable.fromCell,show ¬ base+size l+1 < base+(1+offset sub.site) by omega]
      | right cell wl wr sub =>
        have inR := NativeClockLCA.offset_lt sub.site
        have seen := active.1
        rw [NativeCutTable.extent_exact] at seen
        simp only [box,Box.peek,localFrame,Path.site,offset,NativeCutTable.extent_exact]
        rw [ite_eq_left (by omega),seen]
        simp [NativeCutTable.fromCell,show base+size l+1 < base+(size l+2+offset sub.site) by omega]
  | @left l r w a ih =>
    cases idx with
    | node lw rw il ir =>
      cases path with
      | left cell wl wr sub =>
        simpa only [box,localFrame,Path.site,offset,Nat.add_assoc] using ih il sub (base+1) active.2
      | right cell wl wr sub =>
        have bounds := (box_bounds a il (base+1)).2
        simp only [box,Box.peek,localFrame,Path.site,offset]
        rw [ite_eq_right (by omega)]
  | @right l r w a ih =>
    cases idx with
    | node lw rw il ir =>
      cases path with
      | left cell wl wr sub =>
        have bounds := (box_bounds a ir (base+extent lw+2)).1
        have endAt := NativeClockLCA.offset_lt sub.site
        simp only [box,Box.peek,localFrame,Path.site,offset]
        rw [ite_eq_right (by rw [NativeCutTable.extent_exact] at bounds ⊢; omega)]
      | right cell wl wr sub =>
        have nested := ih ir sub (base+extent wl+2) active.2
        simpa only [box,localFrame,Path.site,offset,NativeCutTable.extent_exact,Nat.add_assoc] using nested

/-- A representative for the higher LCA may be any registered site in the
group's parent interval, including either child of the addressed branch. -/
def represents : {g : MarkTree.Tree ℝ} → Group g → Site g → Prop
  | _,.first,_ | _,.last,_ => True
  | _,.left a,.left x | _,.right a,.right x => represents a x
  | _,.left _,.right _ | _,.right _,.left _ => False

theorem hanging_represents {g : MarkTree.Tree ℝ} (p : NativeWarmPaths.Spine g) (x : Site g) (a : Group g)
    (registered : hanging p x = some a) : represents a x := by
  induction p with
  | leaf => cases x; contradiction
  | left p ih =>
    cases x with
    | left x =>
      obtain ⟨child,seen,rfl⟩ := Option.map_eq_some_iff.mp registered
      exact ih x child seen
    | right x => obtain rfl := Option.some.inj registered; trivial
  | right p ih =>
    cases x with
    | left x => obtain rfl := Option.some.inj registered; trivial
    | right x =>
      obtain ⟨child,seen,rfl⟩ := Option.map_eq_some_iff.mp registered
      exact ih x child seen

private theorem fallback {g : MarkTree.Tree ℝ} (a : Group g) (path : Path g) (x : Site g) (rep : represents a x)
    (absent : localFrame a path=none) : path.cuts x = a.dispatch path := by
  induction a with
  | first | last => cases path <;> contradiction
  | left a ih =>
    cases x with
    | right => contradiction
    | left x =>
      cases path with
      | left cell wl wr path => exact ih path x rep absent
      | right => rfl
  | right a ih =>
    cases x with
    | left => contradiction
    | right x =>
      cases path with
      | right cell wl wr path => exact ih path x rep absent
      | left => rfl

theorem local_correct {g : MarkTree.Tree ℝ} (a : Group g) (path : Path g) {win : Window}
    (on : localFrame a path=some win) : win.cut=a.dispatch path := by
  induction a with
  | first | last => cases path <;> obtain rfl := Option.some.inj on <;> rfl
  | left a ih =>
    cases path with
    | left cell wl wr path => exact ih path on
    | right => contradiction
  | right a ih =>
    cases path with
    | right cell wl wr path => exact ih path on
    | left => contradiction

def lookup (oracle : NativeClockLCA.Index g) (s : Snapshot) (b : Box) (sample : Nat) : Option Window :=
  match b.peek s.address s.data with
  | some localWindow => some localWindow
  | none => (NativeCutTable.query oracle s.data s.address sample).map fun c => ⟨c.endpoint,c⟩

/-- The value read by the physical warm-master callback has the actual dispatch
cut and the correct start for its bounded cell search in both cases. -/
theorem lookup_exact {g : MarkTree.Tree ℝ} (idx : Index g) (a : Group g) (x : Site g) (rep : represents a x)
    {v : Visit g} {prior : Array Face} {s : Snapshot} (actual : Located 0 prior s v) :
    lookup (NativeClockLCA.prepare g) s (box a idx 0) (offset x) =
      some ⟨(localFrame a v.path).elim (a.dispatch v.path).endpoint Window.nominal,a.dispatch v.path⟩ := by
  have seen := peek_exact a idx v.path 0 s.data actual.frames
  rw [←actual.address] at seen
  rw [lookup,seen]
  cases here : localFrame a v.path with
  | none =>
    rw [actual.query x]
    simp [Visit.reading,fallback a v.path x rep here]
  | some frame =>
    obtain ⟨nominal,cut⟩ := frame
    have eq := local_correct a v.path here
    simpa using eq

end UndirectedSSSP.NativeGroupLookup
