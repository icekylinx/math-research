import NativeFrameIndex

/-! Physical tagged admission from the single Euler slot maintained at each entered
branch. Entering a child writes the two actual cuts once. Every subsequent true-LCA
test at a callback uses its cached leaf offsets, one RMQ, and one frame read. -/

namespace UndirectedSSSP.NativeCutTable

open MarkTree (Site)
open NativeClockLCA (size offset)
open NativeFrameIndex (slot)
open NativeCuts (Cut Slice)
open NativeCutPatches (Width Index Path Visit)
open NativeSchedule (lowerCut)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {g : MarkTree.Tree ℝ}

structure Face where
  earlier : Cut ℝ
  later : Cut ℝ
  nominal : ℝ

def fromCell (cell : Slice ℝ) : Face := ⟨cell.rightCut,lowerCut cell.lower,cell.nominal⟩

def read (data : Array Face) (index owner ticket : Nat) : Option (Cut ℝ) :=
  data[index]?.map fun f => if ticket ≤ owner then f.earlier else f.later

def extent (w : Width g) := 4*w.count-3

private theorem size_count (g : MarkTree.Tree ℝ) : size g+3 = 4*NativePassiveDeltas.leaves g := by
  induction g with
  | vertex => rfl
  | join l w r il ir => simp only [size,NativePassiveDeltas.leaves,Nat.mul_add]; omega

theorem extent_exact (w : Width g) : extent w = size g := by
  have count := size_count g
  simp only [extent,w.exact_count]
  omega

/-- Native entry uses the two cached child widths for its address arithmetic. -/
def enter (data : Array Face) (start : Nat) (left : Width l) (cell : Slice ℝ) : Array Face :=
  data.setIfInBounds (start+extent left+1) (fromCell cell)

def leaf (data : Array Face) (address : Nat) (cut : Cut ℝ) : Array Face :=
  data.setIfInBounds address ⟨cut,cut,cut.endpoint⟩

/-- Replay only the writes belonging to the active path. The live evaluator can
make each such write on entry and keep it during all contained callbacks. -/
def paint : {g : MarkTree.Tree ℝ} → Path g → Nat → Array Face → Array Face
  | _,.leaf _ cut,start,data => leaf data start cut
  | _,.left cell lw _ child,start,data => paint child (start+1) (enter data start lw cell)
  | _,.right cell lw _ child,start,data => paint child (start+extent lw+2) (enter data start lw cell)

private theorem enter_size (data : Array Face) (start : Nat) (lw : Width l) (cell : Slice ℝ) :
    (enter data start lw cell).size = data.size := Array.size_setIfInBounds ..

theorem paint_size (path : Path g) (start : Nat) (data : Array Face) :
    (paint path start data).size=data.size := by
  induction path generalizing start data with
  | leaf => exact Array.size_setIfInBounds ..
  | left _ _ _ _ ih | right _ _ _ _ ih => exact (ih _ _).trans (enter_size ..)

theorem outside (path : Path g) (start : Nat) (data : Array Face) (i : Nat)
    (other : i<start ∨ start+size g≤i) : (paint path start data)[i]?=data[i]? := by
  induction path generalizing start data with
  | leaf m c =>
    apply Array.getElem?_setIfInBounds_ne
    simp only [size] at other
    omega
  | @left l r cell lw rw child ih =>
    simp only [paint,ih _ _ (by simp only [size] at other; omega : i < start+1 ∨ start+1+size l ≤ i),enter]
    apply Array.getElem?_setIfInBounds_ne
    rw [extent_exact]
    simp only [size] at other
    omega
  | @right l r cell lw rw child ih =>
    rw [paint,ih]
    · apply Array.getElem?_setIfInBounds_ne
      rw [extent_exact]
      simp only [size] at other
      omega
    · rw [extent_exact]
      simp only [size] at other
      omega

private theorem lookup_other (data : Array Face) (start : Nat) (owner ticket : Nat) (a b : Cut ℝ)
    (within : start < data.size) :
    read (data.setIfInBounds start ⟨a,b,a.endpoint⟩) start owner ticket = some (if ticket≤owner then a else b) := by
  simp [read,Array.getElem?_setIfInBounds_self_of_lt within]

/-- A physical read of the LCA slot after entering the observed path equals the
literal tagged cut of the native interpreter, including self-address queries. -/
theorem paint_read (path : Path g) (ticket : Site g) (start : Nat) (data : Array Face) (room : start+size g ≤ data.size) :
    read (paint path start data) (start+slot path.site ticket) (offset path.site) (offset ticket) =
      some (path.cuts ticket) := by
  induction path generalizing start data with
  | leaf m c =>
    cases ticket
    change read (leaf data start c) (start+0) 0 0 = some c
    simp only [Nat.add_zero,leaf]
    exact lookup_other _ _ _ _ _ _ (by simp only [size] at room; omega)
  | @left l r cell lw rw child ih =>
    cases ticket with
    | left t =>
      have enough : start+1+size l ≤ (enter data start lw cell).size := by
        rw [enter_size]
        simp only [size] at room
        omega
      have found := ih t (start+1) (enter data start lw cell) enough
      simpa only [paint,Path.site,slot,offset,Path.cuts,NativeCalendarCoverage.View.left,
        NativeCalendarCoverage.View.identity,PhysicalBusiness.leftView,PhysicalBusiness.rightView,id_eq,read,Nat.add_le_add_iff_left,Nat.add_assoc] using found
    | right t =>
      have stays : start+1+size l ≤ start+size l+1 := by omega
      have seen := outside child (start+1) (enter data start lw cell) (start+size l+1) (.inr stays)
      have room' : start+size l+1<data.size := by simp only [size] at room; omega
      have side : ¬ size l+2+offset t ≤ 1+offset child.site := by have := NativeClockLCA.offset_lt child.site; omega
      simp only [paint,Path.site,slot,offset,read,side,↓reduceIte,Path.cuts,NativeCalendarCoverage.View.left,
        NativeCalendarCoverage.View.identity]
      rw [show start+(size l+1)=start+size l+1 by omega,seen]
      simp [enter,extent_exact,Array.getElem?_setIfInBounds_self_of_lt room',fromCell,PhysicalBusiness.leftView,lowerCut]
  | @right l r cell lw rw child ih =>
    cases ticket with
    | left t =>
      have earlier : start+size l+1 < start+extent lw+2 := by rw [extent_exact]; omega
      have seen := outside child (start+extent lw+2) (enter data start lw cell) (start+size l+1) (.inl earlier)
      have room' : start+size l+1<data.size := by simp only [size] at room; omega
      have side : 1+offset t ≤ size l+2+offset child.site := by have := NativeClockLCA.offset_lt t; omega
      simp only [paint,Path.site,slot,offset,read,side,↓reduceIte,Path.cuts,NativeCalendarCoverage.View.right,
        NativeCalendarCoverage.View.identity]
      rw [show start+(size l+1)=start+size l+1 by omega,seen]
      simp [enter,extent_exact,Array.getElem?_setIfInBounds_self_of_lt room',fromCell,PhysicalBusiness.rightView,lowerCut]
    | right t =>
      have enough : start+extent lw+2+size r ≤ (enter data start lw cell).size := by
        rw [enter_size,extent_exact]
        simp only [size] at room
        omega
      have found := ih t (start+extent lw+2) (enter data start lw cell) enough
      simpa only [paint,Path.site,slot,offset,Path.cuts,NativeCalendarCoverage.View.right,
        NativeCalendarCoverage.View.identity,PhysicalBusiness.leftView,PhysicalBusiness.rightView,id_eq,read,Nat.add_le_add_iff_left,extent_exact,Nat.add_assoc] using found

def query (oracle : NativeClockLCA.Index g) (data : Array Face) (owner ticket : Nat) : Option (Cut ℝ) :=
  read data (NativeClockLCA.sampleIndex oracle owner ticket) owner ticket

theorem query_exact (v : Visit g) (target : Site g) (data : Array Face) (room : size g ≤ data.size) :
    query (NativeClockLCA.prepare g) (paint v.path 0 data) (offset v.path.site) (offset target) =
      some (v.reading.cut target) := by
  rw [query,NativeFrameIndex.query_slot]
  simpa only [Nat.zero_add,Visit.reading] using paint_read v.path target 0 data (by simpa using room)

end UndirectedSSSP.NativeCutTable
