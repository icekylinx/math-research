import NativeAtomMerges

/-! Actual entrance ports in a connected defining atom. A role with a
short incidence uses its private active center. Every other role uses
its own stub. All rows either pay their concrete local join or reset at
the true cap. -/

noncomputable section

namespace UndirectedSSSP.NativeAtomPorts

open scoped NNReal
open NativeLocalCenters (Occurrence Defining Link center stub number)
open NativeOldRegistration (Demand)
open NativeRoles (Address)
open NativeCappedForest (ClockTree)
open NativeAtomMerges (loc roots)
open OrderedCuts (Hierarchy Location permits)
open MarkTree (Site)
open Bottleneck (Path)

variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q → Address n} {K factor : ℝ≥0}

def StubArc (rows : List (Defining g ports K)) (i j : Fin q) : Prop :=
  ∃ e∈rows, (e.fromPort=i ∧ e.toPort=j) ∨ (e.fromPort=j ∧ e.toPort=i)

structure Atom (g : HardeningPipeline.Geometry es p) (ports : Fin q → Address n) (K factor : ℝ≥0) where
  rows : List (Occurrence g ports factor)
  stubs : List (Defining g ports K)
  anchor : Fin q
  spanning : ∀ i, Path (StubArc stubs) anchor i

variable (one : 1≤K) (ε cap : ℝ≥0) (a : Atom g ports K factor)

def Atom.shortRows := NativeCenterWords.short (ε:ℝ) (ε/5) cap a.rows
def Atom.plan := NativeCenterWords.plan one (ε:ℝ) (a.shortRows ε cap) a.stubs
def Atom.point (i : Fin q) : NativeLocalCenters.Point q :=
  if (NativeCenterWords.activeMask (a.shortRows ε cap)).get i then center i else stub i

def Atom.location (x : NativeLocalCenters.Point q) := loc (ε/5) (a.plan one ε cap) (number x)
def Atom.root := (a.location one ε cap (stub a.anchor)).tree
def Atom.tree := roots (ε/5) (a.plan one ε cap) (a.root one ε cap)

private theorem same (rate : ℝ≥0) (ls : List (Link g ports K)) {e : Link g ports K}
    (mem : e∈ls) : (loc rate ls (number e.tail)).tree=(loc rate ls (number e.head)).tree := by
  obtain ⟨i,valid,atIndex⟩ := List.mem_iff_getElem.1 mem
  obtain rfl := atIndex
  exact (NativeAtomMerges.physical_row rate ls ⟨i,valid⟩ le_rfl).1

theorem Atom.stub_root (i : Fin q) : (a.location one ε cap (stub i)).tree = a.root one ε cap := by
  have along {src dst : Fin q} (path : Path (StubArc a.stubs) src dst) :
      (a.location one ε cap (stub dst)).tree=(a.location one ε cap (stub src)).tree := by
    induction path with
    | nil => rfl
    | @cons x y z edge _ ih =>
      obtain ⟨e,mem,direction⟩ := edge
      have inPlan : e.link ∈ a.plan one ε cap :=
        List.mem_append_right _ (List.mem_map.mpr ⟨e,mem,rfl⟩)
      have bridge := same (ε/5) _ inPlan
      rcases direction with ⟨left,right⟩ | ⟨left,right⟩
      · have eq : (a.location one ε cap (stub x)).tree=(a.location one ε cap (stub y)).tree := by
          simpa only [Atom.location,Defining.link,left,right] using bridge
        exact ih.trans eq.symm
      · have eq : (a.location one ε cap (stub y)).tree=(a.location one ε cap (stub x)).tree := by
          simpa only [Atom.location,Defining.link,left,right] using bridge
        exact ih.trans eq

  exact along (a.spanning i)

theorem Atom.point_root (i : Fin q) : (a.location one ε cap (a.point ε cap i)).tree = a.root one ε cap := by
  unfold Atom.point
  split
  · rename_i active
    have present : i∈NativeCenterWords.active (a.shortRows ε cap) :=
      (NativeCenterWords.active_exact _ _).2 ((NativeCenterWords.activeMask_exact _ _).1 active)
    have stored : (NativeLocalCenters.shoulder one i : Link g ports K) ∈ a.plan one ε cap :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,present,rfl⟩))
    exact (same (ε/5) _ stored).trans (a.stub_root one ε cap i)
  · exact a.stub_root one ε cap i

private def atRoot {F : Nat → ClockTree} (x : Location F) {r : Nat} (eq : x.tree=r) : Site (F r) :=
  Eq.ndrec (motive := fun j => Site (F j)) x.site eq

/-- All old stubs and all real incidence points are in this one true
atom root. The transport merely identifies its computed root number. -/
def Atom.address (i : Fin q) : Site (a.tree one ε cap) :=
  atRoot (a.location one ε cap (a.point ε cap i)) (a.point_root one ε cap i)

theorem Atom.positive : CompleteNativeGrid.PositiveWidths (a.tree one ε cap) := NativeAtomMerges.positive _
theorem Atom.shape : Hierarchy (a.tree one ε cap) := NativeAtomMerges.shape _ _ _

private theorem in_root {F : Nat → ClockTree} {x y : Location F} {r : Nat}
    (rx : x.tree=r) (ry : y.tree=r) {fee : ℝ} (paid : NativeOldRegistration.test fee x y=true) :
    permits fee (atRoot x rx) (atRoot y ry) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  change i=r at rx
  change j=r at ry
  subst i
  subst j
  unfold NativeOldRegistration.test at paid
  rw [dite_eq_left rfl] at paid
  exact (NativeOldRegistration.localTest_exact _ _ _).1 paid

theorem Atom.short_paid (fl : 1≤factor) (e : Occurrence g ports factor) (member : e ∈ a.shortRows ε cap) :
    permits (e.demand.fee ε factor (NativeRoles.table g)) (a.address one ε cap e.fromPort) (a.address one ε cap e.toPort) := by
  obtain ⟨i,valid,read⟩ := List.mem_iff_getElem.1 member
  have atIndex : (a.shortRows ε cap)[(⟨i,valid⟩ : Fin (a.shortRows ε cap).length)]=e := read
  have left : a.point ε cap e.fromPort=center e.fromPort := by
    have on := (NativeCenterWords.activeMask_exact (a.shortRows ε cap) e.fromPort).2 ⟨e,member,.inl rfl⟩
    simp [Atom.point,on]
  have right : a.point ε cap e.toPort=center e.toPort := by
    have on := (NativeCenterWords.activeMask_exact (a.shortRows ε cap) e.toPort).2 ⟨e,member,.inr rfl⟩
    simp [Atom.point,on]
  have paid := (NativeAtomMerges.short_paid one ε fl (a.shortRows ε cap) a.stubs ⟨i,valid⟩).2
  rw [atIndex] at paid
  apply in_root (a.point_root one ε cap e.fromPort) (a.point_root one ε cap e.toPort)
  simpa only [left,right,Atom.location,Atom.plan] using paid

/-- This is the short/reset disjunction consumed by a capped graft. The
membership test uses the row's actual support, keeping equality at the
long-reset boundary. -/
theorem Atom.classify (fl : 1≤factor) (e : Occurrence g ports factor) (member : e∈a.rows) :
    permits (e.demand.fee ε factor (NativeRoles.table g)) (a.address one ε cap e.fromPort) (a.address one ε cap e.toPort) ∨
    (cap:ℝ) ≤ e.demand.fee ε factor (NativeRoles.table g) := by
  by_cases short : (ε/5)*NativeDemandWords.support g ε factor e.demand < cap
  · exact .inl (a.short_paid one ε cap fl e ((NativeCenterWords.short_exact ..).2 ⟨member,short⟩))
  · have large : cap≤(ε/5)*NativeDemandWords.support g ε factor e.demand := le_of_not_gt short
    have charge := NativeBaseForest.fee g ε ε.coe_nonneg factor fl e.demand
    change (ε:ℝ)*(NativeDemandWords.support g ε factor e.demand:ℝ)/5 ≤ _ at charge
    have B : (cap:ℝ)≤((ε:ℝ)/5)*(NativeDemandWords.support g ε factor e.demand:ℝ) := by exact_mod_cast large
    exact .inr (by linarith only [charge,B])

end UndirectedSSSP.NativeAtomPorts
