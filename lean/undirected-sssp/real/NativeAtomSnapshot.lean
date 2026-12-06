import NativeAtomPorts

/-! Cache the actual short rows, active-center mask, physical plan,
selected merge forest, and address table once for a local atom. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomSnapshot
open scoped NNReal
open NativeLocalCenters (Occurrence Link Point center stub number)
open NativeAtomPorts (Atom)
open NativeRoles (Address)
open NativeCappedForest (ClockTree)
open OrderedCuts (Location)
open MarkTree (Site)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}
variable (one : 1≤K) (ε cap : ℝ≥0) (a : Atom g ports K factor)

structure Raw where
  short : List (Occurrence g ports factor)
  short_exact : short=a.shortRows ε cap
  active : Vector Bool q
  active_exact : active=NativeCenterWords.activeMask short
  links : List (Link g ports K)
  links_exact : links=NativeCenterWords.plan one (ε:ℝ) short a.stubs
  state : NativeMergeHierarchy.State (q+q) Nat ℝ
  state_exact : state=NativeAtomMerges.build (ε/5) links
  places : Vector (Location (NativeBaseCuts.family state)) (q+q)
  places_exact : places=NativeBaseCuts.table state

def prepare : Raw one ε cap a :=
  let short := a.shortRows ε cap
  let active := NativeCenterWords.activeMask short
  let links := NativeCenterWords.plan one (ε:ℝ) short a.stubs
  let state := NativeAtomMerges.build (ε/5) links
  let places := NativeBaseCuts.table state
  ⟨short,rfl,active,rfl,links,rfl,state,rfl,places,rfl⟩

variable {one ε cap a}

def Raw.point (c : Raw one ε cap a) (i : Fin q) : Point q :=
  if c.active.get i then center i else stub i

def Raw.root (c : Raw one ε cap a) : Nat := (c.places.get (number (stub a.anchor))).tree

def Raw.place (c : Raw one ε cap a) (i : Fin q) := c.places.get (number (c.point i))

theorem Raw.same (c : Raw one ε cap a) (i : Fin q) : (c.place i).tree=c.root := by
  rcases c with ⟨short,sh,active,ac,links,li,state,st,places,pl⟩
  subst short
  subst active
  subst links
  subst state
  subst places
  exact a.point_root one ε cap i

def atRoot {F : Nat→ClockTree} (x : Location F) {r : Nat} (eq : x.tree=r) : Site (F r) :=
  Eq.ndrec (motive := fun j => Site (F j)) x.site eq

def Raw.site (c : Raw one ε cap a) (i : Fin q) : Site (NativeBaseCuts.family c.state c.root) :=
  atRoot (c.place i) (c.same i)

theorem Raw.tree (c : Raw one ε cap a) :
    NativeAtomMerges.contract (NativeBaseCuts.family c.state c.root)=a.tree one ε cap := by
  rcases c with ⟨short,sh,active,ac,links,li,state,st,places,pl⟩
  subst short
  subst active
  subst links
  subst state
  subst places
  rfl

theorem projected {F : Nat→ClockTree} (x : Location F) {r : Nat} (eq : x.tree=r) :
    (NativeAtomMerges.view (F r)).site (atRoot x eq)=
      atRoot (F:=fun k => NativeAtomMerges.contract (F k)) ⟨x.tree,NativeAtomMerges.project x.site⟩ eq := by
  cases eq
  rfl

theorem Raw.address (c : Raw one ε cap a) (i : Fin q) :
    HEq ((NativeAtomMerges.view (NativeBaseCuts.family c.state c.root)).site (c.site i))
      (a.address one ε cap i) := by
  rw [Raw.site,projected]
  rcases c with ⟨short,sh,active,ac,links,li,state,st,places,pl⟩
  subst short
  subst active
  subst links
  subst state
  subst places
  rfl

end UndirectedSSSP.NativeAtomSnapshot
