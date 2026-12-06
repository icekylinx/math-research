import NativeAssignedFixedProjection
import NativeAssignedRegularBank
import NativeAssignedPromotedJobs

/-! Compute both placements of an inert original handle from two direct
rank projections. The left projection is shared across native leaves
and the right projection is shared across all sixteen lanes and handles. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedAnchorCoordinates
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (site fixed)
open NativeAssignedFixedProjection (build read)
open OrderedCuts (Location rank original)
open MarkTree (Site)

def field (old new : Nat→ClockTree) (roots : Nat) : Vector (Array Nat) roots :=
  Vector.ofFn fun i : Fin roots=>build (old i.val) (new i.val)

def advance (v : Vector (Array Nat) roots) (p : Nat×Nat) : Nat×Nat :=
  (p.1,if h : p.1<roots then read (v.get ⟨p.1,h⟩) p.2 else 0)

def shift (p : Nat×Nat) (lane : Fin 16) : Nat×Nat := (p.1,16*p.2+lane.val)

def embed {old : Nat→ClockTree} (f : ∀i,Frame (old i)) (x : Location old) :
    Location (NativeExtremeAnchors.trees' f) := ⟨x.tree,site (f x.tree) (fixed x.site)⟩

def along {old : Nat→ClockTree} (ν : ℝ) (x : Location old) (lane : Fin 16) :
    Location (fun i=>NativeLaneAnchors.tree ν (old i)) := ⟨x.tree,NativeLaneAnchors.point ν x.site lane⟩

theorem direct {old : Nat→ClockTree} (f : ∀i,Frame (old i)) (roots : Nat) (x : Location old) (ok : x.tree<roots) :
    advance (field old (NativeExtremeAnchors.trees' f) roots) (original x)=original (embed f x) := by
  let i : Fin roots:=⟨x.tree,ok⟩
  have atI : (field old (NativeExtremeAnchors.trees' f) roots).get i=build (old x.tree) (f x.tree).tree :=
    Vector.getElem_ofFn _
  refine Prod.ext ?_ ?_
  · rfl
  change (if h : x.tree<roots then read ((field old (NativeExtremeAnchors.trees' f) roots).get ⟨x.tree,h⟩) (rank x.site) else 0)=_
  calc
    _=read ((field old (NativeExtremeAnchors.trees' f) roots).get i) (rank x.site) := dite_eq_left ok
    _=rank (site (f x.tree) (fixed x.site)) := by rw [atI];exact NativeAssignedFixedProjection.exact_rank _ _

theorem lane (ν : ℝ) {old : Nat→ClockTree} (x : Location old) (k : Fin 16) :
    shift (original x) k=original (along ν x k) := Prod.ext rfl (NativeLaneAnchors.rank_point ν x.site k).symm

structure Fields (roots : Nat) where
  first : Vector (Array Nat) roots
  second : Vector (Array Nat) roots

def prepare (ν : ℝ) (roots : Nat) (native first mixed : Nat→ClockTree) : Fields roots :=
  ⟨field native first roots,field (fun i=>NativeLaneAnchors.tree ν (first i)) mixed roots⟩

def Fields.original (F : Fields roots) (native : Nat×Nat) (k : Fin 16) : Nat×Nat :=
  advance F.second (shift (advance F.first native) k)

def Fields.intermediate (F : Fields roots) (first : Nat×Nat) (k : Fin 16) : Nat×Nat :=
  advance F.second (shift first k)

theorem first_second {old : Nat→ClockTree} (L : ∀i,Frame (old i)) (ν : ℝ)
    (R : ∀i,Frame (NativeLaneAnchors.tree ν (L i).tree)) (count : Nat) (x : Location old)
    (ok : x.tree<count) (k : Fin 16) :
    (prepare ν count old (NativeExtremeAnchors.trees' L) (NativeExtremeAnchors.trees' R)).original (original x) k=
      original (embed R (along ν (embed L x) k)) := by
  change advance (field _ _ count) (shift (advance (field _ _ count) (original x)) k)=_
  rw [direct L count x ok,lane,direct R count _ ok]

theorem second {old : Nat→ClockTree} (L : ∀i,Frame (old i)) (ν : ℝ)
    (R : ∀i,Frame (NativeLaneAnchors.tree ν (L i).tree)) (count : Nat)
    (x : Location (NativeExtremeAnchors.trees' L)) (ok : x.tree<count) (k : Fin 16) :
    (prepare ν count old (NativeExtremeAnchors.trees' L) (NativeExtremeAnchors.trees' R)).intermediate (original x) k=
      original (embed R (along ν x k)) := by
  change advance (field _ _ count) (shift (original x) k)=_
  rw [lane,direct R count _ ok]

/-- Count the traversed physical nodes, every original offset emission,
the one reversal and array copy, and the two allocated root vectors. -/
def setup (ν : ℝ) (roots : Nat) (old first final : Nat→ClockTree) :=
  2*roots+((List.finRange roots).map (fun i=>
    let a:=NativeAssignedFixedProjection.walk (old i.val) (first i.val) 0 []
    let b:=NativeAssignedFixedProjection.walk (NativeLaneAnchors.tree ν (first i.val)) (final i.val) 0 []
    a.visits+3*a.writes+(b.visits+3*b.writes))).sum

theorem setup_work {old : Nat→ClockTree} (L : ∀i,Frame (old i)) (ν : ℝ)
    (R : ∀i,Frame (NativeLaneAnchors.tree ν (L i).tree)) (roots : Nat) :
    setup ν roots old (NativeExtremeAnchors.trees' L) (NativeExtremeAnchors.trees' R)≤
    2*roots+((List.finRange roots).map (fun i=>2*rank.lpack (L i.val).tree+3*rank.lpack (old i.val)+
      (2*rank.lpack (R i.val).tree+48*rank.lpack (L i.val).tree))).sum := by
  apply Nat.add_le_add_left
  apply List.sum_le_sum
  intro i _
  have a:=NativeAssignedFixedProjection.work (L i.val)
  have b:=NativeAssignedFixedProjection.work (R i.val)
  rw [NativeLaneAnchors.leaves] at b
  dsimp only [NativeExtremeAnchors.trees'] at a b ⊢
  omega

end UndirectedSSSP.NativeAssignedAnchorCoordinates
