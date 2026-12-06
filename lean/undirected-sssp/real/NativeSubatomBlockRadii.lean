import NativeSubatomWindowOrigins

/-! The attained minimum physical radius of an ordinary SCC is a valid
mesh base. At every state the radius is at most K³ times that base,
including zero-radius SCCs. Each surviving internal edge costs ≤K⁴
times the base. Both directions use actual rows in the same SCC. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomBlockRadii
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomGateRows (edges ranks originals E)
open NativeSubatomMacroSpread (factor)
open NativeSubatomGateGeometry (radius)
open NativeWideBlocks (decode index)
open NativeRadialEnvelope (Directed)
open NativeLocalGatePass (Price)
open NativeSubatomGateThreshold (Step)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "net" => edges es conn s j
local notation "ranks_" => ranks es conn s j
abbrev Block := NativeGateBlockSweep.Block (edges es conn s j) (ranks es conn s j)
abbrev owner := NativeGateBlockSweep.owner (edges es conn s j) (ranks es conn s j)
abbrev roster := NativeGateBlockSweep.members (edges es conn s j) (ranks es conn s j)
abbrev roots := (NativeBareComponents.partition (edges es conn s j)
  (NativeGateBlockSweep.flags (edges es conn s j) (ranks es conn s j))).2.roots

def least {A D : Type*} [LinearOrder D] (score : A→D) (at_ : A) (xs : List A) :=
  xs.foldl (fun a b => if score b<score a then b else a) at_

theorem least_spec {A D : Type*} [LinearOrder D] (score : A→D) (at_ : A) (xs : List A) :
    let u := least score at_ xs
    (u=at_ ∨ u∈xs) ∧ score u≤score at_ ∧ ∀ v∈xs,score u≤score v := by
  induction xs generalizing at_ with
  | nil => exact ⟨.inl rfl,le_rfl,by simp⟩
  | cons x xs ih =>
    by_cases lower : score x<score at_
    · simpa only [least,List.foldl_cons,ite_eq_left lower] using
        (show ((least score x xs=at_ ∨ least score x xs∈x::xs) ∧ score (least score x xs)≤score at_ ∧
          ∀v∈x::xs,score (least score x xs)≤score v) from by
          obtain ⟨src,le,all⟩ := ih x
          exact ⟨.inr (List.mem_cons.mpr src),le.trans lower.le,fun v h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ le) (all v)⟩)
    · obtain ⟨src,le,all⟩ := ih at_
      change (least score (if score x<score at_ then x else at_) xs=at_ ∨ _) ∧ _
      simp only [ite_eq_right lower,List.mem_cons,least,List.foldl_cons] at *
      exact ⟨src.imp_right Or.inr,le,fun v h => h.elim (fun eq => eq.symm ▸ le.trans (le_of_not_gt lower)) (all v)⟩

def choose {D : Type*} [LinearOrder D] (scores : Vector D (4*n)) : Vector (Fin (4*n)) (NativeBareComponents.partition net (NativeGateBlockSweep.flags net ranks_)).1 :=
  let buckets := roster es conn s j
  let fallback := roots es conn s j
  Vector.ofFn (fun c => least scores.get (fallback.get c) (buckets.get c))

theorem chosen {D : Type*} [LinearOrder D] (scores : Vector D (4*n)) (c : Block es conn s j) :
    let x := (choose es conn s j scores).get c
    owner es conn s j x=c ∧ ∀v,owner es conn s j v=c → scores.get x≤scores.get v := by
  let root := (roots es conn s j).get c
  let members := (roster es conn s j).get c
  have start : owner es conn s j root=c := (NativeRadialSCC.valid _).root c
  have eq : (choose es conn s j scores).get c=least scores.get root members := Vector.getElem_ofFn c.isLt
  rw [eq]
  obtain ⟨at_,_,all⟩ := least_spec scores.get root members
  constructor
  · rcases at_ with eq|present
    · exact (congrArg (owner es conn s j) eq).trans start
    · exact (NativeBareComponents.group_at ..).mp present
  · exact fun v h => all v ((NativeBareComponents.group_at ..).mpr h)

def costRadius : Vector ℝ≥0 (4*n) :=
  let rad := (NativeLocalFastStage.physical es conn s).radius
  Vector.ofFn (fun x => rad.get (decode x).site)

theorem measured (x : Fin (4*n)) : (costRadius es conn s).get x=radius es conn s (decode x).site :=
  (Vector.getElem_ofFn x.isLt).trans (congrFun (NativeLocalFastStage.radius es conn s) (decode x).site)

def base := (choose es conn s j (costRadius es conn s)).map (costRadius es conn s).get

theorem paths {x y : Fin (4*n)} (same : owner es conn s j x=owner es conn s j y) :
    Path (Step es conn s j false (fun _ => True)) x y := by
  have rr := NativeGateBlockFlow.ranked net ranks_ same
  let links := NativeSubatomGateRows.net es conn s j
  have read (u : Fin (4*n)) : (ranks_).get u=((NativeRadialSCC.components links).2.owner.get u).rev := Vector.getElem_map _ u.isLt
  rw [read,read] at rr
  have eq := Fin.rev_injective rr
  have forward := ((NativeRadialSCC.exact_classes links x y).mp eq).1
  have graphEq : NativeSubatomMacroOrigins.backwards es conn s j true=links := by
    simp only [NativeSubatomMacroOrigins.backwards,↓reduceIte,links,NativeSubatomGateRows.net]
  rw [←graphEq] at forward
  exact forward.mono (fun e => (NativeSubatomMacroPaths.dual es conn s j true _ _ _).mp
    ((NativeSubatomMacroPaths.raw es conn s j true _ _).mp e))

theorem span (x : Fin (4*n)) :
    let c := owner es conn s j x
    (base es conn s j).get c≤radius es conn s (decode x).site ∧
      radius es conn s (decode x).site≤(factor es conn s j)^3*(base es conn s j).get c := by
  let c := owner es conn s j x
  let u := (choose es conn s j (costRadius es conn s)).get c
  have eq : (base es conn s j).get c=(costRadius es conn s).get u := Vector.getElem_map _ c.isLt
  have pick := chosen es conn s j (costRadius es conn s) c
  have least := pick.2 x rfl
  have fwd := NativeSubatomMacroPaths.ordered es conn s j (paths es conn s j (x:=u) (y:=x) pick.1)
  have bwd := NativeSubatomMacroPaths.ordered es conn s j (paths es conn s j (x:=x) (y:=u) pick.1.symm)
  have high := NativeSubatomMacroSpread.radial es conn s j u x u fwd bwd
  change _≤_ ∧ _≤_^3*(base es conn s j).get c
  rw [eq,measured]
  exact ⟨by simpa only [measured] using least,by simpa only [max_self] using high⟩

end UndirectedSSSP.NativeSubatomBlockRadii
