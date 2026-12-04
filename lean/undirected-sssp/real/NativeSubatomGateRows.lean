import NativeSubatomProgram
import NativeGateBlockFlow

/-! The detour-filtered shell bank retains the reverse of every ordinary
edge internal to its own unpriced SCC, at exactly the same price and
with the same original row ID. Its SCC ranks order all remaining rows. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomGateRows
open scoped NNReal
open OriginalSSSP (Edges)
open LocalCopies (Arc)
open TruncatedPrim (Connected)
open NativeWideBlocks (index decode reset price)
open NativeSubatomProgram (q grid keep rows)
open NativeWideOrder (reverse)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "mesh" => grid es conn s j
local notation "mac" => (q es conn s j).macros.get
local notation "source" => rows es conn s j
def admit (a : Arc n m) := a.id.elim true (keep es conn s j).get

def ordinary := let tag := mac
  (source).filter (fun a => !reset tag a)

theorem all : ordinary es conn s j=NativeWideBlocks.ordinary es mesh mac (admit es conn s j) := by
  unfold ordinary rows NativeDistortedBank.rows NativeWideBlocks.ordinary
  rw [NativeLocalStateBank.bank_exact,List.filter_filter]
  apply List.filter_congr
  intro a _
  rfl

def net := (ordinary es conn s j).map (NativeWideBlocks.link es)
abbrev groups := (NativeRadialSCC.components (net es conn s j)).1
def ranks := (NativeRadialSCC.components (net es conn s j)).2.owner.map Fin.rev

def originals := (ordinary es conn s j).toArray.toVector
abbrev E := (ordinary es conn s j).length
def edges : Edges (4*n) (E es conn s j) :=
  (originals es conn s j).map (fun a => ⟨index a.tail,index a.head,price es a⟩)

theorem get (i : Fin (E es conn s j)) : (edges es conn s j).get i=
    let a := (originals es conn s j).get i
    ⟨index a.tail,index a.head,price es a⟩ := Vector.getElem_map _ i.isLt

theorem sorted (i : Fin (E es conn s j)) : (ranks es conn s j).get ((edges es conn s j).get i).left≤
    (ranks es conn s j).get ((edges es conn s j).get i).right := by
  rw [get]
  let a := (originals es conn s j).get i
  change (ranks es conn s j).get (index a.tail)≤(ranks es conn s j).get (index a.head)
  have rd (x : Fin (4*n)) : (ranks es conn s j).get x=((NativeRadialSCC.components (net es conn s j)).2.owner.get x).rev := Vector.getElem_map _ x.isLt
  rw [rd,rd]
  apply Fin.rev_le_rev.mpr
  apply (NativeRadialSCC.valid (net es conn s j)).sinkFirst (NativeWideBlocks.link es a)
  exact List.mem_map.mpr ⟨a,List.get_mem (ordinary es conn s j) i,rfl⟩

theorem bidirectional (i : Fin (E es conn s j))
    (same : (ranks es conn s j).get ((edges es conn s j).get i).left=(ranks es conn s j).get ((edges es conn s j).get i).right) :
    ∃k,(originals es conn s j).get k=reverse ((originals es conn s j).get i) := by
  let ls := ordinary es conn s j
  let a := (originals es conn s j).get i
  let fd := admit es conn s j
  have actual : a∈ls := List.get_mem ls i
  have original := actual
  rw [show ls=NativeWideBlocks.ordinary es mesh mac fd from all es conn s j] at original
  obtain ⟨built,test⟩ := List.mem_filter.mp original
  obtain ⟨no,pass⟩ := Bool.and_eq_true_iff.mp test
  have clear_ : reset mac a=false := by simpa using no
  have names : LocalPlacement.NamesNear es mesh mac := NativeLocalStateBank.names (q es conn s j) (NativeDistortedBank.exponent_pos es conn s j)
  have factor : 1<(mesh).factor := by
    rw [NativeLocalStateBank.scale]
    exact one_lt_pow₀ (by norm_num) (NativeDistortedBank.exponent_pos es conn s j).ne'
  have rd (x : Fin (4*n)) : (ranks es conn s j).get x=((NativeRadialSCC.components (net es conn s j)).2.owner.get x).rev := Vector.getElem_map _ x.isLt
  rw [get,rd,rd] at same
  have unroll : net es conn s j=NativeWideBlocks.net es mesh mac fd := congrArg (List.map (NativeWideBlocks.link es)) (all es conn s j)
  have eq : NativeWideBlocks.position es mesh mac fd a.tail=NativeWideBlocks.position es mesh mac fd a.head := by
    unfold NativeWideBlocks.position
    rw [←unroll]
    exact same
  have back := ((NativeWideBlocks.exact_classes es mesh mac fd a.tail a.head).mp eq).2
  have permissive : Bottleneck.Path (NativeWideOrder.Step mesh es mac (fun _ => true)) a.head a.tail := by
    apply back.mono
    rintro x y ⟨e,mem,l,r⟩
    obtain ⟨g,ok⟩ := List.mem_filter.mp mem
    exact ⟨e,List.mem_filter.mpr ⟨g,by simpa using (Bool.and_eq_true_iff.mp ok).1⟩,l,r⟩
  have lower := NativeWideOrder.path_le mesh names factor permissive
  have backwards : reverse a∈NativeWideBlocks.bank es mesh mac := by
    rcases NativeWideOrder.row_order mesh names factor built clear_ with crossed|⟨_,h⟩
    · exact False.elim (crossed.not_ge lower)
    · exact h
  have rev : reverse a∈ls := by
    rw [show ls=NativeWideBlocks.ordinary es mesh mac fd from all es conn s j]
    exact List.mem_filter.mpr ⟨backwards,test⟩
  exact List.mem_iff_get.mp rev

end UndirectedSSSP.NativeSubatomGateRows
