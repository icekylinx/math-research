import NativeSubatomPositiveLeaves

/-! A proof-only binary relabelling exposes the actual zero subtrees
as the strict integer cut at one. In particular the zero-class graph
can connect two roots of this cut only if they are the same subtree. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomZeroBuckets
open scoped NNReal
open NativeMergeHierarchy (Link Tree Arc)
open NativeSubatomIsolatedReplay (priced)
open NativeSubatomPhysicalForest (Slot Row Branch source rows forest)
open NativeSubatomReplayExchange (Step kept)
open NativeSubatomZeroNames (cell graph zero)
open NativeSubatomPositiveProjection (metric)
open NativeSubatomPricedForest (fee)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open Bottleneck (Path)
variable {n k m : Nat} {I : Type*}

def bit (level : Link n I Nat→ℝ≥0) (r : Link n I Nat) : Nat := if level r=0 then 0 else 1

theorem low (level : Link n I Nat→ℝ≥0) (r : Link n I Nat) : bit level r<1 ↔ level r=0 := by
  by_cases h : level r=0 <;> simp [bit,h]

theorem leaves (level : Link n I Nat→ℝ≥0) (t : Tree n I Nat) : (priced (bit level) t).leaves=t.leaves := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp only [priced,Tree.leaves,il,ir]

theorem joined (level : Link n I Nat→ℝ≥0) (t : Tree n I Nat) (valid : t.Joined) : (priced (bit level) t).Joined := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    exact ⟨(leaves level l).symm ▸ valid.1,(leaves level r).symm ▸ valid.2.1,il valid.2.2.1,ir valid.2.2.2⟩

def root : Tree n I Nat→Fin n
  | .leaf x => x
  | .join _ e _ => e.tail

theorem rooted (t : Tree n I Nat) (valid : t.Joined) : root t∈t.leaves := by
  cases t with
  | leaf => exact List.mem_singleton_self _
  | join l e r => exact List.mem_append_left _ valid.1

theorem inside (t : Tree n I Nat) (valid : t.Joined) (b : Tree n I Nat) (mem : b∈t.cutSubtrees (fun h => decide (h<1))) : b.Joined := by
  induction t with
  | leaf a => obtain rfl := List.mem_singleton.mp mem; trivial
  | join l e r il ir =>
    rw [Tree.cutSubtrees] at mem
    split at mem
    · exact List.mem_singleton.mp mem ▸ valid
    · exact (List.mem_append.mp mem).elim (il valid.2.2.1) (ir valid.2.2.2)

theorem groups (group : Fin n→Fin k) (level len : Link n I Nat→ℝ≥0) (t : Tree n I Nat) :
    (metric group level len t).leaves=
      ((priced (bit level) t).cutSubtrees (fun h => decide (h<1))).map (fun u => group (root u)) := by
  induction t with
  | leaf => rfl
  | join l e r il ir =>
    by_cases h : 0<level e
    · have b : bit level e=1 := ite_eq_right (ne_of_gt h)
      simp only [metric,dite_eq_left h,priced,Tree.cutSubtrees,b,Nat.lt_irrefl,decide_false,Bool.false_eq_true,ite_false,Tree.leaves,List.map_append,il,ir]
    · have b : bit level e=0 := ite_eq_left (nonpos_iff_eq_zero.mp (not_lt.mp h))
      simp [metric,h,priced,Tree.cutSubtrees,b,root,Tree.leaves]

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "src" => source es conn s j
local notation "E" => rows es conn s j
local notation "F" => forest es conn s j
local notation "H" => fee es conn s j

def binary := (F).map (priced (bit H))
local notation "ts" => binary es conn s j

theorem names : ((ts).flatMap Tree.leaves).Perm (List.finRange (4*n+n)) := by
  simpa only [binary,List.flatMap_map,Function.comp_def,leaves] using NativeSubatomPhysicalForest.partition es conn s j

theorem good (t : Branch es conn s j) (mem : t∈ts) : t.Joined := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
  exact joined _ _ (NativeSubatomPhysicalForest.joined es conn s j u hu)

theorem sourceWalk {x y} (same : cell es conn s j x=cell es conn s j y) : Path (Step E (fun r => H r=0)) x y := by
  have walk := (NativeBareComponents.connected _ _ x y).mp same
  apply walk.mono
  rintro a b ⟨i,⟨_,read,_,ends⟩,on_⟩
  obtain rfl := Option.some.inj read
  have view : (graph es conn s j).get i=⟨((src).get i).1.tail,((src).get i).1.head,((src).get i).1.height⟩ := Vector.getElem_map _ i.isLt
  rw [view] at ends
  let r : Row es conn s j := ⟨((src).get i).1.tail,((src).get i).1.head,i,i.val⟩
  have stored : r∈E := List.mem_ofFn.mpr ⟨i,rfl⟩
  have on' : decide (((src).get i).2=0)=true := (show (zero es conn s j).get i=_ from Vector.getElem_map _ i.isLt).symm.trans on_
  exact ⟨r,stored,of_decide_eq_true on',ends.imp (fun h => ⟨h.1.symm,h.2.symm⟩) (fun h => ⟨h.2.symm,h.1.symm⟩)⟩

theorem connected {x y} (same : cell es conn s j x=cell es conn s j y) :
    NativeForestLinkCuts.Rel ts 1 x y := by
  have walk := (NativeSubatomPricedForest.cuts es conn s j (·=0) (fun le h => nonpos_iff_eq_zero.mp (le.trans_eq h)) x y).mpr (sourceWalk es conn s j same)
  apply NativeForestLinkCuts.global ts (good es conn s j) (names es conn s j) 1
  apply walk.mono
  rintro a b ⟨e,seen,cheap,ends⟩
  have inF : e∈(F).flatMap Tree.links := by
    change e∈(NativeMergeHierarchy.forest (NativeMergeCost.build _).1).flatMap Tree.links
    rw [NativeMergeCost.exact];exact seen
  obtain ⟨t,mem,sub⟩ := List.mem_flatMap.mp inF
  refine ⟨⟨e.tail,e.head,e.id,bit H e⟩,List.mem_flatMap.mpr ⟨priced (bit H) t,List.mem_map.mpr ⟨t,mem,rfl⟩,?_⟩,(low H e).mpr cheap,ends⟩
  rw [NativeSubatomIsolatedReplay.links]
  exact List.mem_map.mpr ⟨e,sub,rfl⟩

end UndirectedSSSP.NativeSubatomZeroBuckets
