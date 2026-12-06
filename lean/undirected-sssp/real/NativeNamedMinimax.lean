import NativeTerminalBottlenecks
import ReferenceOwnerSeparation

/-! Proof metric for a spanning list of physically tagged tree edges.
The finite threshold bank includes bottom, so a graph with no edges or
a terminal compared to itself needs no special dummy edge identifier. -/
noncomputable section
namespace UndirectedSSSP.NativeNamedMinimax
open TruncatedPrim (Graph Dart Walk tail head)
open Bottleneck (Path)
variable {n m : Nat} {W : Type*} [LinearOrder W]
variable (g : Graph n m W) (ids : List (Fin m))

def bank : Finset (WithBot W) := insert ⊥ (ids.toFinset.image (fun i => ((g.edge i).cost : WithBot W)))

def allowed (w : WithBot W) := ids.filter (fun i => decide (((g.edge i).cost : WithBot W)≤w))
abbrev Reach (w : WithBot W) := Walk g (allowed g ids w)

theorem edge_mem {w : WithBot W} {i : Fin m} : i∈allowed g ids w ↔ i∈ids ∧ ((g.edge i).cost : WithBot W)≤w := by
  simp [allowed]

theorem price_mem {i : Fin m} (h : i∈ids) : ((g.edge i).cost : WithBot W)∈bank g ids :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr h,rfl⟩)

private theorem monotone {w u : WithBot W} (le : w≤u) {x y} (path : Reach g ids w x y) : Reach g ids u x y :=
  TruncatedPrim.widen (fun _ h => (edge_mem g ids).mpr ⟨((edge_mem g ids).mp h).1,((edge_mem g ids).mp h).2.trans le⟩) path

private theorem reverse {w : WithBot W} {x y} (p : Reach g ids w x y) : Reach g ids w y x :=
  Kruskal.reverse_path (fun ⟨d,h,a,b⟩ => ⟨(d.1,!d.2),h,by rcases d with ⟨_,f⟩; cases f <;> exact b,by rcases d with ⟨_,f⟩; cases f <;> exact a⟩) p

theorem bounded {x y : Fin n} (path : Walk g ids x y) :
    ∃w∈bank g ids,Reach g ids w x y := by
  induction path with
  | nil => exact ⟨⊥,Finset.mem_insert_self _ _,.nil _⟩
  | @cons a b c edge path ih =>
    obtain ⟨d,kept,src,dst⟩ := edge
    obtain ⟨w,named,route⟩ := ih
    let q : WithBot W := (g.edge d.1).cost
    have present : max q w∈bank g ids := by
      rcases le_total q w with lo|hi
      · rw [max_eq_right lo]; exact named
      · rw [max_eq_left hi]; exact price_mem g ids kept
    exact ⟨max q w,present,.cons ⟨d,(edge_mem g ids).mpr ⟨kept,le_max_left _ _⟩,src,dst⟩ (monotone g ids (le_max_right _ _) route)⟩

variable (spans : ∀x y,Walk g ids x y)

def metric : NativeTerminalBottlenecks.Metric (Fin n) (WithBot W) :=
  NativeTerminalBottlenecks.from_thresholds (bank g ids) ⊥ (Finset.mem_insert_self _ _) (fun _ _ => bot_le)
    (Reach g ids) (fun _ _ => .nil _) (fun _ _ _ => reverse g ids) (fun _ _ _ _ => Bottleneck.Path.append)
    (fun _ _ le _ _ => monotone g ids le) (fun x y => bounded g ids (spans x y))

theorem exact_price (x y : Fin n) :
    let w := (metric g ids spans).value x y
    w∈bank g ids ∧ Reach g ids w x y ∧ ∀q∈bank g ids,Reach g ids q x y → w≤q := by
  classical
  exact NativeTerminalBottlenecks.minimum_data _ _ (fun a b => bounded g ids (spans a b)) x y

/-- Any path on edges strictly below a physical tagged edge makes the
proof bottleneck strictly smaller, without requiring a predecessor in
the order of real prices. -/
theorem strict {v : W} {x y : Fin n} (h : Walk g (ids.filter (fun i => decide ((g.edge i).cost<v))) x y) :
    (metric g ids spans).value x y < (v : WithBot W) := by
  induction h with
  | nil x => rw [(metric g ids spans).self x]; exact WithBot.bot_lt_coe v
  | @cons a b c e _ ih =>
    obtain ⟨d,edge,src,dst⟩ := e
    obtain ⟨present,lt⟩ := List.mem_filter.mp edge
    have one : Reach g ids ((g.edge d.1).cost : WithBot W) a b :=
      .cons ⟨d,(edge_mem g ids).mpr ⟨present,le_rfl⟩,src,dst⟩ (.nil _)
    have small : (metric g ids spans).value a b < (v : WithBot W) :=
      ((exact_price g ids spans a b).2.2 _ (price_mem g ids present) one).trans_lt (WithBot.coe_lt_coe.mpr (of_decide_eq_true lt))
    exact ((metric g ids spans).strong a b c).trans_lt (max_lt small ih)

/-- On a simple tree route, the name that separates its endpoints and
dominates all edges is exactly the proof bottleneck. -/
theorem named {x y : Fin n} {i : Fin m} (listed : i∈ids)
    (cut : ReferenceOwnerSeparation.Fundamental g ids i) (across : cut.side x≠cut.side y)
    (real : Reach g ids ((g.edge i).cost : WithBot W) x y) :
    (metric g ids spans).value x y=((g.edge i).cost : WithBot W) := by
  obtain ⟨_,attained,least⟩ := exact_price g ids spans x y
  apply le_antisymm (least _ (price_mem g ids listed) real)
  by_contra! less
  apply across
  apply cut.constant (fun j h => ((edge_mem g ids).mp h).1) _ attained
  intro h
  exact less.not_ge ((edge_mem g ids).mp h).2

end UndirectedSSSP.NativeNamedMinimax
