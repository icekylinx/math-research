import NativeSubatomIsolatedReplay

/-! Each raw row is connected by retained physical edges costing at
most its numerical class. The proof uses the row's own invariant
set along the earlier integer prefix. It applies to strict and
inclusive numerical cuts, even when unrelated stages are interleaved. -/
namespace UndirectedSSSP.NativeSubatomReplayExchange
open NativeMergeHierarchy (Link Tree Arc)
open NativeSubatomIsolatedReplay (Fence)
open Bottleneck (Path)
variable {n : Nat} {I D : Type*} [LinearOrder D]

def Step (xs : List (Link n I Nat)) (P : Link n I Nat→Prop) (a b : Fin n) : Prop :=
  ∃p∈xs,P p ∧ ((a=p.tail ∧ b=p.head) ∨ (a=p.head ∧ b=p.tail))

def kept (xs : List (Link n I Nat)) := (NativeMergeHierarchy.forest (NativeMergeHierarchy.build xs)).flatMap Tree.links

theorem raw (xs : List (Link n I Nat)) (sorted : xs.Pairwise (fun a b => a.height≤b.height)) :
    kept xs⊆xs := by
  intro a mem
  obtain ⟨t,present,occurs⟩ := List.mem_flatMap.mp mem
  exact NativeMergeHierarchy.forest_link sorted present occurs

theorem exchange (xs : List (Link n I Nat)) (sorted : xs.Pairwise (fun a b => a.height≤b.height))
    (fee : Link n I Nat→D) (q : Link n I Nat) (present : q∈xs) (inside : Fin n→Prop) (start : inside q.tail)
    (fence : ∀p∈xs,p.height≤q.height → Fence fee inside p q) :
    Path (Step (kept xs) (fun p => fee p≤fee q)) q.tail q.head := by
  let k := q.height+1
  have affordable : q.height<k := Nat.lt_succ_self _
  have head := (NativeMergeHierarchy.strict_exact xs sorted k q.tail q.head).mpr
    (show Path (Arc xs (·<k)) q.tail q.head from .cons ⟨q,present,affordable,.inl ⟨rfl,rfl⟩⟩ (.nil _))
  obtain ⟨t,listed,cut⟩ := (NativeMergeHierarchy.class_in_forest ..).mp head
  obtain ⟨r,at_⟩ := (NativeMergeHierarchy.mem_forest ..).mp listed
  have path := NativeForestLinkCuts.path t ((NativeMergeHierarchy.build_valid xs).joined r t at_)
    (NativeMergeHierarchy.forest_ordered xs sorted listed) k q.tail q.head cut
  have travel {a b : Fin n} (walk : Path (Arc t.links (·<k)) a b) (started : inside a) :
      Path (Step (kept xs) (fun p => fee p≤fee q)) a b := by
    induction walk with
    | nil => exact .nil _
    | cons step _ ih =>
      obtain ⟨p,seen,low,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := step
      · have got : p∈kept xs := List.mem_flatMap.mpr ⟨t,listed,seen⟩
        have h := fence p (raw xs sorted got) (Nat.le_of_lt_succ low)
        exact .cons ⟨p,got,h.2 started,.inl ⟨rfl,rfl⟩⟩ (ih (h.1.mp started))
      · have got : p∈kept xs := List.mem_flatMap.mpr ⟨t,listed,seen⟩
        have h := fence p (raw xs sorted got) (Nat.le_of_lt_succ low)
        exact .cons ⟨p,got,h.2 (h.1.mpr started),.inr ⟨rfl,rfl⟩⟩ (ih (h.1.mpr started))
  exact travel path start

theorem cut (xs : List (Link n I Nat)) (sorted : xs.Pairwise (fun a b => a.height≤b.height))
    (fee : Link n I Nat→D)
    (separate : ∀q∈xs,∃inside : Fin n→Prop,inside q.tail ∧ ∀p∈xs,p.height≤q.height → Fence fee inside p q)
    (allow : D→Prop) (down : ∀{a b},a≤b → allow b → allow a) (x y : Fin n) :
    Path (Step (kept xs) (fun e => allow (fee e))) x y ↔ Path (Step xs (fun e => allow (fee e))) x y := by
  constructor
  · exact Path.mono (fun ⟨e,mem,hi,way⟩ => ⟨e,raw xs sorted mem,hi,way⟩)
  · intro path
    induction path with
    | nil => exact .nil _
    | cons step _ ih =>
      obtain ⟨e,mem,ok,ends⟩ := step
      obtain ⟨inside,present,fence⟩ := separate e mem
      have bridge := (exchange xs sorted fee e mem inside present fence).mono
        (t:=Step (kept xs) (fun p => allow (fee p))) (fun ⟨p,retained,less,d⟩ => ⟨p,retained,down less ok,d⟩)
      rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact bridge.append ih
      · exact (Kruskal.reverse_path (fun ⟨p,stored,lo,way⟩ => ⟨p,stored,lo,way.elim (fun h => .inr h.symm) (fun h => .inl h.symm)⟩) bridge).append ih

end UndirectedSSSP.NativeSubatomReplayExchange
