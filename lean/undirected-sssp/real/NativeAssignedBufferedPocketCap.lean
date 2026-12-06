import NativeGraftSourceHierarchy
import NativeGraftExterior

/-! A scheduled cut connecting a selected zero pocket to any outside leaf
contains a positive native gate touching that pocket. The same original
gate pays the atom cap even when the buffered reconstruction permutes
siblings and the synthetic boundary link has different endpoints. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeAssignedBufferedPocketCap
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeAtomPockets (Pocket)
open NativeAtomBank (Bank Entry)
open NativeShadowSeeds (seed back)
open ExecutableFrontend (InputEdges SourceMask)

private theorem uniform {n : Nat} {I : Type*} (t : Tree n I Nat) (joined : t.Joined) (P : Fin n→Prop)
    (links : ∀e∈t.links,P e.tail ↔ P e.head) (x y : Fin n) (left : x∈t.leaves) (right : y∈t.leaves) : P x ↔ P y := by
  induction t generalizing x y with
  | leaf v =>
    obtain rfl := List.mem_singleton.mp left
    obtain rfl := List.mem_singleton.mp right
    rfl
  | join l e r il ir =>
    have one (v) (inside : v∈(l.join e r).leaves) : P v ↔ P e.tail := by
      rcases List.mem_append.mp inside with L|R
      · exact il joined.2.2.1 (fun a ha => links a (List.mem_cons_of_mem _ (List.mem_append_left _ ha))) v e.tail L joined.1
      · exact (ir joined.2.2.2 (fun a ha => links a (List.mem_cons_of_mem _ (List.mem_append_right _ ha))) v e.head R joined.2.1).trans
          (links e List.mem_cons_self).symm
    exact (one x left).trans (one y right).symm

theorem follow {n : Nat} {I : Type*} (t : Tree n I Nat) (joined : t.Joined) (ord : t.Ordered) (h : Nat)
    (P : Fin n→Prop) (links : ∀e∈t.links,e.height≤h → (P e.tail ↔ P e.head)) (x y : Fin n)
    (cut : t.Cut (·≤h) x y) : P x ↔ P y := by
  induction t with
  | leaf v => obtain ⟨rfl,rfl⟩ := cut; rfl
  | join l e r il ir =>
    rcases cut with L|R|⟨small,one,two⟩
    · exact il joined.2.2.1 ord.1 (fun a ha => links a (List.mem_cons_of_mem _ (List.mem_append_left _ ha))) L
    · exact ir joined.2.2.2 ord.2.1 (fun a ha => links a (List.mem_cons_of_mem _ (List.mem_append_right _ ha))) R
    · exact uniform _ joined P (fun a ha => links a ha ((NativeGraftSourceHierarchy.under ord ha).trans small)) x y one two

private theorem ends {n : Nat} {I : Type*} (t : Tree n I Nat) (joined : t.Joined) (a : Link n I Nat)
    (mem : a∈t.links) (zero : a.height=0) :
    t.Cut (·<1) a.tail a.head ∧ t.Cut (·<1) a.head a.tail := by
  induction t with
  | leaf => contradiction
  | join l e r il ir =>
    rcases List.mem_cons.mp mem with rfl|later
    · have small := Nat.lt_one_iff.mpr zero
      have inL := List.mem_append_left r.leaves joined.1
      have inR := List.mem_append_right l.leaves joined.2.1
      exact ⟨Or.inr (Or.inr ⟨small,inL,inR⟩),Or.inr (Or.inr ⟨small,inR,inL⟩)⟩
    · rcases List.mem_append.mp later with L|R
      · have both := il joined.2.2.1 L
        exact ⟨Or.inl both.1,Or.inl both.2⟩
      · have both := ir joined.2.2.2 R
        exact ⟨Or.inr (Or.inl both.1),Or.inr (Or.inl both.2)⟩

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)} {idx : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (bank : Bank q limit p idx ε)
local notation "forest" => NativeBufferedForest.run q limit
local notation "raw" => NativeIntegerRouting.state (NativeShadowMerge.records q limit)
local notation "width" => NativeBufferedWidths.width idx ε
local notation "domain" => (NativeGateIndex.table q limit).values.size+1

theorem scheduled (z : Pocket q) (kept : z∈NativeCutComponents.cuts forest 1) (atom : Entry q limit p idx ε)
    (selected : NativeAtomPockets.chosen bank z=some atom) (r : Pocket q) (member : r∈forest)
    {h : Nat} (bound : h<domain) (x y) (inside : x∈z.leaves) (outside : y∉z.leaves)
    (cut : r.Cut (·≤h) x y) : (atom.out.value:ℝ)≤width h := by
  let P := fun a => a∈z.leaves
  have class_ := (NativeBufferedCuts.actual q limit (·≤h) (fun a b => a.trans b) x y).mp ⟨r,member,cut⟩
  obtain ⟨t,held,connected⟩ := (NativeMergeHierarchy.class_in_forest raw (·≤h) x y).mp class_
  obtain ⟨root,read⟩ := (NativeMergeHierarchy.mem_forest raw t).mp held
  have joined := (NativeIntegerRouting.good _).joined root t read
  have ord := NativeIntegerRouting.ordered _ t held
  by_contra! short
  have safe (edge) (seen : edge∈t.links) (small : edge.height≤h) : P edge.tail ↔ P edge.head := by
    have reach (a b) (one : a∈z.leaves) (touch : edge.tail=a ∨ edge.head=a)
        (nil : edge.height=0 → t.Cut (·<1) a b) : b∈z.leaves := by
      by_cases zero : edge.height=0
      · exact (NativeBufferedCuts.group q limit z kept a one b).mpr
          ((NativeMergeHierarchy.class_in_forest raw (·<1) a b).mpr ⟨t,held,nil zero⟩)
      · obtain ⟨v,live,atV⟩ := (NativeGraftCutLookup.complete bank kept selected a).mp one
        have gate := NativeGraftGateHeight.cap atom root t read edge seen zero v live (by rwa [atV])
        have high : h≠0 := by omega
        have lower := NativeGraftSourceHierarchy.width_mono (q:=q) (index:=idx) (ε:=ε) edge.height h
          (small.trans_lt bound) bound zero high small
        exact (not_lt_of_ge (gate.le.trans lower) short).elim
    exact ⟨fun one => reach _ _ one (Or.inl rfl) (fun nil => (ends t joined edge seen nil).1),
      fun two => reach _ _ two (Or.inr rfl) (fun nil => (ends t joined edge seen nil).2)⟩
  exact outside ((follow t joined ord h P safe x y connected).mp inside)

end UndirectedSSSP.NativeAssignedBufferedPocketCap
