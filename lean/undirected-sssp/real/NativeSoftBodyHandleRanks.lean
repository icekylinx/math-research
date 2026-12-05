import NativeColdLeaves
import NativeDonorBank

/-! Scatter the cold-page names into the caller's retained ordinal register.
The only use of the DFS rank in a callback is in the specification. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHandleRanks
open MarkTree (Site)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeDonorBank (set read_set)

local instance (p : Prop) : Decidable p := Classical.propDecidable p

structure Fill (n : Nat) where
  table : Vector Nat n
  scanned : Nat
  written : Nat

def scatter (slots : Handles (Fin n) h) (table : Vector Nat n) :
    List (Index h) → Fill n
  | [] => ⟨table,0,0⟩
  | i::tail =>
    match slots.names.get i with
    | none =>
      let rest := scatter slots table tail
      ⟨rest.table,rest.scanned+1,rest.written⟩
    | some a =>
      let rest := scatter slots (set table a i.val) tail
      ⟨rest.table,rest.scanned+1,rest.written+1⟩

theorem measured (slots : Handles (Fin n) h) (table : Vector Nat n) (indices : List (Index h)) :
    (scatter slots table indices).scanned=indices.length ∧
      (scatter slots table indices).written≤indices.length := by
  induction indices generalizing table with
  | nil => simp [scatter]
  | cons i tail ih =>
    cases cell : slots.names.get i with
    | none => simpa [scatter,cell] using And.intro (ih table).1 (Nat.le_succ_of_le (ih table).2)
    | some a =>
      obtain ⟨scans,writes⟩ := ih (set table a i.val)
      simp only [scatter,cell,List.length_cons,scans,true_and]
      omega

theorem lookup (slots : Handles (Fin n) h) (table : Vector Nat n) (indices : List (Index h)) (a : Fin n) :
    (scatter slots table indices).table.get a =
      if ∃ i∈indices,slots.names.get i=some a then (slots.position a).val else table.get a := by
  classical
  induction indices generalizing table with
  | nil => simp [scatter]
  | cons i tail ih =>
    have split_ : (∃ j∈i::tail,slots.names.get j=some a) ↔
        slots.names.get i=some a ∨ ∃ j∈tail,slots.names.get j=some a := by
      constructor
      · rintro ⟨j,mem,read⟩
        rcases List.mem_cons.mp mem with rfl | rest
        · exact .inl read
        · exact .inr ⟨j,rest,read⟩
      · rintro (read | ⟨j,rest,read⟩)
        · exact ⟨i,List.mem_cons_self,read⟩
        · exact ⟨j,List.mem_cons_of_mem _ rest,read⟩
    simp only [split_]
    cases cell : slots.names.get i with
    | none =>
      simp [scatter,cell,ih]
    | some b =>
      by_cases same : b=a
      · subst b
        have addr := slots.inverse i a cell
        by_cases later : ∃ j∈tail,slots.names.get j=some a <;>
          simp [scatter,cell,ih,later,addr,read_set]
      · simp [scatter,cell,ih,same,Ne.symm same,read_set]

def fill (slots : Handles (Fin n) h) (table : Vector Nat n) :=
  scatter slots table (List.finRange (2^h))

theorem named (slots : Handles (Fin n) h) (table : Vector Nat n) (i : Index h) (a : Fin n)
    (seen : slots.names.get i=some a) :
    (fill slots table).table.get a=i.val := by
  have present : ∃ j∈List.finRange (2^h),slots.names.get j=some a := ⟨i,List.mem_finRange i,seen⟩
  rw [fill,lookup,if_pos present,slots.inverse i a seen]

theorem physical (t : MarkTree.Tree ℝ) (loc : NativePhysicalCalendar.Addressing (Fin n) T t)
    (inverse : ∀ x a,loc.handle x=some a → loc.address a=x)
    (table : Vector Nat n) (x : Site t) (a : Fin n) (at_ : loc.handle x=some a) :
    (fill (NativeColdLeaves.handles t loc inverse) table).table.get a=OrderedCuts.rank x := by
  apply named (NativeColdLeaves.handles t loc inverse) table (NativeColdLeaves.address t x) a
  exact (NativeColdLeaves.named t loc.handle x).trans at_

theorem cost (slots : Handles (Fin n) h) (table : Vector Nat n) :
    (fill slots table).scanned=2^h ∧ (fill slots table).written≤2^h := by
  simpa [fill] using measured slots table (List.finRange (2^h))

theorem padded (t : MarkTree.Tree ℝ) (loc : NativePhysicalCalendar.Addressing (Fin n) T t)
    (inverse : ∀ x a,loc.handle x=some a → loc.address a=x) (table : Vector Nat n) :
    let out := fill (NativeColdLeaves.handles t loc inverse) table
    out.scanned+out.written≤4*OrderedCuts.rank.lpack t := by
  have pos (g : MarkTree.Tree ℝ) : 0<OrderedCuts.rank.lpack g := by
    induction g with
    | vertex => exact (by decide : 0<1)
    | join l w r il ir => simp only [OrderedCuts.rank.lpack];omega
  obtain ⟨scans,writes⟩ := cost (NativeColdLeaves.handles t loc inverse) table
  have room := Nat.log2_self_le (pos t).ne'
  have cells : 2^NativeColdLeaves.width t≤2*OrderedCuts.rank.lpack t := by
    change 2^((OrderedCuts.rank.lpack t).log2+1)≤_
    rw [Nat.pow_succ]
    omega
  dsimp only
  omega

end UndirectedSSSP.NativeSoftBodyHandleRanks
