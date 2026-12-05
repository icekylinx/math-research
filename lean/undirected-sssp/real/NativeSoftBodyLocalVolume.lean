import NativeSoftBodyLocalAgenda

/-! Across the opened forest each population-sized ticket row is charged
only at its own root. The retained reverse-number page receives at most two
writes per original registration, even if only a subset of roots opens. -/

noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeSoftBodyLocalVolume
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest capacity Handle)
open NativePreparedQuotedEntries (Entry)
open NativeSoftBodyMemory (owner)
open NativeSoftBodyLocalAgenda (run cells actual_cells)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (cfg : NativePreparedQuotedLayout.Configuration q p D)
variable (routing : NativePreparedQuotedRouting.Family q p D cfg)
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "R" => NativeCopiedReceipts.compiled (L)
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count
local notation "E" => Entry q p D cfg routing
local notation "T" => NativeRoles.table (geometry q p)
local notation "addr" => NativeCopiedForest.addressing (L).source
local notation "own" => fun i => owner (T) ((addr).decode i)
local notation "roots" => NativeCopiedForest.rootTable (L).source (L).placement

private theorem selected {A T P J E : Type} [DecidableEq T] {r : Nat} (spec : NativeCappedRootAgenda.Spec A T P J E r) (seeds : List Nat)
    (tr : NativeCappedRootAgenda.Trace spec seeds jobs first events last) : (events.map spec.declared).Sublist jobs := by
  induction tr with
  | nil => exact .slnil
  | skip j _ _ ih => exact .cons j ih
  | step e _ ih => exact .cons₂ (spec.declared e) ih

private theorem sum_subset (weight : X→Nat) (xs ys : List X) (single : xs.Nodup) (inside : xs⊆ys) :
    (xs.map weight).sum≤(ys.map weight).sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨front,back,rfl⟩ := List.append_of_mem (inside List.mem_cons_self)
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp single
    have covered : xs⊆front++back := by
      intro x h
      have seen := inside (List.mem_cons_of_mem a h)
      rcases List.mem_append.mp seen with before | after_
      · exact List.mem_append_left _ before
      · rcases List.mem_cons.mp after_ with eq | later
        · exact False.elim (apart (eq ▸ h))
        · exact List.mem_append_right _ later
    have sub := ih (front++back) tail covered
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at sub ⊢
    omega

theorem linear (compare : DecidableLE ℝ) :
    let out := run q p D cfg routing compare
    out.carry.numbers.writes≤2*(R).tickets.length := by
  let out := run q p D cfg routing compare
  let opened := out.opened.map (fun e : E => e.job.root)
  have registered : (out.opened.map (fun e : E => e.job)).Sublist (L).jobs := selected _ _ out.trace
  have sorted : (L).jobs.Pairwise (fun a b : J => a.root.val<b.root.val) := by
    apply (NativePreparedQuotedLayout.registered_order q p D cfg).imp
    intro a b less
    simpa only [a.named,b.named] using less
  have order : opened.Pairwise (fun (a b : Fin D.count) => a.val<b.val) := by
    have entered := sorted.sublist registered
    simpa only [opened,List.pairwise_map] using entered
  have unique : opened.Nodup := order.imp (fun {a b} less same => (ne_of_lt less) (congrArg Fin.val same))
  have mass := sum_subset (cells q p D cfg) opened (List.finRange D.count) unique (fun _ _ => List.mem_finRange _)
  have total := NativeSoftBodyHomeDirectory.total (addr) (own) (roots).get D.count (R).tickets
  rw [show out.carry.numbers.writes=(out.opened.map (fun e => cells q p D cfg e.job.root)).sum from actual_cells q p D cfg routing compare]
  exact (by simpa only [opened,List.map_map,Function.comp_def] using mass :
    (out.opened.map (fun e => cells q p D cfg e.job.root)).sum≤((List.finRange D.count).map (cells q p D cfg)).sum).trans total

end UndirectedSSSP.NativeSoftBodyLocalVolume
