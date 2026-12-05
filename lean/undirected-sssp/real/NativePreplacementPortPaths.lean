import NativePreplacementGraft
import NativeGraftRanks

/-! Track an individual physical port through both substitutions in the
preplacement forest. Changing an exterior ceiling preserves the zone,
the local leaf ordinal, and the address of every callback in its packet. -/
noncomputable section
namespace UndirectedSSSP.NativePreplacementPortPaths

open NativeCappedForest (ClockTree)
open NativeZeroGraft (Shell groups plain item port put)
open NativePreplacementGraft (Matches numbered)
open NativeRetimePayment (Fits forward)
open NativeGraftRanks (offset size)
open MarkTree (Site)
open OrderedCuts (rank)
open NativeCallbackLeaves (Slot number anchor)

variable {A : Type*} {t u : Shell A} (p q : A → ClockTree)

theorem shape (h : Matches t u) : Fits (plain t) (plain u) := by
  induction h with
  | pocket => exact .leaf _
  | branch lo hi _ _ il ir => exact .join lo hi il ir

theorem label (h : Matches t u) (x : Site (plain t)) :
    item u (forward (shape h) x) = item t x := by
  induction h with
  | pocket => cases x; rfl
  | branch _ _ _ _ il ir => cases x with
    | left x => exact il x
    | right x => exact ir x

theorem extent (h : Matches t u) (counts : ∀ a ∈ groups t, rank.lpack (q a) = rank.lpack (p a)) :
    size q u = size p t := by
  induction h with
  | pocket a => exact counts a List.mem_cons_self
  | branch _ _ _ _ il ir =>
    exact congrArg₂ Nat.add (il (fun a hs => counts a (List.mem_append_left _ hs)))
      (ir (fun a hs => counts a (List.mem_append_right _ hs)))

theorem offset_eq (h : Matches t u) (counts : ∀ a ∈ groups t, rank.lpack (q a) = rank.lpack (p a))
    (x : Site (plain t)) : offset q u (forward (shape h) x) = offset p t x := by
  induction h with
  | pocket => cases x; rfl
  | branch _ _ hl _ il ir =>
    cases x with
    | left x => exact il (fun a hs => counts a (List.mem_append_left _ hs)) x
    | right x =>
      exact congrArg₂ Nat.add (extent p q hl (fun a hs => counts a (List.mem_append_left _ hs)))
        (ir (fun a hs => counts a (List.mem_append_right _ hs)) x)

private theorem cast_rank {a b : ClockTree} (h : a = b) (x : Site a) :
    rank (h ▸ x : Site b) = rank x := by cases h; rfl

theorem carried (h : Matches t u) (localFit : ∀ a ∈ groups t, Fits (p a) (q a))
    (a b : Option ℝ) (installed : Fits (put p t a) (put q u b))
    (x : Site (plain t)) (y : Site (p (item t x))) :
    ∃ z : Site (q (item u (forward (shape h) x))),
      rank z = rank y ∧ forward installed (port p t a x y) = port q u b (forward (shape h) x) z := by
  let f := localFit (item t x) (NativeZeroGraft.present t x)
  let eq := congrArg q (label h x).symm
  let z : Site (q (item u (forward (shape h) x))) := eq ▸ forward f y
  have rz : rank z = rank y := (cast_rank eq _).trans (NativeRetimePayment.ordinal f y)
  refine ⟨z, rz, NativeGraftRanks.injective _ ?_⟩
  dsimp only
  rw [NativeRetimePayment.ordinal, NativeGraftRanks.quote, NativeGraftRanks.quote, offset_eq p q h (fun a ha => NativeRetimePayment.size (localFit a ha)), rz]

private theorem anchor_rank {n : Nat} (row : Nat → Slot n) (t : ClockTree) (lo : Nat)
    (x : Site t) : rank (anchor row t lo x) = rank x := by
  have width (t : ClockTree) (off : Nat) :
      rank.lpack (plain (number row t off).2) = rank.lpack t := by
    induction t generalizing off with
    | vertex => rfl
    | join l w r il ir => exact congrArg₂ Nat.add (il _) (ir _)
  induction x generalizing lo with
  | vertex => rfl
  | left x ih => exact ih _
  | @right l r w x ih => exact congrArg₂ Nat.add (width l lo) (ih _)

theorem numbered_anchor {n : Nat} (row : Nat → Slot n) {t u : ClockTree} (h : Fits t u)
    (lo : Nat) (x : Site t) :
    forward (shape (numbered row h lo)) (anchor row t lo x) = anchor row u lo (forward h x) := by
  apply NativeGraftRanks.injective _
  dsimp only
  rw [NativeRetimePayment.ordinal, anchor_rank, anchor_rank, NativeRetimePayment.ordinal]

/-- An installed callback stays in the packet of its actual old leaf,
including its occurrence index when the same role has several copies. -/
theorem packet {n : Nat} (row : Nat → Slot n) {t u : ClockTree} (h : Fits t u) (lo : Nat)
    (installed : Fits (NativeCallbackLeaves.output (number row t lo).2)
      (NativeCallbackLeaves.output (number row u lo).2)) (x : Site t)
    (y : Site (item (number row t lo).2 (anchor row t lo x)).tree) :
    ∃ z : Site (item (number row u lo).2 (anchor row u lo (forward h x))).tree,
      rank z = rank y ∧
      forward installed (port Slot.tree (number row t lo).2 none (anchor row t lo x) y) =
        port Slot.tree (number row u lo).2 none (anchor row u lo (forward h x)) z := by
  let m := numbered row h lo
  have atAnchor := numbered_anchor row h lo x
  have rowEq : item (number row t lo).2 (anchor row t lo x) =
      item (number row u lo).2 (anchor row u lo (forward h x)) := by
    rw [← atAnchor]
    exact (label m _).symm
  let z := (congrArg Slot.tree rowEq) ▸ y
  have rz : rank z = rank y := cast_rank _ y
  refine ⟨z, rz, NativeGraftRanks.injective _ ?_⟩
  dsimp only
  rw [NativeRetimePayment.ordinal, NativeGraftRanks.quote, NativeGraftRanks.quote, rz, ← atAnchor,
    offset_eq Slot.tree Slot.tree m (fun _ _ => rfl)]

theorem read_port {n : Nat} {V : Type*} (row : Nat → Slot n) (sources : Nat → Array V)
    (t : ClockTree) (lo : Nat) (x : Site t)
    (y : Site (item (number row t lo).2 (anchor row t lo x)).tree) :
    NativeCallbackOrigins.read row sources t lo (port Slot.tree (number row t lo).2 none
      (anchor row t lo x) y) = (sources (lo + rank x))[rank y]? := by
  unfold NativeCallbackOrigins.read
  rw [NativePocketOrigin.exact]
  dsimp only
  rw [NativeCallbackOrigins.anchor]

theorem packet_source {n : Nat} {V : Type*} (row : Nat → Slot n) (sources : Nat → Array V)
    {t u : ClockTree} (h : Fits t u) (lo : Nat)
    (installed : Fits (NativeCallbackLeaves.output (number row t lo).2)
      (NativeCallbackLeaves.output (number row u lo).2)) (x : Site t)
    (y : Site (item (number row t lo).2 (anchor row t lo x)).tree) :
    NativeCallbackOrigins.read row sources u lo
      (forward installed (port Slot.tree (number row t lo).2 none (anchor row t lo x) y)) =
      (sources (lo + rank x))[rank y]? := by
  obtain ⟨z, same, atPort⟩ := packet row h lo installed x y
  rw [atPort, read_port, NativeRetimePayment.ordinal, same]

end UndirectedSSSP.NativePreplacementPortPaths
