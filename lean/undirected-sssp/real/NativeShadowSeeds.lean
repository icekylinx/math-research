import NativeShadowSweep

/-! Source-independent gate seeds from the actual ordinary block rosters.
Both directions of a sufficiently large block start at its attained
minimum extended radius. Singleton and empty cases retain infinity. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowSeeds
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowGeometry (Price Block blocks)
open NativeWideDefining (role Vertex)
open NativeGatePrices (star)
open NativeWideBlocks (index decode position)
open NativeWideRows (edges mesh macroRow)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size

def block : Vertex q → Block q :=
  let ranks := (NativeRadialSCC.components (NativeWideBlocks.net (edges q 4) (mesh q 4) (macroRow q) (fun _ => true))).2.owner
  fun x => (ranks.get (index (decode x))).rev

def groups : Vector (List (Vertex q)) (blocks q) :=
  BusinessIndex.bucketed (fun x => some (block q x)) (List.finRange (4*(8*N)))

theorem grouped (x : Vertex q) (c : Block q) : x∈(groups q).get c ↔ block q x=c := by
  rw [groups,BusinessIndex.bucketed_at]
  simp

def minimum (price : A → Price) : List A → Price
  | [] => ⊤
  | x::xs => min (price x) (minimum price xs)

private theorem below {price : A → Price} {xs : List A} {x : A} (mem : x∈xs) : minimum price xs≤price x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | other
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih other)

theorem attained {price : A → Price} {xs : List A} (nonempty : xs≠[]) :
    ∃ x∈xs,minimum price xs=price x := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs=[]
    · exact ⟨x,List.mem_cons_self,by simp [empty,minimum]⟩
    · by_cases h : price x≤minimum price xs
      · exact ⟨x,List.mem_cons_self,min_eq_left h⟩
      · obtain ⟨z,mem,eq⟩ := ih empty
        exact ⟨z,List.mem_cons_of_mem _ mem,(min_eq_right (le_of_not_ge h)).trans eq⟩

def seed (limit : Nat) : Vector Price (blocks q) :=
  (groups q).map (fun members => if limit≤members.length then minimum (fun x => star q (role q x).site) members else ⊤)

def back (limit : Nat) : Vector Price (blocks q) :=
  let seeds := seed q limit
  Vector.ofFn (fun c => seeds.get c.rev)

def input (limit : Nat) := NativeShadowGeometry.input q (seed q limit) (back q limit)

theorem seed_at (limit : Nat) (c : Block q) : (seed q limit).get c =
    if limit≤((groups q).get c).length then minimum (fun x => star q (role q x).site) ((groups q).get c) else ⊤ :=
  Vector.getElem_map _ c.isLt

theorem seed_below (limit : Nat) (x : Vertex q) (large : limit≤((groups q).get (block q x)).length) :
    (seed q limit).get (block q x)≤(star q (role q x).site:Price) := by
  rw [seed_at,ite_eq_left large]
  exact below ((grouped q x _).mpr rfl)

theorem back_at (limit : Nat) (c : Block q) : (back q limit).get c.rev=(seed q limit).get c := by
  rw [show (back q limit).get c.rev=_ from Vector.getElem_ofFn c.rev.isLt,Fin.rev_rev]

/-- The two numerical sweeps agree exactly with the shadow proof's seeds. -/
def computed (limit : Nat) : Vector Price (4*(8*N)) :=
  let p := input q limit
  let inward := NativeShadowSweep.values p false
  let outward := NativeShadowSweep.values p true
  Vector.ofFn (fun x => max (max (inward.get (block q x)) (outward.get (block q x).rev)) (star q (role q x).site))

theorem computed_at (limit : Nat) (x : Vertex q) : (computed q limit).get x=ShadowCompiler.price (input q limit) x := by
  rw [show (computed q limit).get x=_ from Vector.getElem_ofFn x.isLt]
  rw [NativeShadowSweep.values_exact,NativeShadowSweep.values_exact]
  rfl

theorem large_gate (limit : Nat) (x : Vertex q) (large : limit≤((groups q).get (block q x)).length) :
    (computed q limit).get x=(star q (role q x).site:Price) := by
  rw [computed_at]
  let p := input q limit
  have forward : ShadowCompiler.income p x≤(seed q limit).get (block q x) :=
    (GateSweep.decreases _ _ _ _).trans (ShadowCompiler.deposit_le p false _ _ _)
  have backward : ShadowCompiler.outgo p x≤(seed q limit).get (block q x) := by
    apply le_trans ((GateSweep.decreases _ _ _ _).trans (ShadowCompiler.deposit_le p true _ _ _))
    change (back q limit).get (block q x).rev≤_
    rw [back_at]
  exact max_eq_right (max_le (forward.trans (seed_below q limit x large)) (backward.trans (seed_below q limit x large)))

theorem acyclic (limit : Nat) (cut : Price) {x y}
    (edge : ShadowCompiler.quotientArc (input q limit) cut x y)
    (path : Bottleneck.Path (ShadowCompiler.quotientArc (input q limit) cut) y x) : x=y :=
  NativeShadowGeometry.acyclic q (seed q limit) (back q limit) cut edge path

theorem block_count : blocks q≤4*(8*N) := by
  let components := NativeRadialSCC.components (NativeWideBlocks.net (edges q 4) (mesh q 4) (macroRow q) (fun _ => true))
  have ok := NativeRadialSCC.valid (NativeWideBlocks.net (edges q 4) (mesh q 4) (macroRow q) (fun _ => true))
  have inject : Function.Injective components.2.roots.get := by
    intro x y eq
    exact (ok.root x).symm.trans ((congrArg components.2.owner.get eq).trans (ok.root y))
  change components.1≤4*(8*N)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inject

theorem rows_bound (limit : Nat) : (input q limit).rows.length≤512*q.packed.size+40*N := by
  change ((NativeWideBlocks.bank (edges q 4) (mesh q 4) (macroRow q)).map _).length≤_
  rw [List.length_map,NativeWideBlocks.bank,List.length_append]
  have full := LocalCopies.rows_size (edges q 4) (mesh q 4) (macroRow q)
  have turns := NativeWideBlocks.switches_size (m:=(NativeWideRows.demands q).length) (mesh q 4)
  have small := NativeWideRows.size q
  omega

theorem sweep_work (limit : Nat) : NativeShadowSweep.rowVisits (input q limit)≤3072*q.packed.size+336*N ∧
    NativeShadowSweep.comparisons (input q limit) false+NativeShadowSweep.comparisons (input q limit) true≤2048*q.packed.size+160*N := by
  have visits := NativeShadowSweep.row_visits (input q limit)
  have compares := NativeShadowSweep.real_comparisons (input q limit)
  have cnt := block_count q
  have rows := rows_bound q limit
  exact ⟨by omega,by omega⟩

end UndirectedSSSP.NativeShadowSeeds
