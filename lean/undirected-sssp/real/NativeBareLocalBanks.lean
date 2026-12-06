import NativeBareCompact

/-! Stage the ordinary local state representation on each actual
root-deleted fine atom. Every contiguous shortest bare suffix staying
inside the atom lifts from its native entry with the same physical row
IDs, including zero-length suffixes and parallel rows. -/
noncomputable section
namespace UndirectedSSSP.NativeBareLocalBanks

open scoped NNReal BigOperators
open LocalArms (Uses Price physical)
open OriginalLocal (Word)
open PathBound (Weighted)
open NativeBareCompact
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "M" => (ReferenceRadialAuxiliary.compile out eta positive).size
local notation "bare" => (F).bare
local notation "Atom" => NativeBareAtoms.Atom out eta positive limit nonzero
local notation "owner" => NativeBareAtoms.atom out eta positive limit nonzero
local notation "V" => vertices out eta positive limit nonzero
local notation "I" => edges out eta positive limit nonzero
local notation "graph" => graphs out eta positive limit nonzero
local notation "conn" => connected out eta positive limit nonzero
local notation "point" => site out eta positive limit nonzero
local notation "orig" => row out eta positive limit nonzero
local notation "idx" => index out eta positive limit nonzero
local notation "cap" => ReferencePivots.cap n

def source (a : Atom) : Fin (V a) := ⟨0,positiveV out eta positive limit nonzero a⟩
local notation "start" => source out eta positive limit nonzero

def banks := List.ofFn (fun a : Atom =>
    (⟨a,NativeLocalStateBank.build (graph a) (conn a) (start a)⟩ : (a : Atom) × List (LocalCopies.Arc (V a) (I a))))

theorem compiled (a : Atom) : (⟨a,NativeLocalStateBank.build (graph a) (conn a) (start a)⟩ : (z : Atom) × List (LocalCopies.Arc (V z) (I z)))∈banks out eta positive limit nonzero :=
  List.mem_ofFn.mpr ⟨a,rfl⟩

theorem price (a : Atom) (j : Fin (I a)) : Price (graph a) j=Price bare (orig a j) := by
  unfold Price
  rw [get]

theorem projects (a : Atom) {x y : Fin (V a)} {d : ℝ} (path : Weighted (physical (graph a)) x y d) :
    Weighted (physical bare) (point a x) (point a y) d := by
  induction path with
  | nil x => exact .nil _
  | cons step _ ih =>
    obtain ⟨j,e,dist⟩ := step
    exact .cons ⟨orig a j,up out eta positive limit nonzero a e,(price out eta positive limit nonzero a j).symm.trans dist⟩ ih

def pull {N : Nat} (a : Atom) (w : Word bare N) (inside : ∀i,owner (w.sites i)=a) : Word (graph a) N :=
  let hs (i : Fin N) := endpoints out eta positive limit nonzero (w.incident i) (inside _) (inside _)
  let localId (i : Fin N) := ordinal out eta positive limit nonzero a (w.ids i) (hs i)
  { sites := fun i => idx a (w.sites i)
    ids := localId
    incident := fun i => down out eta positive limit nonzero a ((row_ordinal out eta positive limit nonzero a (w.ids i) (hs i)) ▸ w.incident i) }

theorem restores {N : Nat} (a : Atom) (w : Word bare N) (inside : ∀i,owner (w.sites i)=a) (i : Fin N) :
    orig a ((pull out eta positive limit nonzero a w inside).ids i)=w.ids i :=
  row_ordinal out eta positive limit nonzero a (w.ids i) (endpoints out eta positive limit nonzero (w.incident i) (inside _) (inside _))

theorem cost {N : Nat} (a : Atom) (w : Word bare N) (inside : ∀i,owner (w.sites i)=a) :
    OriginalLocal.cost (pull out eta positive limit nonzero a w inside)=OriginalLocal.cost w := by
  unfold OriginalLocal.cost
  rw [List.map_ofFn,List.map_ofFn]
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext i
  exact (price out eta positive limit nonzero a _).trans (congrArg (Price bare) (restores out eta positive limit nonzero a w inside i))

theorem lift {N : Nat} (a : Atom) (w : Word bare N) (inside : ∀i,owner (w.sites i)=a)
    (optimal : ∀d,Weighted (physical bare) (w.sites 0) (w.sites (Fin.last N)) d → OriginalLocal.cost w≤d) :
    let word := pull out eta positive limit nonzero a w inside
    let q := NativeLocalStateBank.input (graph a) (conn a) (start a)
    let mesh := NativeLocalStateBank.mesh q (Nat.succ_pos _)
    ∃c,c.site=word.sites (Fin.last N) ∧ LocalCopies.legal mesh c ∧
      LocalWords.Lift (graph a) mesh q.macros.get (LocalCopies.native (word.sites 0) .inward) c (List.ofFn word.ids) ∧
      (List.ofFn word.ids).map (orig a)=List.ofFn w.ids := by
  let word := pull out eta positive limit nonzero a w inside
  have short (d : ℝ) (route : Weighted (physical (graph a)) (word.sites 0) (word.sites (Fin.last N)) d) : OriginalLocal.cost word≤d := by
    have path := projects out eta positive limit nonzero a route
    change Weighted (physical bare) (point a (idx a (w.sites 0))) (point a (idx a (w.sites (Fin.last N)))) d at path
    rw [site_index out eta positive limit nonzero (inside 0),site_index out eta positive limit nonzero (inside (Fin.last N))] at path
    exact (cost out eta positive limit nonzero a w inside).le.trans (optimal d path)
  obtain ⟨c,atEnd,legal,run⟩ := NativeLocalStateBank.original (graph a) (conn a) (start a) word short
  refine ⟨c,atEnd,legal,run,?_⟩
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext (restores out eta positive limit nonzero a w inside))

theorem vertex_mass : (∑ a : Atom,V a)≤Q := by
  let labels := (NativeBareAtoms.partition out eta positive limit nonzero).2.owner
  exact (NativeGroupedSlots.bucket_mass (fun x => some (labels.get x)) (List.finRange Q)).trans_eq List.length_finRange

theorem size : (∑a : Atom,(NativeLocalStateBank.build (graph a) (conn a) (start a)).length)≤8*M+4*Q := by
  apply (Finset.sum_le_sum (fun a _ => NativeLocalStateBank.original_size (graph a) (conn a) (start a))).trans
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (NativeBareCompact.mass out eta positive limit nonzero))
    (Nat.mul_le_mul_left _ (vertex_mass out eta positive limit nonzero))

private theorem bits (a : Atom) : Accounting.bits (Accounting.bits (V a+2))≤Accounting.T n+8 := by
  have small : V a<cap := NativeBareAtoms.small out eta positive limit nonzero a
  have h : cap<2^(Accounting.bits cap) := Nat.lt_log2_self
  have ub : V a+2<2^(Accounting.bits cap+2) := by rw [Nat.pow_add]; omega
  have log := (Nat.log2_lt (show V a+2≠0 by omega)).mpr ub
  have count : Accounting.bits (V a+2)≤2*NativeBareRanks.jump n := by
    unfold NativeBareRanks.jump
    change (V a+2).log2+1≤_
    omega
  exact (LocalCosts.bits_mono count).trans (NativeBareRanks.fee_bound n)

theorem shell_work : (∑a : Atom,NativeLocalStateBank.shellWork (NativeLocalStateBank.input (graph a) (conn a) (start a)))≤
    8*M+10*Q+4*Q*(3+4*(Accounting.T n+8)) := by
  let t := 3+4*(Accounting.T n+8)
  have one (a : Atom) : NativeLocalStateBank.shellWork (NativeLocalStateBank.input (graph a) (conn a) (start a))≤
      8*I a+10*V a+(4*t)*V a := by
    have h := NativeLocalStateBank.original_shell_work (graph a) (conn a) (start a)
    apply h.trans (Nat.add_le_add_left ?_ _)
    calc 4*V a*(3+4*Accounting.bits (Accounting.bits (V a+2))) ≤ 4*V a*t :=
           Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (bits out eta positive limit nonzero a)) _)
         _ = _ := by ring
  apply (Finset.sum_le_sum (fun a _ => one a)).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  have total := vertex_mass out eta positive limit nonzero
  have sum := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 (NativeBareCompact.mass out eta positive limit nonzero))
    (Nat.mul_le_mul_left 10 total)) (Nat.mul_le_mul_left (4*t) total)
  exact sum.trans_eq (by dsimp [t]; ring)

end UndirectedSSSP.NativeBareLocalBanks
