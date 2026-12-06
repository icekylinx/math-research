import NativeAssignedInnerClassRows

/-! For every occurrence in the actual atom slot pool retain its slot
ordinal and its genuine physical class path. The sum of their prices
is exactly the previously charged slot scan. A callback's selected
slot and class can be recovered from this same list. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedAtomReceipts
open scoped NNReal
open NativeMergeHierarchy (Tree)
open NativeCertificateRestrictions (Node)
open NativeShadowSeeds (seed back)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftPositiveScale (Input Edge)
open NativeAssignedAtomClassCatalogue (Entry rows fare)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} (b : NativeAtomBank.Bank q limit p idx ε)
local notation "K" => NativeGraftCombinedNames.Count q
local notation "Atom" => NativeAtomBank.Entry q limit p idx ε
local notation "Clock" => Tree K (Edge K) ℝ
local notation "Slot" => Atom×Clock
local notation "shape" => NativeGraftInnerSources.shape

structure Receipt (q : mask.Quotient) {limit : Nat}
    (p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)) (idx : NativeAtomCapIndex.Compiled q limit) (ε : ℝ≥0) where
  serial : Nat
  slot : NativeAtomBank.Entry q limit p idx ε × Tree (NativeGraftCombinedNames.Count q) (Edge (NativeGraftCombinedNames.Count q)) ℝ
  entry : Entry (NativeGraftInnerSources.shape slot.1)

local notation "R" => Receipt q p idx ε

def ticket (serial : Nat) (z : Slot) (a : Entry (shape z.1)) : R := ⟨serial,z,a⟩

def collect : Nat→List Slot→List R
  | _,[] => []
  | i,z::zs => (rows (shape z.1) z.2 none).map (ticket i z)++collect (i+1) zs

theorem listed (i k : Nat) (zs : List Slot) (z : Slot) (read : zs[k]?=some z)
    (a : Entry (shape z.1)) (held : a∈rows (shape z.1) z.2 none) :
    ticket (i+k) z a∈collect i zs := by
  induction zs generalizing i k with
  | nil => simp at read
  | cons u us ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at read
      subst u
      simpa only [collect,Nat.add_zero] using
        (List.mem_append_left (collect (i+1) us) (List.mem_map_of_mem (f:=ticket i z) held))
    | succ k =>
      have yes : us[k]?=some z := by simpa using read
      have next := ih (i+1) k yes
      rw [show i+1+k=i+(k+1) by omega] at next
      exact List.mem_append_right _ next

theorem lookup (i : Nat) (zs : List Slot) (r : R) (seen : r∈collect i zs) :
    ∃j,r.serial=i+j ∧ zs[j]?=some r.slot ∧ r.entry∈rows (shape r.slot.1) r.slot.2 none := by
  induction zs generalizing i with
  | nil => simp [collect] at seen
  | cons z zs ih =>
    rcases List.mem_append.mp seen with head|tail
    · obtain ⟨v,present,rfl⟩ := List.mem_map.mp head
      exact ⟨0,by simp [ticket],rfl,present⟩
    · obtain ⟨k,eq,read,actual⟩ := ih (i+1) tail
      exact ⟨k+1,by omega,by simpa using read,actual⟩

def price (r : R) := fare r.entry

theorem sum (i : Nat) (zs : List Slot) :
    ((collect i zs).map price).sum=(zs.map NativeAssignedAtomDirectoryBudget.charge).sum := by
  induction zs generalizing i with
  | nil => rfl
  | cons z zs ih =>
    simp only [collect,List.map_append,List.sum_append,List.map_map,List.map_cons,List.sum_cons]
    change (((rows (shape z.1) z.2 none).map fare).sum)+_=_
    rw [NativeAssignedAtomClassCatalogue.sum,ih] <;> rfl

variable (C : Nat) (cp : 0<C)
local notation "pool" => NativeInnerScaleSlots.pool b C cp

def book : List R := collect 0 pool

theorem bounds (eps : 0<ε) :
    (ε:ℝ)*((book b C cp).map price).sum≤172860*(q.addresses.size:ℝ) := by
  rw [book,sum]
  exact NativeAssignedAtomDirectoryBudget.input b C cp eps

theorem actual (eps : 0<ε) (r : R) (held : r∈book b C cp) :
    pool[r.serial]?=some r.slot ∧ 0<r.entry.unit ∧ 0≤price r := by
  obtain ⟨j,pos,read,atA⟩ := lookup 0 pool r held
  simp only [Nat.zero_add] at pos
  rw [pos]
  have mem {A : Type} {xs : List A} {j : Nat} {z : A} (eq : xs[j]?=some z) : z∈xs := by
    induction xs generalizing j with
    | nil => simp at eq
    | cons x xs ih =>
      cases j with
      | zero => exact List.mem_cons.mpr (.inl (Option.some.inj eq).symm)
      | succ j => exact List.mem_cons_of_mem _ (ih (j:=j) eq)
  have inside := mem read
  have align := NativeInnerScaleSlots.valid b C cp eps r.slot inside
  exact ⟨read,NativeAssignedAtomClassCatalogue.positive _ _ align none _ atA,
    NativeAssignedAtomClassCatalogue.nonnegative _ _ align none _ atA⟩

theorem selected (a : Atom) (T : Clock) (read : NativeInnerScaleSlots.read b C cp a=some T)
    {l r : Input K} {L R' : Clock} {e : Edge K} {g}
    (inside : NativeInnerScaleOwners.Slice (shape a) T (.join l e r) (.join L g R')) :
    ∃v∈book b C cp,v.slot=(a,T) ∧ v.entry.unit=g.height ∧
      (Tree.join l e r).leaves⊆v.entry.node.tree.leaves := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (NativeInnerScaleSlots.selected b C cp a T read)
  have exactRead : pool[j]?=some (a,T) := by simp [hj,eq]
  obtain ⟨row,atRow,unit,support⟩ := NativeAssignedInnerClassRows.fork inside
  exact ⟨ticket (0+j) (a,T) row,listed 0 j pool (a,T) exactRead row atRow,rfl,unit,support⟩

private theorem edges {k : Nat} {t : Input k} (u : Node t) : u.tree.links⊆t.links := by
  induction u with
  | root => exact fun _ h=>h
  | left a ih => exact fun _ h=>List.mem_cons_of_mem _ (List.mem_append_left _ (ih h))
  | right a ih => exact fun _ h=>List.mem_cons_of_mem _ (List.mem_append_right _ (ih h))

theorem roads (eps : 0<ε) (r : R) (e : Edge K) (inClass : e∈r.entry.node.tree.links) :
    ∃leg : NativeClockGaps.Leg (NativeSelectedPaths.graph q.numerical) (NativeGraftCombinedNames.points q) e.tail e.head,
      leg.cost≤(e.id:ℝ) :=
  NativeGraftInnerSources.route r.slot.1 eps e (edges r.entry.node inClass)

end UndirectedSSSP.NativeAssignedAtomReceipts
