import NativeShellLinks
import NativePaidSlots

/-! A single root list and a sparse stream of indexed predecessor rows
for positive shell prices. The old traversal keeps its physical parent
order, followed by coarse, fine, stem and attainable-envelope layers. -/
noncomputable section
namespace UndirectedSSSP.NativeShortProgram
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters referenceGraph)
open ReferenceDetours (Host)
open NativeShellLinks (upper lifted radius stem envelope)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
set_option maxHeartbeats 950000
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "O" => referenceGraph q
local notation "K" => (P).block
abbrev sparse := NativePaidSlots.pack (NativeCoarseNames.names (O))

inductive Shape (n h e l : Nat) where
  | old (x : Fin n)
  | floor
  | exceptional (x : Fin h)
  | maximum (i : Fin e)
  | lift (i : Fin l)
  | coarse (x : Fin h)
  | arm (x : Fin h)
  | fixed (x : Fin n)
  | wide (x : Fin n)
  deriving DecidableEq

abbrev Node (q : mask.Quotient) := Shape q.addresses.size (referenceGraph q).reference.index.size (sparse q).size (NativeRadialStarts.liftCount q)

namespace Node
variable {q : mask.Quotient}
@[match_pattern] abbrev old (x : Fin q.addresses.size) : Node q := Shape.old x
@[match_pattern] abbrev floor : Node q := Shape.floor
@[match_pattern] abbrev exceptional (x : Host (referenceGraph q)) : Node q := Shape.exceptional x
@[match_pattern] abbrev maximum (i : Fin (sparse q).size) : Node q := Shape.maximum i
@[match_pattern] abbrev lift (i : NativeShellLinks.Lift q) : Node q := Shape.lift i
@[match_pattern] abbrev coarse (x : Host (referenceGraph q)) : Node q := Shape.coarse x
@[match_pattern] abbrev arm (x : Host (referenceGraph q)) : Node q := Shape.arm x
@[match_pattern] abbrev fixed (x : Fin q.addresses.size) : Node q := Shape.fixed x
@[match_pattern] abbrev wide (x : Fin q.addresses.size) : Node q := Shape.wide x
end Node

def price : Node q → ℝ≥0
  | .old x => (G).stage.old.label x
  | .floor => NativeGrantNames.floorPrice q
  | .exceptional x | .coarse x => radius q x
  | .maximum i => ((HostReferencePairs.reduce (O).reference.edges).get ((sparse q).roots.get i)).weight
  | .lift i => lifted q i
  | .arm x => upper q x
  | .fixed x => stem q x
  | .wide x => envelope q x

def factor (n : Nat) : ℝ≥0 := max 4194304 ((2*(parameters n).block : Nat):ℝ≥0)
def Close (a b : Node q) := price q a≤factor N*price q b ∧ price q b≤factor N*price q a

private theorem ratio {a b : Node q} {c : ℝ≥0} (lo : c≤factor N) (ab : price q a≤c*price q b) (ba : price q b≤c*price q a) :
    Close q a b := ⟨ab.trans (mul_le_mul_of_nonneg_right lo zero_le),ba.trans (mul_le_mul_of_nonneg_right lo zero_le)⟩
private theorem one : (1:ℝ≥0)≤factor N := (by norm_num : (1:ℝ≥0)≤4194304).trans (le_max_left _ _)
private theorem grow {a b : Node q} {c : ℝ≥0} (lo : c≤factor N) (small : price q a≤price q b) (big : price q b≤c*price q a) : Close q a b :=
  ⟨small.trans (le_mul_of_one_le_left zero_le (one q)),big.trans (mul_le_mul_of_nonneg_right lo zero_le)⟩

def origins : List (Node q) :=
  [.floor]++(NativeBoughtForest.roots q).map .old++
    (ReferenceWideRoots.purchases (O)).map (fun r => .exceptional r.host)++
    (List.finRange (sparse q).size).map .maximum++(List.finRange (NativeRadialStarts.liftCount q)).map .lift

theorem startup : (origins q).length*K≤702*(N+2) := by
  have sparseSize := NativePaidSlots.size (NativeCoarseNames.names (O))
  have sums := NativeRadialStarts.startup q
  unfold NativeRadialStarts.independent at sums
  have blockSize : K≤2*(N+2) := (Accounting.block_bounds N).2.trans (Nat.mul_le_mul_left 2 (Accounting.iter_le 3 N))
  have size : (origins q).length≤1+NativeRadialStarts.independent q := by
    simp only [origins,List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_finRange,NativeRadialStarts.independent]
    change (1+(NativeBoughtForest.roots q).length+(ReferenceWideRoots.purchases (O)).length+(sparse q).size+NativeRadialStarts.liftCount q)≤_
    change (sparse q).size≤_ at sparseSize
    omega
  have times := Nat.mul_le_mul_right K size
  rw [Nat.add_mul,Nat.one_mul] at times
  change NativeRadialStarts.independent q*K≤700*(N+2) at sums
  omega

def coarseSource : NativeRadialStarts.Address q → Option (Node q)
  | .inherited v => some (.old (HostReference.site (O).reference.index v))
  | .exceptional v => some (.exceptional v)
  | .maximum i => ((sparse q).owner.get i).map .maximum

def coarseParents := (NativeRadialStarts.assignments q).map (fun a => a.bind (coarseSource q))
def armSource : NativeShellLinks.Lift q ⊕ Host (O) → Node q := Sum.elim .lift .coarse
def armParents := (NativeShellLinks.arms q).map (armSource q)
def wideSource : Host (O) ⊕ Fin N → Node q := Sum.elim .arm .fixed
def wideParents := (NativeShellLinks.envelopes q).map (wideSource q)
def fixedParents :=
  let tab := NativeGrantNames.bank q
  (NativeStemNames.queries q).map (fun (o,_) => o.map (fun i => (tab.get i).elim Node.floor Node.old))

abbrev OldKnown (x : Fin N) := x∈Discovery.sites (NativeBoughtForest.trace q).records

theorem coarse_parent (x : Host (O)) (pos : 0<radius q x) :
    ∃a,(coarseParents q).get x=some a ∧ Close q (.coarse x) a ∧
      (a∈origins q ∨ ∃y : Fin N,a=.old y ∧ OldKnown q y) := by
  obtain ⟨w,read,funded,lower,upper⟩ := NativeRadialStarts.attached q x pos
  have atW : (coarseParents q).get x=coarseSource q w := (Vector.getElem_map _ x.isLt).trans (congrArg (Option.bind · (coarseSource q)) read)
  have bound (y : Node q) (amount : price q y=NativeRadialStarts.value q w) : Close q (.coarse x) y := by
    apply grow q (le_max_right _ _)
    · exact lower.trans_eq amount.symm
    · exact amount.le.trans upper
  cases w with
  | inherited v => exact ⟨_,atW,bound _ rfl,.inr ⟨_,rfl,funded⟩⟩
  | exceptional v =>
    obtain ⟨r,listed,atV,_⟩ := funded
    have used : Node.exceptional v ∈ (ReferenceWideRoots.purchases (O)).map (fun i => Node.exceptional (q:=q) i.host) := List.mem_map.mpr ⟨r,listed,congrArg _ atV⟩
    exact ⟨_,atW,bound _ rfl,.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ used)))⟩
  | maximum i =>
    obtain ⟨j,readJ,cost⟩ := NativePaidSlots.present (NativeCoarseNames.names (O)) funded
    have found : (coarseParents q).get x=some (.maximum j) := by
      rw [atW]; change (((sparse q).owner.get i).map Node.maximum)=_; rw [readJ]; rfl
    have amount : price q (.maximum j)=NativeRadialStarts.value q (.maximum i) := congrArg (fun t => ((HostReferencePairs.reduce (O).reference.edges).get t).weight) cost
    have used : Node.maximum (q:=q) j ∈ (List.finRange (sparse q).size).map .maximum := List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
    exact ⟨_,found,bound _ amount,.inl (List.mem_append_left _ (List.mem_append_right _ used))⟩

theorem arm_parent (x : Host (O)) : Close q (.arm x) ((armParents q).get x) ∧
    (((armParents q).get x)∈origins q ∨ ∃a : Host (O),((armParents q).get x)=.coarse a) := by
  let choice := (NativeShellLinks.arms q).get x
  have read : (armParents q).get x=armSource q choice := Vector.getElem_map _ x.isLt
  have cost : price q (armSource q choice)=NativeShellLinks.armPrice q choice := by cases choice <;> rfl
  obtain ⟨low,hi⟩ := NativeShellLinks.arm_link q x
  change NativeShellLinks.armPrice q choice≤_ at low
  change _≤_*NativeShellLinks.armPrice q choice at hi
  rw [read]
  have cap : (K:ℝ≥0)+1≤factor N := by
    apply le_trans _ (le_max_right _ _)
    exact_mod_cast (show K+1≤2*K by have := (P).blockPositive; omega)
  refine ⟨⟨(hi.trans_eq (congrArg _ cost.symm)).trans (mul_le_mul_of_nonneg_right cap zero_le),(cost.le.trans low).trans (le_mul_of_one_le_left zero_le (one q))⟩,?_⟩
  cases choice with
  | inl i =>
    have used : Node.lift (q:=q) i∈(List.finRange (NativeRadialStarts.liftCount q)).map .lift := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    exact .inl (List.mem_append_right _ used)
  | inr a => exact .inr ⟨a,rfl⟩

theorem fixed_parent (x : Fin N) (pos : 0<stem q x) :
    ∃a,(fixedParents q).get x=some a ∧ Close q (.fixed x) a ∧ a∈origins q := by
  obtain ⟨i,read,pay⟩ := NativeStemNames.funded q pos
  have found : (fixedParents q).get x=some (((NativeGrantNames.bank q).get i).elim Node.floor Node.old) := by
    rw [fixedParents,show (Vector.map _ _).get x=_ from Vector.getElem_map _ x.isLt]
    change Option.map _ ((NativeStemNames.queries q).get x).1=_
    rw [read]; rfl
  have clos (a : Node q) (eq : stem q x=128*price q a) : Close q (.fixed x) a := by
    apply ratio q (a:=.fixed x) (b:=a) (c:=128) ((by norm_num : (128:ℝ≥0)≤4194304).trans (le_max_left _ _)) eq.le
    have part : price q a≤stem q x := (le_mul_of_one_le_left zero_le (by norm_num : (1:ℝ≥0)≤128)).trans_eq eq.symm
    exact part.trans (le_mul_of_one_le_left zero_le (by norm_num))
  rcases pay with ⟨atI,eq⟩|⟨a,listed,atI,eq⟩
  · rw [atI] at found
    exact ⟨_,found,clos .floor eq,by simp [origins]⟩
  · rw [atI] at found
    have used : Node.old (q:=q) a∈(NativeBoughtForest.roots q).map Node.old := List.mem_map.mpr ⟨_,listed,rfl⟩
    exact ⟨_,found,clos (.old a) eq,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ used)))⟩

theorem wide_parent (x : Fin N) : Close q (.wide x) ((wideParents q).get x) ∧
    ((∃v : Host (O),(wideParents q).get x=.arm v) ∨ ∃v : Fin N,(wideParents q).get x=.fixed v) := by
  let choice := (NativeShellLinks.envelopes q).get x
  have read : (wideParents q).get x=wideSource q choice := Vector.getElem_map _ x.isLt
  have cost : price q (wideSource q choice)=NativeShellLinks.priorPrice q choice := by cases choice <;> rfl
  obtain ⟨lo,hi⟩ := NativeShellLinks.envelope_link q x
  change NativeShellLinks.priorPrice q choice≤_ at lo
  change _≤2*NativeShellLinks.priorPrice q choice at hi
  rw [read]
  refine ⟨⟨(hi.trans_eq (congrArg (2*·) cost.symm)).trans (mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ≥0)≤4194304).trans (le_max_left _ _)) zero_le),
    (cost.le.trans lo).trans (le_mul_of_one_le_left zero_le (one q))⟩,?_⟩
  cases choice with
  | inl a => exact .inl ⟨a,rfl⟩
  | inr a => exact .inr ⟨a,rfl⟩

end UndirectedSSSP.NativeShortProgram
