import NativeShadowSeeds
import NativeGateRangeAssembly

/-! Actual coarse dictionary addresses name the two genuine macro classes.
Large-block seeds retain their physical block IDs. Both native gate passes
carry these attained names, and erasing them recovers the numerical gates
used by the actual atom and shadow construction. -/
noncomputable section
namespace UndirectedSSSP.NativeGateNames
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeRadialCompiler (referenceGraph parameters detours radial budgets)
open NativeGroupedSolve (positive)
open NativeWideRows (entries edges mesh macroRow classify outerPrice)
open NativeWideDefining (Vertex Row role)
open NativeShadowGeometry (Price Block blocks)
open NativeDemandWords (Request)
open ReferenceShadows (Stamp)
open ReferenceGateWindows (Code erase)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "out" => referenceGraph q

abbrev batch := ReferenceOwners.compileDetours out (positive q)
def slots := DictionaryRun.count (batch q).keys*(DictionaryRun.top (batch q).keys+1)
abbrev Address := Fin (slots q)

/-- Original edge IDs consult the cached request-to-dictionary address map. -/
def original : Vector (Option (Address q)) q.packed.size :=
  let keys := ReferenceDetourLedger.originalKey (batch q)
  let names := ReferenceDetourLedger.addresses (batch q)
  keys.map (fun j => j.map names.get)

theorem original_at (i : Fin q.packed.size) : (original q).get i=
    ((ReferenceDetourLedger.originalKey (batch q)).get i).map (ReferenceDetourLedger.addresses (batch q)).get :=
  Vector.getElem_map _ i.isLt

theorem positive_named (i : Fin q.packed.size) (paid : 0<(detours q).get i) :
    ∃ a,(original q).get i=some a := by
  rw [original_at]
  cases found : (ReferenceDetourLedger.originalKey (batch q)).get i with
  | none =>
    have zero : (detours q).get i=0 := by
      change (ReferenceDetourLedger.detours (batch q)).get i=0
      rw [show (ReferenceDetourLedger.detours (batch q)).get i=_ from Vector.getElem_ofFn i.isLt,found]
      rfl
    rw [zero] at paid
    exact (lt_irrefl _ paid).elim
  | some j => exact ⟨_,rfl⟩

theorem same_detour {i j : Fin q.packed.size} {a : Address q}
    (left : (original q).get i=some a) (right : (original q).get j=some a) :
    (detours q).get i=(detours q).get j := by
  rw [original_at] at left right
  obtain ⟨u,hu,eu⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨v,hv,ev⟩ := Option.map_eq_some_iff.mp right
  have read (k : Fin (batch q).count) : (ReferenceDetourLedger.jobValues (batch q)).get k=
      ((ReferenceDetourLedger.scaled (batch q) (ReferenceDetourLedger.addresses (batch q))).get
        ((ReferenceDetourLedger.addresses (batch q)).get k)).getD 0 := Vector.getElem_ofFn k.isLt
  change (ReferenceDetourLedger.detours (batch q)).get i=(ReferenceDetourLedger.detours (batch q)).get j
  rw [show (ReferenceDetourLedger.detours (batch q)).get i=_ from Vector.getElem_ofFn i.isLt,
    show (ReferenceDetourLedger.detours (batch q)).get j=_ from Vector.getElem_ofFn j.isLt,hu,hv]
  simp only [Option.map_some,Option.getD_some,read,eu,ev]

/-- Two adjacent addresses per coarse family distinguish its two prices. -/
def family (e : Request q.numerical) : Nat :=
  match e with
  | .host _ => 0
  | .original _ op =>
    ((original q).get op.id).map (fun a => 2*a.val + if classify q e=.paidMacro then 0 else 1) |>.getD 0

theorem macro_named (e : Request q.numerical) (isMacro : classify q e≠.radial) :
    ∃ ordinal op a,e=.original ordinal op ∧ (original q).get op.id=some a ∧
      family q e=2*a.val+(if classify q e=.paidMacro then 0 else 1) ∧ family q e<2*slots q := by
  cases e with
  | host wake => exact (isMacro rfl).elim
  | original ordinal op =>
    have paid : 0<(detours q).get op.id := by
      by_contra! nonpos
      have zero := le_antisymm nonpos zero_le
      apply isMacro
      simp [classify,zero]
    obtain ⟨a,found⟩ := positive_named q op.id paid
    refine ⟨ordinal,op,a,rfl,found,?_,?_⟩
    · simp [family,found]
    · have lt := a.isLt
      simp only [family,found,Option.map_some,Option.getD_some]
      split <;> omega

def names := 2*slots q+blocks q

def stamp (value : Price) (name : Nat) : Code := value.map (fun r => toLex (r,name))

theorem erase_stamp (value : Price) (name : Nat) : erase (stamp value name)=value := by
  induction value using WithTop.recTopCoe <;> rfl

theorem stamp_finite {value : Price} {name : Nat} {tag : Stamp} :
    stamp value name=(tag:Code) ↔ value=((ofLex tag).1:Price) ∧ name=(ofLex tag).2 := by
  induction value using WithTop.recTopCoe
  · simp [stamp]
  · simp only [stamp,WithTop.map_coe,WithTop.coe_inj]
    constructor
    · intro eq
      have pair := congrArg ofLex eq
      exact ⟨congrArg Prod.fst pair,congrArg Prod.snd pair⟩
    · rintro ⟨eq,name⟩
      exact Prod.ext eq name

def row (a : Row q) : ShadowCompiler.Row (Vertex q) Code :=
  ⟨NativeWideBlocks.index a.tail,NativeWideBlocks.index a.head,
    stamp (NativeWideBlocks.price (edges q 4) a) (a.id.elim 0 (fun i => family q ((entries q).get i))),
    NativeWideBlocks.reset (macroRow q) a⟩

def corridor (a : NativeGateCuts.Cut q) : ShadowCompiler.Row (ReferenceDetours.Host out) Code :=
  ⟨a.upper,a.lower,stamp (ReferenceCorridors.price out a.edge) 0,false⟩

def front (limit : Nat) : Vector Code (blocks q) :=
  let seeds := NativeShadowSeeds.seed q limit
  Vector.ofFn fun c => stamp (seeds.get c) (2*slots q+c.val)

def back (limit : Nat) : Vector Code (blocks q) :=
  let seeds := front q limit
  Vector.ofFn fun c => seeds.get c.rev

def input (limit : Nat) : ShadowCompiler.Input (4*(8*N)) (blocks q) (ReferenceDetours.Host out) Code :=
  let base := NativeShadowSeeds.input q limit
  { owner := base.owner
    position := base.position
    radius x := stamp (base.radius x) 0
    rows := (NativeWideBlocks.bank (edges q 4) (mesh q 4) (macroRow q)).map (row q)
    corridors := (ReferenceCorridors.compile out).map (corridor q)
    front := front q limit
    back := back q limit }

theorem front_at (limit : Nat) (c : Block q) : (front q limit).get c=
    stamp ((NativeShadowSeeds.seed q limit).get c) (2*slots q+c.val) := Vector.getElem_ofFn c.isLt

theorem back_at (limit : Nat) (c : Block q) : (back q limit).get c=(front q limit).get c.rev :=
  Vector.getElem_ofFn c.isLt

theorem erase_front (limit : Nat) : (front q limit).map erase=NativeShadowSeeds.seed q limit := by
  apply Vector.ext
  intro i h
  change ((front q limit).map erase).get ⟨i,h⟩=(NativeShadowSeeds.seed q limit).get ⟨i,h⟩
  calc
    _ = erase ((front q limit).get ⟨i,h⟩) := Vector.getElem_map _ h
    _ = _ := by rw [front_at,erase_stamp]

theorem erase_back (limit : Nat) : (back q limit).map erase=NativeShadowSeeds.back q limit := by
  apply Vector.ext
  intro i h
  change ((back q limit).map erase).get ⟨i,h⟩=(NativeShadowSeeds.back q limit).get ⟨i,h⟩
  calc
    _ = erase ((back q limit).get ⟨i,h⟩) := Vector.getElem_map _ h
    _ = (NativeShadowSeeds.seed q limit).get (Fin.rev ⟨i,h⟩) := by rw [back_at,front_at,erase_stamp]
    _ = _ := (show (NativeShadowSeeds.back q limit).get ⟨i,h⟩=_ from Vector.getElem_ofFn h).symm

theorem erase_input (limit : Nat) : ReferenceGateWindows.eraseInput (input q limit)=NativeShadowSeeds.input q limit := by
  have rows : ((input q limit).rows.map (fun a =>
      (⟨a.tail,a.head,erase a.cost,a.reset⟩ : ShadowCompiler.Row (Vertex q) Price)))=
      (NativeShadowSeeds.input q limit).rows := by
    simp only [input,List.map_map]
    apply List.map_congr_left
    intro a _
    dsimp only [Function.comp_apply,row]
    rw [erase_stamp]
    rfl
  have cuts : ((input q limit).corridors.map (fun a =>
      (⟨a.tail,a.head,erase a.cost,a.reset⟩ : ShadowCompiler.Row (ReferenceDetours.Host out) Price)))=
      (NativeShadowSeeds.input q limit).corridors := by
    simp only [input,List.map_map]
    apply List.map_congr_left
    intro a _
    dsimp only [Function.comp_apply,corridor]
    rw [erase_stamp]
    rfl
  have radii : erase ∘ (input q limit).radius=(NativeShadowSeeds.input q limit).radius :=
    funext (fun x => by dsimp only [Function.comp_apply,input]; exact erase_stamp _ _)
  change (⟨(input q limit).owner,(input q limit).position,erase ∘ (input q limit).radius,
    (input q limit).rows.map (fun a => ⟨a.tail,a.head,erase a.cost,a.reset⟩),
    (input q limit).corridors.map (fun a => ⟨a.tail,a.head,erase a.cost,a.reset⟩),
    (front q limit).map erase,(back q limit).map erase⟩ : ShadowCompiler.Input _ _ _ _) = _
  rw [rows,cuts,radii,erase_front,erase_back]
  rfl

/-- The computed named sweeps preserve exactly the previously used gates. -/
theorem price_exact (limit : Nat) (x : Vertex q) :
    erase (ShadowCompiler.price (input q limit) x)=(NativeShadowSeeds.computed q limit).get x := by
  rw [NativeShadowSeeds.computed_at,←erase_input q limit,ReferenceGateWindows.erase_price]

/-- A finite directional name has an actual attaining large-block member
or an actual reset occurrence, including its original row identity. -/
inductive Origin (limit : Nat) (tag : Stamp) : Prop where
  | large (c : Block q) (x : Vertex q)
      (size : limit≤((NativeShadowSeeds.groups q).get c).length)
      (member : x∈(NativeShadowSeeds.groups q).get c)
      (minimum : (NativeShadowSeeds.seed q limit).get c=(NativeGatePrices.star q (role q x).site:Price))
      (name : tag=toLex (NativeGatePrices.star q (role q x).site,2*slots q+c.val))
  | reset (a : Row q)
      (present : a∈NativeWideBlocks.bank (edges q 4) (mesh q 4) (macroRow q))
      (enabled : NativeWideBlocks.reset (macroRow q) a=true)
      (name : tag=toLex (NativeWideBlocks.price (edges q 4) a,a.id.elim 0 (fun i => family q ((entries q).get i))))

theorem seed_origin (limit : Nat) (c : Block q) {tag : Stamp}
    (found : (front q limit).get c=(tag:Code)) : Origin q limit tag := by
  rw [front_at] at found
  obtain ⟨price,name⟩ := stamp_finite.mp found
  have large : limit≤((NativeShadowSeeds.groups q).get c).length := by
    by_contra no
    rw [NativeShadowSeeds.seed_at,ite_eq_right no] at price
    simp at price
  have nonempty : (NativeShadowSeeds.groups q).get c≠[] := by
    intro empty
    rw [NativeShadowSeeds.seed_at,ite_eq_left large,empty,NativeShadowSeeds.minimum] at price
    simp at price
  obtain ⟨x,member,attains⟩ := NativeShadowSeeds.attained (price:=fun x : Vertex q =>
    (NativeGatePrices.star q (role q x).site:Price)) nonempty
  have exact : (NativeShadowSeeds.seed q limit).get c=(NativeGatePrices.star q (role q x).site:Price) := by
    rw [NativeShadowSeeds.seed_at,ite_eq_left large,attains]
  refine .large c x large member exact ?_
  apply Prod.ext
  · exact (WithTop.coe_inj.mp (exact.symm.trans price)).symm
  · exact name.symm

theorem reached_origin (limit : Nat) (rev : Bool) {c : Block q} {tag : Stamp}
    (reached : ReferenceGateWindows.Reached (input q limit) rev c tag) : Origin q limit tag := by
  obtain ⟨source,_,initial | ⟨edge,present,enabled,_,value⟩⟩ := reached
  · cases rev
    · exact seed_origin q limit source initial
    · change (back q limit).get source=(tag:Code) at initial
      rw [back_at] at initial
      exact seed_origin q limit source.rev initial
  · obtain ⟨a,mem,rfl⟩ := List.mem_map.mp present
    refine .reset a mem enabled ?_
    change stamp (NativeWideBlocks.price (edges q 4) a) (a.id.elim 0 (fun i => family q ((entries q).get i)))=(tag:Code) at value
    exact (WithTop.coe_inj.mp value).symm

theorem origin_named (limit : Nat) {tag : Stamp} (actual : Origin q limit tag) : (ofLex tag).2<names q := by
  cases actual with
  | large c x size member minimum name =>
    rw [name]
    have bound := c.isLt
    change 2*slots q+c.val<2*slots q+blocks q
    omega
  | reset a present enabled name =>
    rw [name]
    cases id : a.id with
    | none => simp [NativeWideBlocks.reset,id] at enabled
    | some i =>
      have isMacro : classify q ((entries q).get i)≠.radial := by
        simpa only [NativeWideBlocks.reset,id,Option.elim_some,macroRow,decide_eq_true_eq] using enabled
      have bound := (macro_named q _ isMacro).choose_spec.choose_spec.choose_spec.2.2.2
      change family q ((entries q).get i)<names q
      exact bound.trans_le (Nat.le_add_right _ _)

theorem packet_origin (limit : Nat) (x : Vertex q) {p : NativeGateRangeAssembly.Packet}
    (found : (NativeGateRangeAssembly.Packets (input q limit)).get x=some p) :
    Origin q limit p.directional ∧ (ofLex p.directional).2<names q ∧
      ((ofLex p.gate).1:Price)=(NativeShadowSeeds.computed q limit).get x := by
  have actual := (NativeGateRangeAssembly.packet_seed _ _ found).elim
    (reached_origin q limit false) (reached_origin q limit true)
  refine ⟨actual,origin_named q limit actual,?_⟩
  rw [←price_exact q limit x,(NativeGateRangeAssembly.packet_exact _ _).mp found |>.2]
  rfl

theorem sweep_work (limit : Nat) : NativeShadowSweep.rowVisits (input q limit)≤3072*q.packed.size+336*N ∧
    NativeShadowSweep.comparisons (input q limit) false+NativeShadowSweep.comparisons (input q limit) true≤2048*q.packed.size+160*N := by
  have visits := NativeShadowSweep.row_visits (input q limit)
  have compares := NativeShadowSweep.real_comparisons (input q limit)
  have cnt := NativeShadowSeeds.block_count q
  have rows := NativeShadowSeeds.rows_bound q limit
  have same : (input q limit).rows.length=(NativeShadowSeeds.input q limit).rows.length := by
    simp only [input,NativeShadowSeeds.input,NativeShadowGeometry.input,List.length_map]
  rw [same] at visits compares
  exact ⟨by omega,by omega⟩

end UndirectedSSSP.NativeGateNames
