import HardHosts
import BodyEnvelopes
import NativePrices

/-! Original-ID role registration before any window or container choice.
The logical old bases keep separate direct, passive, and terminal clone
addresses. Every traversable operation carries its original incidence. -/

noncomputable section

namespace UndirectedSSSP.NativeRoles

open scoped NNReal
open OriginalOutput (Incident OriginalWalk)
open PhysicalBusiness (Order Phase)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}

inductive Role where
  | hard
  | entry
  | receipt
  | sentinel
  | early
  | late
  | earlyClone
  | lateClone
  deriving DecidableEq, Repr

structure Address (n : Nat) where
  site : Fin n
  role : Role
  deriving DecidableEq, Repr

def Role.slot : Role → Fin 8
  | .hard => 0
  | .entry => 1
  | .receipt => 2
  | .sentinel => 3
  | .early => 4
  | .late => 5
  | .earlyClone => 6
  | .lateClone => 7

private theorem slot_injective : Function.Injective Role.slot := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact False.elim ((by decide : ¬ _ = _) h)

def Address.index (a : Address n) : Fin (8 * n) :=
  ⟨8 * a.site.val + a.role.slot.val, by
    have fits := a.site.isLt
    have valid := a.role.slot.isLt
    omega⟩

theorem Address.index_injective : Function.Injective (@Address.index n) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have value : 8 * x.val + a.slot.val = 8 * y.val + b.slot.val := congrArg Fin.val h
  have sa := a.slot.isLt
  have sb := b.slot.isLt
  have site : x = y := Fin.ext (by omega)
  have role : a = b := slot_injective (Fin.ext (by omega))
  obtain rfl := site
  obtain rfl := role
  rfl

def Role.real : Role → Bool
  | .hard | .sentinel | .early | .late => true
  | _ => false

def Role.kind : Role → ProxyCalendar.Kind
  | .sentinel => .firstGroup
  | .early => .early
  | .late => .late
  | _ => .hard

structure SiteData (n b : Nat) where
  hard : Bool
  body : Option (Fin b)
  host : Fin n
  radius : ℝ≥0
  budget : ℝ≥0
  envelope : BodyEnvelopes.Values ℝ

abbrev Table (n b : Nat) := Vector (SiteData n b) n

/-- Each per-vertex registration reads the two compiled tables once. Host
recovery and envelope evaluation are shared across every role and row. -/
def table (g : HardeningPipeline.Geometry es p) : Table n g.bodyCount :=
  let hosts := HardHosts.fromGeometry g
  let envelopes := (BodyEnvelopes.fromGeometry g).values
  Vector.ofFn fun v => ⟨g.stage.hard.get v,g.owner.get v,(hosts.get v).getD v,
    g.stage.radii.label v,g.budget.get v,envelopes.get v⟩

theorem table_read (g : HardeningPipeline.Geometry es p) (v : Fin n) :
    (table g).get v = ⟨g.stage.hard.get v,g.owner.get v,((HardHosts.fromGeometry g).get v).getD v,
      g.stage.radii.label v,g.budget.get v,(BodyEnvelopes.fromGeometry g).values.get v⟩ :=
  Vector.getElem_ofFn v.isLt

theorem host_sound (g : HardeningPipeline.Geometry es p) (v : Fin n) :
    let row := (table g).get v
    g.stage.hard.get row.host = true ∧
      OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es)) row.host v row.radius := by
  obtain ⟨h,lookup,marked,walk⟩ := HardHosts.fromGeometry_exact g v
  simpa only [table_read,lookup,Option.getD_some] using And.intro marked walk

def available (hard : Bool) : List Role :=
  if hard then [.hard] else [.entry,.receipt,.sentinel,.early,.late,.earlyClone,.lateClone]

def tickets {b : Nat} (data : Table n b) : List (Address n) :=
  (List.finRange n).flatMap fun v => ((available (data.get v).hard).map fun r => ⟨v,r⟩)

theorem ticket_iff {b : Nat} (data : Table n b) (v : Fin n) (r : Role) :
    (⟨v,r⟩ : Address n) ∈ tickets data ↔ r ∈ available (data.get v).hard := by
  constructor
  · intro found
    obtain ⟨x,_,read⟩ := List.mem_flatMap.mp found
    obtain ⟨role,inside,eq⟩ := List.mem_map.mp read
    cases eq
    exact inside
  · intro role
    exact List.mem_flatMap.mpr ⟨v,List.mem_finRange v,List.mem_map.mpr ⟨r,role,rfl⟩⟩

theorem tickets_size {b : Nat} (data : Table n b) : (tickets data).length ≤ 7 * n := by
  have count (xs : List (Fin n)) :
      (xs.flatMap fun v => ((available (data.get v).hard).map fun r => (⟨v,r⟩ : Address n))).length ≤ 7 * xs.length := by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      have cap : (available (data.get x).hard).length ≤ 7 := by cases (data.get x).hard <;> simp [available]
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
      omega
  simpa [tickets] using count (List.finRange n)

def phase {b : Nat} (cache : Table n b) (a : Address n) : Phase :=
  let data := cache.get a.site
  match a.role with
  | .sentinel => .sentinel data.radius data.envelope.b.eval
  | .early => .early data.radius data.envelope.beta
  | .late => .late data.radius data.envelope.beta
  | _ => .hard

structure Placement (n : Nat) where
  root : Address n → Nat
  container : Address n → Nat

def fire {b : Nat} (cache : Table n b) (placed : Placement n) (a : Address n) : ProxyCalendar.Fire :=
  ⟨0,a.index.val,placed.root a,((cache.get a.site).body.map Fin.val).getD 0,
    placed.container a,a.role.kind,0⟩

def adjusted {b : Nat} (cache : Table n b) (bottom : Address n → ℝ) (a : Address n) (z : ℝ≥0) : ℝ :=
  let data := cache.get a.site
  match a.role with
  | .hard => z
  | _ => PhysicalPrices.passive z data.radius data.envelope.a.eval (bottom a)

theorem adjusted_mono {b : Nat} (cache : Table n b) (bottom : Address n → ℝ) (a : Address n) :
    Monotone (adjusted cache bottom a) := by
  intro x y xy
  change (x : ℝ) ≤ y at xy
  cases a with
  | mk v role => cases role <;> simp only [adjusted, PhysicalPrices.passive] <;> linarith

inductive Dispatch (n : Nat) where
  | passive
  | direct (callback : Address n)
  | terminal (callback : Address n)
  | ready

inductive Effect : Role → Type where
  | write (slot : Order) : Effect r
  | scalar (actual : r.real = true) : Effect r

structure Target where
  role : Role
  effect : Effect role

structure Source (n : Nat) where
  role : Role
  launch : Dispatch n

abbrev Edges (n m : Nat) := OriginalRows.Input n m ℝ≥0

/-- A physical operation retains the exact numbered incidence and decides
its data or scalar slot without reference to tentative distances. -/
structure Operation (edges : Edges n m) where
  tail : Address n
  head : Address n
  id : Fin m
  original : Incident (OriginalRows.graph edges) id tail.site (edges.get id).weight head.site
  dispatch : Dispatch n
  effect : Effect head.role

def Operation.row {b : Nat} {edges : Edges n m} (cache : Table n b) (placed : Placement n)
    (op : Operation edges) : PhysicalBusiness.Row (OriginalRows.graph edges) Address.site op.tail :=
  match op.effect with
  | .write slot => .physical op.head op.id (edges.get op.id).weight op.original slot
  | .scalar _ => .scalar op.head op.id (edges.get op.id).weight op.original (fire cache placed op.head) (phase cache op.head)

structure ReadyPlacement where
  item : Nat
  root : Nat
  body : Nat
  container : Nat

def Operation.batch {b : Nat} {edges : Edges n m} (cache : Table n b) (placed : Placement n)
    (ready : Operation edges → Option ReadyPlacement) (op : Operation edges) :
    Option (PhysicalBusiness.Batch (OriginalRows.graph edges) Address.site) :=
  let run donor : PhysicalBusiness.Batch (OriginalRows.graph edges) Address.site := ⟨op.tail,donor,[op.row cache placed]⟩
  match op.dispatch with
  | .passive => none
  | .direct callback => some (run (.direct callback.index.val))
  | .terminal callback => some (run (.terminal callback.index.val))
  | .ready => (ready op).map fun a => run (.ready a.item a.root a.body a.container)

private def direct (v : Fin n) (r : Role) : Source n := ⟨r,.direct ⟨v,r⟩⟩
private def terminal (v : Fin n) (r clone : Role) : Source n := ⟨clone,.terminal ⟨v,r⟩⟩

private def interiorTargets : List Target :=
  [⟨.receipt,.write .receipt⟩,⟨.earlyClone,.write .receipt⟩,⟨.lateClone,.write .receipt⟩]

private def wakeTargets : List Target :=
  [⟨.sentinel,.scalar rfl⟩,⟨.early,.scalar rfl⟩,⟨.late,.scalar rfl⟩]

private def externalTargets (hard : Bool) : List Target :=
  if hard then [⟨.hard,.write .direct⟩,⟨.hard,.scalar rfl⟩]
  else [⟨.entry,.write .receipt⟩,⟨.entry,.write .exterior⟩,⟨.sentinel,.write .direct⟩,
    ⟨.early,.write .direct⟩,⟨.late,.write .direct⟩] ++ wakeTargets

private def bodyMatch {b : Nat} (cache : Table n b) (x y : Fin n) : Bool :=
  match (cache.get x).body,(cache.get y).body with
  | some a,some b => a == b
  | _,_ => false

def strong {b : Nat} (cache : Table n b) (factor : ℝ≥0) (x y : Fin n) (w : ℝ≥0) : Bool :=
  decide (factor * ((cache.get x).radius + (cache.get y).radius) ≤ w)

/-- Early high tails are legal on nonstrong sum-reaching rows and guarded
sub-sum descents. Late tails are always reserved for the low case and also
serve high strong/ascent cases. -/
def earlyEligible {b : Nat} (cache : Table n b) (factor : ℝ≥0) (x y : Fin n) (w : ℝ≥0) : Bool :=
  !(strong cache factor x y w) &&
    (decide ((cache.get x).radius + (cache.get y).radius ≤ w) ||
      decide ((cache.get y).radius < (cache.get x).radius))

def externalSources {b : Nat} (cache : Table n b) (factor : ℝ≥0) (x y : Fin n) (w : ℝ≥0) : List (Source n) :=
  if (cache.get x).hard then [direct x .hard]
  else [direct x .late, terminal x .late .lateClone] ++
    (if earlyEligible cache factor x y w then [direct x .early, terminal x .early .earlyClone] else [])

private def interiorSources (x : Fin n) : List (Source n) := [⟨.entry,.passive⟩,⟨.receipt,.passive⟩,
  direct x .late,terminal x .late .lateClone]

private def activeSources (x : Fin n) : List (Source n) :=
  [direct x .sentinel,direct x .late,terminal x .late .lateClone,⟨.receipt,.ready⟩]

def attach (edges : Edges n m) (i : Fin m) (x y : Fin n)
    (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    (source : Source n) (target : Target) : Operation edges :=
  ⟨⟨x,source.role⟩,⟨y,target.role⟩,i,inc,source.launch,target.effect⟩

private def scatter (edges : Edges n m) (i : Fin m) (x y : Fin n)
    (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    (sources : List (Source n)) (targets : List Target) : List (Operation edges) :=
  sources.flatMap fun a => targets.map (attach edges i x y inc a)

def directed {b : Nat} (edges : Edges n m) (cache : Table n b) (factor : ℝ≥0) (i : Fin m) (x y : Fin n)
    (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y) : List (Operation edges) :=
  if !(cache.get x).hard && !(cache.get y).hard && bodyMatch cache x y then
    scatter edges i x y inc (interiorSources x) interiorTargets ++ scatter edges i x y inc (activeSources x) wakeTargets
  else scatter edges i x y inc (externalSources cache factor x y (edges.get i).weight) (externalTargets (cache.get y).hard)

def edgeRows {b : Nat} (edges : Edges n m) (cache : Table n b) (factor : ℝ≥0) (i : Fin m) : List (Operation edges) :=
  let e := edges.get i
  let go : Incident (OriginalRows.graph edges) i e.left e.weight e.right := ⟨e,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  directed edges cache factor i e.left e.right go ++ directed edges cache factor i e.right e.left go.reverse

def operations {b : Nat} (edges : Edges n m) (cache : Table n b) (factor : ℝ≥0) : List (Operation edges) :=
  (List.finRange m).flatMap (edgeRows edges cache factor)

/-- Host wakes are scalar-only rows and are stored independently from the
raw input of their late terminal. -/
structure Wake (n : Nat) where
  host : Fin n
  guest : Fin n
  beta : ℝ

def wakes {b : Nat} (cache : Table n b) : List (Wake n) :=
  (List.finRange n).filterMap fun v =>
    let d := cache.get v
    if d.hard then none else some ⟨d.host,v,d.envelope.beta⟩

def Wake.batch {edges : Edges n m} {b : Nat} (cache : Table n b) (placed : Placement n) (wake : Wake n) :
    PhysicalBusiness.Batch (OriginalRows.graph edges) Address.site :=
  let host : Address n := ⟨wake.host,.hard⟩
  let guest : Address n := ⟨wake.guest,.late⟩
  ⟨host,.direct host.index.val,[.hostWake (fire cache placed guest) wake.beta]⟩


private theorem scatter_size {edges : Edges n m} (i : Fin m) (x y : Fin n)
    (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    (sources : List (Source n)) (targets : List Target) :
    (scatter edges i x y inc sources targets).length = sources.length * targets.length := by
  induction sources with
  | nil => simp [scatter]
  | cons x xs ih => simp [scatter, Nat.add_mul, Nat.add_comm]

theorem directed_size {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0) (i : Fin m) (x y : Fin n)
    (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y) :
    (directed edges cache factor i x y inc).length ≤ 32 := by
  unfold directed
  split
  · simp [scatter_size, interiorSources, activeSources, interiorTargets, wakeTargets]
  · rw [scatter_size]
    have send : (externalSources cache factor x y (edges.get i).weight).length ≤ 4 := by
      unfold externalSources
      split
      · simp
      · split <;> simp
    have receive : (externalTargets (cache.get y).hard).length ≤ 8 := by
      unfold externalTargets
      split <;> decide
    exact Nat.mul_le_mul send receive

theorem operations_size {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0) :
    (operations edges cache factor).length ≤ 64 * m := by
  have bound (ids : List (Fin m)) : (ids.flatMap (edgeRows edges cache factor)).length ≤ 64 * ids.length := by
    induction ids with
    | nil => simp
    | cons i ids ih =>
      have edge : (edgeRows edges cache factor i).length ≤ 64 := by
        unfold edgeRows
        rw [List.length_append]
        exact Nat.add_le_add (directed_size cache factor ..) (directed_size cache factor ..)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  simpa [operations] using bound (List.finRange m)

theorem wakes_size {b : Nat} (cache : Table n b) : (wakes cache).length ≤ n := by
  unfold wakes
  exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

theorem wake_host (g : HardeningPipeline.Geometry es p) (wake : Wake n) (found : wake ∈ wakes (table g)) :
    g.stage.hard.get wake.host = true ∧
      OriginalWalk (OriginalRows.graph (HardeningPipeline.edges es)) wake.host wake.guest
        (g.stage.radii.label wake.guest) := by
  obtain ⟨v,_,whereFrom⟩ := List.mem_filterMap.mp found
  dsimp only at whereFrom
  split at whereFrom
  · contradiction
  · obtain rfl := (Option.some.inj whereFrom).symm
    simpa only [table_read] using host_sound g v

def Operation.passive {edges : Edges n m} (op : Operation edges) : Bool :=
  match op.dispatch,op.effect with
  | .passive,.write .receipt => true
  | _,_ => false

abbrev RawTable (n : Nat) := Vector (List (Address n × ℝ≥0)) (8 * n)

def registerRaw {edges : Edges n m} (table : RawTable n) (op : Operation edges) : RawTable n :=
  let tail := op.tail.index
  if op.passive then table.set tail.val ((op.head,(edges.get op.id).weight) :: table.get tail) tail.isLt
  else table

theorem register_get {edges : Edges n m} (table : RawTable n) (op : Operation edges) (x : Address n) :
    (registerRaw table op).get x.index =
      if op.passive = true ∧ op.tail = x then (op.head,(edges.get op.id).weight) :: table.get x.index
      else table.get x.index := by
  by_cases active : op.passive = true
  · by_cases here : op.tail = x
    · subst x
      simp only [registerRaw,active,ite_true,and_self]
      exact Vector.getElem_set_self _
    · have ne : op.tail.index.val ≠ x.index.val := fun h => here (Address.index_injective (Fin.ext h))
      simp only [registerRaw,active,ite_true,true_and,ite_eq_right here]
      exact Vector.getElem_set_ne op.tail.index.isLt x.index.isLt ne
  · simp [registerRaw,active]

def rawTable {edges : Edges n m} (ops : List (Operation edges)) : RawTable n :=
  ops.foldl registerRaw (Vector.replicate (8 * n) [])

theorem raw_membership {edges : Edges n m} (ops : List (Operation edges)) (x y : Address n) (w : ℝ≥0) :
    (y,w) ∈ (rawTable ops).get x.index ↔
    ∃ op ∈ ops, op.passive = true ∧ op.tail = x ∧ op.head = y ∧ (edges.get op.id).weight = w := by
  have fold (ops : List (Operation edges)) (start : RawTable n) :
      (y,w) ∈ (ops.foldl registerRaw start).get x.index ↔ (y,w) ∈ start.get x.index ∨
        ∃ op ∈ ops, op.passive = true ∧ op.tail = x ∧ op.head = y ∧ (edges.get op.id).weight = w := by
    induction ops generalizing start with
    | nil => simp
    | cons first rest ih =>
      rw [List.foldl_cons, ih, register_get]
      by_cases fits : first.passive = true ∧ first.tail = x
      · simp only [ite_eq_left fits,List.mem_cons,Prod.mk.injEq]
        constructor
        · rintro ((⟨head,weight⟩ | old) | ⟨op,member,same⟩)
          · exact .inr ⟨first,.inl rfl,fits.1,fits.2,head.symm,weight.symm⟩
          · exact .inl old
          · exact .inr ⟨op,.inr member,same⟩
        · rintro (old | ⟨op,rfl | member,active,tail,head,weight⟩)
          · exact .inl (.inr old)
          · exact .inl (.inl ⟨head.symm,weight.symm⟩)
          · exact .inr ⟨op,member,active,tail,head,weight⟩
      · simp only [ite_eq_right fits,List.mem_cons]
        constructor
        · rintro (old | ⟨op,member,same⟩)
          · exact .inl old
          · exact .inr ⟨op,.inr member,same⟩
        · rintro (old | ⟨op,rfl | member,active,tail,head,weight⟩)
          · exact .inl old
          · exact (fits ⟨active,tail⟩).elim
          · exact .inr ⟨op,member,active,tail,head,weight⟩
  have empty : (Vector.replicate (8 * n) ([] : List (Address n × ℝ≥0))).get x.index = [] :=
    Vector.getElem_replicate x.index.isLt
  simpa only [rawTable,empty,List.not_mem_nil,false_or] using fold ops (Vector.replicate (8 * n) [])

theorem raw_actual {edges : Edges n m} (ops : List (Operation edges)) (x y : Address n) (w : ℝ≥0)
    (found : (y,w) ∈ (rawTable ops).get x.index) :
    ∃ i, Incident (OriginalRows.graph edges) i x.site w y.site := by
  obtain ⟨op,_,_,rfl,rfl,rfl⟩ := (raw_membership ops x y w).mp found
  exact ⟨op.id,op.original⟩

/-- Materialize once the physical rows, wake rows, and O(n) indexed tickets.
Absent ready placements leave those logical alternatives in `operations`.
Each returned direct/terminal/ready batch retains an actual donor address. -/
def compile (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (ready : Operation (HardeningPipeline.edges es) → Option ReadyPlacement) :
    PhysicalBusiness.GraphRows (OriginalRows.graph (HardeningPipeline.edges es)) Address.site :=
  let cache := table g
  let stream := operations (HardeningPipeline.edges es) cache factor
  let indexed := rawTable stream
  let business := stream.filterMap (Operation.batch cache placed ready)
  ⟨tickets cache,(fun a => indexed.get a.index),raw_actual stream,business ++ (wakes cache).map (Wake.batch cache placed)⟩

theorem compile_batches (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (ready : Operation (HardeningPipeline.edges es) → Option ReadyPlacement) :
    (compile g factor placed ready).batches.length ≤ 64 * m + n := by
  unfold compile
  rw [List.length_append,List.length_map]
  exact Nat.add_le_add ((List.length_filterMap_le _ _).trans (operations_size _ _)) (wakes_size _)


/-- Logical roles with an old base in common still have distinct physical
slots. Later band and virtual-group placement uses the old base only. -/
def Role.oldBase : Role → Role
  | .sentinel => .receipt
  | .earlyClone => .early
  | .lateClone => .late
  | r => r

def Address.oldBase (a : Address n) : Address n := ⟨a.site,a.role.oldBase⟩

private theorem scatter_roles {edges : Edges n m} {b : Nat} (cache : Table n b)
    (id : Fin m) (x y : Fin n) (inc : Incident (OriginalRows.graph edges) id x (edges.get id).weight y)
    (src : List (Source n)) (dst : List Target)
    (sources : ∀ a ∈ src, a.role ∈ available (cache.get x).hard)
    (targets : ∀ a ∈ dst, a.role ∈ available (cache.get y).hard)
    {op : Operation edges} (found : op ∈ scatter edges id x y inc src dst) :
    op.tail ∈ tickets cache ∧ op.head ∈ tickets cache ∧ op.id = id := by
  obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp found
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp rest
  exact ⟨(ticket_iff cache _ _).mpr (sources a ha),(ticket_iff cache _ _).mpr (targets z hz),rfl⟩

private theorem interiorSources_soft (x : Fin n) (a : Source n) (h : a ∈ interiorSources x) :
    a.role ∈ available false := by
  simp only [interiorSources,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [available,direct,terminal]

private theorem activeSources_soft (x : Fin n) (a : Source n) (h : a ∈ activeSources x) :
    a.role ∈ available false := by
  simp only [activeSources,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [available,direct,terminal]

private theorem interiorTargets_soft (a : Target) (h : a ∈ interiorTargets) : a.role ∈ available false := by
  simp only [interiorTargets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [available]

private theorem wakeTargets_soft (a : Target) (h : a ∈ wakeTargets) : a.role ∈ available false := by
  simp only [wakeTargets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [available]

private theorem externalSources_live {b : Nat} (cache : Table n b) (factor : ℝ≥0) (x y : Fin n) (w : ℝ≥0)
    (a : Source n) (h : a ∈ externalSources cache factor x y w) : a.role ∈ available (cache.get x).hard := by
  unfold externalSources at h
  split at h
  · rename_i hard
    obtain rfl : a = direct x .hard := by simpa using h
    simp [available,hard,direct]
  · rename_i soft
    split at h
    · simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [available,soft,direct,terminal]
    · simp only [List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> simp [available,soft,direct,terminal]

private theorem externalTargets_live (hard : Bool) (a : Target) (h : a ∈ externalTargets hard) :
    a.role ∈ available hard := by
  cases hard
  · simp only [externalTargets,Bool.false_eq_true,ite_false,List.mem_append] at h
    rcases h with initial | waking
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at initial
      rcases initial with rfl | rfl | rfl | rfl | rfl <;> simp [available]
    · exact wakeTargets_soft a waking
  · simp only [externalTargets,ite_true,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> simp [available]

/-- Registration addresses only actual roles of the endpoint vertices. The
edge index remains exactly the original index being scattered. -/
theorem directed_roles {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0) (i : Fin m) (x y : Fin n)
    (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    {op : Operation edges} (found : op ∈ directed edges cache factor i x y inc) :
    op.tail ∈ tickets cache ∧ op.head ∈ tickets cache ∧ op.id = i := by
  unfold directed at found
  split at found
  · rename_i inside
    have soft : (cache.get x).hard = false ∧ (cache.get y).hard = false := by
      have clean : (!(cache.get x).hard) = true ∧ (!(cache.get y).hard) = true ∧ bodyMatch cache x y = true := by
        simpa only [Bool.and_eq_true, and_assoc] using inside
      exact ⟨by simpa using clean.1, by simpa using clean.2.1⟩
    obtain ⟨softX,softY⟩ := soft
    rcases List.mem_append.mp found with pass | send
    · exact scatter_roles cache _ _ _ _ _ _
        (fun a ha => softX ▸ interiorSources_soft _ a ha) (fun a ha => softY ▸ interiorTargets_soft a ha) pass
    · exact scatter_roles cache _ _ _ _ _ _
        (fun a ha => softX ▸ activeSources_soft _ a ha) (fun a ha => softY ▸ wakeTargets_soft a ha) send
  · exact scatter_roles cache _ _ _ _ _ _ (externalSources_live cache factor x y _) (externalTargets_live _) found

theorem operations_roles {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0) {op : Operation edges}
    (found : op ∈ operations edges cache factor) :
    op.tail ∈ tickets cache ∧ op.head ∈ tickets cache ∧ op ∈ edgeRows edges cache factor op.id := by
  obtain ⟨j,_,built⟩ := List.mem_flatMap.mp found
  have cap : op.tail ∈ tickets cache ∧ op.head ∈ tickets cache ∧ op.id = j := by
    rcases List.mem_append.mp built with forward | reverse
    · exact directed_roles cache factor j _ _ _ forward
    · exact directed_roles cache factor j _ _ _ reverse
  exact ⟨cap.1,cap.2.1,cap.2.2.symm ▸ built⟩

private theorem directed_passive_body {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0)
    (i : Fin m) (x y : Fin n) (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    {op : Operation edges} (found : op ∈ directed edges cache factor i x y inc)
    (passive : op.passive = true) : ∃ j, (cache.get op.tail.site).body = some j ∧
      (cache.get op.head.site).body = some j := by
  unfold directed at found
  split at found
  · rename_i inside
    have clean : (!(cache.get x).hard) = true ∧ (!(cache.get y).hard) = true ∧ bodyMatch cache x y = true := by
      simpa only [Bool.and_eq_true,and_assoc] using inside
    have matchBodies := clean.2.2
    rcases List.mem_append.mp found with pass | send
    · obtain ⟨src,_,built⟩ := List.mem_flatMap.mp pass
      obtain ⟨dst,_,rfl⟩ := List.mem_map.mp built
      cases first : (cache.get x).body with
      | none => simp [bodyMatch,first] at matchBodies
      | some j =>
        cases second : (cache.get y).body with
        | none => simp [bodyMatch,first,second] at matchBodies
        | some k =>
          have same : j=k := by simpa [bodyMatch,first,second] using matchBodies
          exact ⟨j,first,same.symm ▸ second⟩
    · obtain ⟨src,srcMem,built⟩ := List.mem_flatMap.mp send
      obtain ⟨dst,_,rfl⟩ := List.mem_map.mp built
      simp only [activeSources,List.mem_cons,List.not_mem_nil,or_false] at srcMem
      rcases srcMem with rfl | rfl | rfl | rfl <;> simp [Operation.passive,attach,direct,terminal] at passive
  · obtain ⟨src,srcMem,built⟩ := List.mem_flatMap.mp found
    obtain ⟨dst,_,rfl⟩ := List.mem_map.mp built
    unfold externalSources at srcMem
    split at srcMem
    · obtain rfl : src = direct x .hard := by simpa using srcMem
      simp [Operation.passive,attach,direct] at passive
    · split at srcMem
      · simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at srcMem
        rcases srcMem with rfl | rfl | rfl | rfl <;> simp [Operation.passive,attach,direct,terminal] at passive
      · simp only [List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at srcMem
        rcases srcMem with rfl | rfl <;> simp [Operation.passive,attach,direct,terminal] at passive

/-- A passive raw propagation stays within one actual soft body. Exterior
crossings are registered as callback or ready rows instead. -/
theorem passive_body {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0) {op : Operation edges}
    (found : op ∈ operations edges cache factor) (passive : op.passive = true) :
    ∃ j, (cache.get op.tail.site).body = some j ∧ (cache.get op.head.site).body = some j := by
  obtain ⟨id,_,built⟩ := List.mem_flatMap.mp found
  rcases List.mem_append.mp built with forward | reverse
  · exact directed_passive_body cache factor id _ _ _ forward passive
  · exact directed_passive_body cache factor id _ _ _ reverse passive

private def Role.ofSlot (slot : Fin 8) : Role :=
  match slot.val with
  | 0 => .hard
  | 1 => .entry
  | 2 => .receipt
  | 3 => .sentinel
  | 4 => .early
  | 5 => .late
  | 6 => .earlyClone
  | _ => .lateClone

private theorem Role.ofSlot_slot (r : Role) : Role.ofSlot r.slot = r := by cases r <;> rfl

/-- A real callback carries the dense numeric address. Decode this index
without a search through either the previous role or the physical graph. -/
def Address.decode (fallback : Fin n) (index : Nat) : Address n :=
  ⟨if fits : index / 8 < n then ⟨index / 8,fits⟩ else fallback,
    Role.ofSlot ⟨index % 8,Nat.mod_lt _ (by decide)⟩⟩

@[simp] theorem Address.decode_index (fallback : Fin n) (a : Address n) : decode fallback a.index = a := by
  obtain ⟨v,r⟩ := a
  have quotient : (8 * v.val + r.slot.val) / 8 = v.val := by have bound := r.slot.isLt; omega
  have residue : (8 * v.val + r.slot.val) % 8 = r.slot.val := by have bound := r.slot.isLt; omega
  change (⟨if h : (8 * v.val + r.slot.val) / 8 < n then ⟨_,h⟩ else fallback,
    Role.ofSlot ⟨(8 * v.val + r.slot.val) % 8,_⟩⟩ : Address n) = ⟨v,r⟩
  rw [quotient,dite_eq_left v.isLt]
  have slotEq : (⟨(8 * v.val + r.slot.val) % 8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = r.slot := Fin.ext residue
  rw [slotEq,Role.ofSlot_slot]

private theorem cached_beta_nonnegative (g : HardeningPipeline.Geometry es p) (v : Fin n) :
    0 ≤ ((table g).get v).envelope.beta := by
  rw [table_read]
  change 0 ≤ ((BodyEnvelopes.fromGeometry g).values.get v).beta
  cases h : g.owner.get v with
  | none =>
    have zero := congrArg Prod.fst (BodyEnvelopes.fromGeometry_hard g v h)
    change ((BodyEnvelopes.fromGeometry g).values.get v).beta = 0 at zero
    rw [zero]
  | some b =>
    have decoded := congrArg Prod.fst (BodyEnvelopes.fromGeometry_soft g v b h)
    change ((BodyEnvelopes.fromGeometry g).values.get v).beta = ExecutableEnvelopes.prefixBudget _ _ at decoded
    rw [decoded]
    exact ExecutableEnvelopes.prefixBudget_nonneg _ _

private theorem reverse_walk {G : OriginalOutput.Graph (Fin n) ℝ≥0 (Fin m)} {x y : Fin n} {v : ℝ≥0}
    (route : OriginalWalk G x y v) : OriginalWalk G y x v := by
  induction route with
  | nil => exact .nil
  | @snoc a b length w id _ e _ ih =>
    have back : OriginalWalk G b a w := by
      simpa only [Hardening.Length.zero_add] using OriginalOutput.Walk.snoc .nil e.reverse trivial
    simpa only [add_comm w length] using back.append ih

/-- A proof model for the cached registration. Only this proof uses exact
source labels. Physical compilation uses the cached hard hosts and local
envelopes before those labels or the high/low cases are known. -/
def baselines (g : HardeningPipeline.Geometry es p) (distance : Fin n → ℝ≥0)
    (correct : ∀ v, OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s v (distance v)) :
    RoleBaselines.Model (Fin n) where
  vertex i := (Address.decode s i).site
  host i := ((table g).get (Address.decode s i).site).host
  kind i := (Address.decode s i).role.kind
  radius i := ((table g).get (Address.decode s i).site).radius
  beta i := ((table g).get (Address.decode s i).site).envelope.beta
  envelope i := ((table g).get (Address.decode s i).site).envelope.b.eval
  distance := distance
  betaNonnegative i := cached_beta_nonnegative g (Address.decode s i).site
  hostArm i := by
    let v := (Address.decode s i).site
    have arm := reverse_walk (host_sound g v).2
    have bound := (correct ((table g).get v).host).2 _ ((correct v).1.append arm)
    exact_mod_cast bound

private theorem phase_at (g : HardeningPipeline.Geometry es p) (distance : Fin n → ℝ≥0)
    (correct : ∀ v, OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s v (distance v))
    (a : Address n) : (baselines g distance correct).phase a.index = phase (table g) a := by
  unfold RoleBaselines.Model.phase baselines phase
  simp only [Address.decode_index]
  cases a with
  | mk v role => cases role <;> rfl

theorem Operation.typed (g : HardeningPipeline.Geometry es p) (placed : Placement n) (distance : Fin n → ℝ≥0)
    (correct : ∀ v, OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s v (distance v))
    (op : Operation (HardeningPipeline.edges es)) :
    (baselines g distance correct).Typed (op.row (table g) placed) := by
  unfold Operation.row
  split
  · trivial
  · change op.head.site = (baselines g distance correct).vertex op.head.index ∧
      op.head.role.kind = (baselines g distance correct).kind op.head.index ∧
      phase (table g) op.head = (baselines g distance correct).phase op.head.index
    exact ⟨by simp [baselines], by simp [baselines], (phase_at g distance correct _).symm⟩

private theorem wake_typed (g : HardeningPipeline.Geometry es p) (placed : Placement n) (distance : Fin n → ℝ≥0)
    (correct : ∀ v, OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s v (distance v))
    {wake : Wake n} (inside : wake ∈ wakes (table g))
    (row : PhysicalBusiness.Row (OriginalRows.graph (HardeningPipeline.edges es)) Address.site
      (wake.batch (table g) placed).ticket) (found : row ∈ (wake.batch (table g) placed).rows) :
    (baselines g distance correct).Typed row := by
  obtain ⟨v,_,fromVertex⟩ := List.mem_filterMap.mp inside
  dsimp only at fromVertex
  split at fromVertex
  · contradiction
  · have eq := Option.some.inj fromVertex
    subst wake
    have same := List.mem_singleton.mp found
    subst row
    simp [RoleBaselines.Model.Typed, Wake.batch, fire, baselines, Role.kind]

private theorem compile_forEach (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (ready : Operation (HardeningPipeline.edges es) → Option ReadyPlacement)
    (property : ∀ {ticket : Address n}, PhysicalBusiness.Row (OriginalRows.graph (HardeningPipeline.edges es))
      Address.site ticket → Prop)
    (literal : ∀ op ∈ operations (HardeningPipeline.edges es) (table g) factor,
      property (op.row (table g) placed))
    (awaken : ∀ wake ∈ wakes (table g), ∀ row ∈ (wake.batch (table g) placed
      (edges := HardeningPipeline.edges es)).rows, property row) :
    ∀ batch ∈ (compile g factor placed ready).batches, ∀ row ∈ batch.rows, property row := by
  intro batch found row belongs
  rcases List.mem_append.mp found with command | wake
  · obtain ⟨op,mem,written⟩ := List.mem_filterMap.mp command
    unfold Operation.batch at written
    split at written
    · contradiction
    · cases Option.some.inj written
      have one := List.mem_singleton.mp belongs
      subst row
      exact literal op mem
    · cases Option.some.inj written
      have one := List.mem_singleton.mp belongs
      subst row
      exact literal op mem
    · obtain ⟨place,ok,eq⟩ := Option.mem_map.mp written
      subst batch
      have one := List.mem_singleton.mp belongs
      subst row
      exact literal op mem
  · obtain ⟨w,inList,rfl⟩ := List.mem_map.mp wake
    exact awaken w inList row belongs


/-- Every materialized business row is typed against the same static phase
and host model. This supplies `NativePrices` its row premise directly. -/
theorem compile_typed (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (ready : Operation (HardeningPipeline.edges es) → Option ReadyPlacement) (distance : Fin n → ℝ≥0)
    (correct : ∀ v, OriginalOutput.IsDistance (OriginalRows.graph (HardeningPipeline.edges es)) s v (distance v)) :
    ∀ batch ∈ (compile g factor placed ready).batches, ∀ row ∈ batch.rows, (baselines g distance correct).Typed row :=
  compile_forEach g factor placed ready (fun row => (baselines g distance correct).Typed row)
    (fun op _ => Operation.typed g placed distance correct op)
    (fun _ mem row chosen => wake_typed g placed distance correct mem row chosen)

/-- The eventual root and body placement supplies an adjustment and real
callback container, while the dense role index supplies destination decoding. -/
def ports (g : HardeningPipeline.Geometry es p) (placed : Placement n) (root : Nat)
    (bottom : Address n → ℝ) : ClosedPhysicalRoot.Ports (Address n) (Address n) :=
  let cache := table g
  ⟨root,placed.root,id,(fun f => Address.decode s f.address),fire cache placed,adjusted cache bottom⟩

private theorem ports_lookup (g : HardeningPipeline.Geometry es p) (placed : Placement n) (root : Nat)
    (bottom : Address n → ℝ) (a : Address n) :
    let spec := ports g placed root bottom
    (spec.template (spec.destination (fire (table g) placed a))).address = (fire (table g) placed a).address := by
  change (fire (table g) placed (Address.decode s a.index)).address = _
  rw [Address.decode_index]

/-- Every scalar or host wake addresses its actual compiled clock role. This
property is independent of the window used to visit that role. -/
theorem compile_registered (g : HardeningPipeline.Geometry es p) (factor : ℝ≥0) (placed : Placement n)
    (ready : Operation (HardeningPipeline.edges es) → Option ReadyPlacement) (root : Nat) (bottom : Address n → ℝ) :
    NativePrices.Registered (ports g placed root bottom) (compile g factor placed ready) := by
  let spec := ports g placed root bottom
  have verified := compile_forEach g factor placed ready (fun row => ∀ y,
    NativePrices.destination row = some y → (spec.template (spec.destination y)).address = y.address) ?_ ?_
  · exact fun batch found row member y destin _ => verified batch found row member y destin
  · intro op _ y target
    unfold Operation.row at target
    split at target
    · contradiction
    · have equal := Option.some.inj target
      subst y
      exact ports_lookup g placed root bottom op.head
  · intro w _ row member y target
    have same := List.mem_singleton.mp member
    subst row
    have equal := Option.some.inj target
    subst y
    exact ports_lookup g placed root bottom ⟨w.guest,.late⟩

/-- One eligible exterior write registers separate input, retained exterior,
and three real direct slots at the same actual numbered incidence. -/
theorem exterior_soft_slots {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0) (i : Fin m) (x y : Fin n)
    (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    (outside : (!(cache.get x).hard && !(cache.get y).hard && bodyMatch cache x y) = false)
    (soft : (cache.get y).hard = false) {a : Source n} (eligible : a ∈ externalSources cache factor x y (edges.get i).weight) :
    let bundle := directed edges cache factor i x y inc
    attach edges i x y inc a ⟨.entry,.write .receipt⟩ ∈ bundle ∧
    attach edges i x y inc a ⟨.entry,.write .exterior⟩ ∈ bundle ∧
    attach edges i x y inc a ⟨.sentinel,.write .direct⟩ ∈ bundle ∧
    attach edges i x y inc a ⟨.early,.write .direct⟩ ∈ bundle ∧
    attach edges i x y inc a ⟨.late,.write .direct⟩ ∈ bundle := by
  have includes (z : Target) (present : z ∈ externalTargets (cache.get y).hard) :
      attach edges i x y inc a z ∈ directed edges cache factor i x y inc := by
    unfold directed
    simp only [outside,Bool.false_eq_true,ite_false,scatter]
    exact List.mem_flatMap.mpr ⟨a,eligible,List.mem_map.mpr ⟨z,present,rfl⟩⟩
  exact ⟨includes _ (by simp [soft,externalTargets]),includes _ (by simp [soft,externalTargets]),
    includes _ (by simp [soft,externalTargets]),includes _ (by simp [soft,externalTargets]),
    includes _ (by simp [soft,externalTargets])⟩

/-- A passive interior donor sends the same numbered edge to the next J
receipt and both distinct terminal clones. -/
theorem interior_receipts {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0) (i : Fin m) (x y : Fin n)
    (inc : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    (inside : (!(cache.get x).hard && !(cache.get y).hard && bodyMatch cache x y) = true)
    {role : Role} (donor : role = .entry ∨ role = .receipt) :
    let a : Source n := ⟨role,.passive⟩
    let bundle := directed edges cache factor i x y inc
    attach edges i x y inc a ⟨.receipt,.write .receipt⟩ ∈ bundle ∧
    attach edges i x y inc a ⟨.earlyClone,.write .receipt⟩ ∈ bundle ∧
    attach edges i x y inc a ⟨.lateClone,.write .receipt⟩ ∈ bundle := by
  have arrived : (⟨role,.passive⟩ : Source n) ∈ interiorSources x := by
    rcases donor with rfl | rfl <;> simp [interiorSources]
  have includes (z : Target) (present : z ∈ interiorTargets) :
      attach edges i x y inc ⟨role,.passive⟩ z ∈ directed edges cache factor i x y inc := by
    unfold directed
    simp only [inside,ite_true,scatter,List.mem_append]
    exact .inl (List.mem_flatMap.mpr ⟨⟨role,.passive⟩,arrived,List.mem_map.mpr ⟨z,present,rfl⟩⟩)
  exact ⟨includes _ (by simp [interiorTargets]),includes _ (by simp [interiorTargets]),
    includes _ (by simp [interiorTargets])⟩

/-- Each soft site contributes exactly the intended host-wake record for
its computed host and budget envelope. -/
theorem wake_registered (g : HardeningPipeline.Geometry es p) (v : Fin n) (soft : g.stage.hard.get v = false) :
    ⟨((table g).get v).host,v,((table g).get v).envelope.beta⟩ ∈ wakes (table g) := by
  apply List.mem_filterMap.mpr
  exact ⟨v,List.mem_finRange v,by simp [table_read,soft]⟩

/-- A physical crossing leaves the common passive interior. Every edge
incident to a hard station is exterior, as are edges between soft bodies
with distinct compiled owners. -/
def Boundary {b : Nat} (cache : Table n b) (x y : Fin n) : Prop :=
  (!(cache.get x).hard && !(cache.get y).hard && bodyMatch cache x y) = false

theorem boundary_of_hard_left {b : Nat} (cache : Table n b) {x y : Fin n}
    (hard : (cache.get x).hard = true) : Boundary cache x y := by
  simp [Boundary,hard]

theorem boundary_of_hard_right {b : Nat} (cache : Table n b) {x y : Fin n}
    (hard : (cache.get y).hard = true) : Boundary cache x y := by
  simp [Boundary,hard]

theorem boundary_of_apart {b : Nat} (cache : Table n b) {x y : Fin n}
    (apart : (cache.get x).body ≠ (cache.get y).body) : Boundary cache x y := by
  have different : bodyMatch cache x y = false := by
    unfold bodyMatch
    split
    next a b left right =>
      exact beq_eq_false_iff_ne.mpr (fun eq => apart (by rw [left,right,eq]))
    next => rfl
  simp [Boundary,different]

theorem interior_of_body {b : Nat} (cache : Table n b) {x y : Fin n} {j : Fin b}
    (softX : (cache.get x).hard = false) (softY : (cache.get y).hard = false)
    (bodyX : (cache.get x).body = some j) (bodyY : (cache.get y).body = some j) :
    (!(cache.get x).hard && !(cache.get y).hard && bodyMatch cache x y) = true := by
  simp [bodyMatch,softX,softY,bodyX,bodyY]

/-- Each direction of the numbered incidence occurs in the literal
array-row compiler, with the same original edge ID and physical weight. -/
theorem directed_mem_operations {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0) (i : Fin m)
    {x y : Fin n} (edge : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    {op : Operation edges} (row : op ∈ directed edges cache factor i x y edge) :
    op ∈ operations edges cache factor := by
  obtain ⟨e,stored,_,ends⟩ := edge
  have exactEdge : edges.get i = e := Option.some.inj stored
  subst e
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange _,?_⟩
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact List.mem_append_left _ row
  · exact List.mem_append_right _ row

private theorem exterior_target {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0)
    {x y : Fin n} (i : Fin m) (edge : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    (outside : Boundary cache x y) {a : Source n} (sender : a ∈ externalSources cache factor x y (edges.get i).weight)
    {target : Target} (receives : target ∈ externalTargets (cache.get y).hard) :
    attach edges i x y edge a target ∈ operations edges cache factor := by
  apply directed_mem_operations cache factor i edge
  unfold Boundary at outside
  simp only [directed,outside,Bool.false_eq_true,ite_false,scatter]
  exact List.mem_flatMap.mpr ⟨a,sender,List.mem_map.mpr ⟨target,receives,rfl⟩⟩

/-- A compiled exterior edge ending at a hard station has both its
literal direct physical row and its independent scalar receiver row. -/
theorem exterior_hard_target {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0)
    {x y : Fin n} (i : Fin m) (edge : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    (hard : (cache.get y).hard = true) {a : Source n} (sender : a ∈ externalSources cache factor x y (edges.get i).weight) :
    attach edges i x y edge a ⟨.hard,.write .direct⟩ ∈ operations edges cache factor ∧
    attach edges i x y edge a ⟨.hard,.scalar rfl⟩ ∈ operations edges cache factor := by
  have outside := boundary_of_hard_right cache (x := x) hard
  exact ⟨exterior_target cache factor i edge outside sender (by simp [externalTargets,hard]),
    exterior_target cache factor i edge outside sender (by simp [externalTargets,hard])⟩

/-- A compiled exterior edge into a soft body carries a direct price and
clock for H, as well as the exterior entry for final body recovery. -/
theorem exterior_late_target {edges : Edges n m} {b : Nat} (cache : Table n b) (factor : ℝ≥0)
    {x y : Fin n} (i : Fin m) (edge : Incident (OriginalRows.graph edges) i x (edges.get i).weight y)
    (outside : Boundary cache x y) (soft : (cache.get y).hard = false)
    {a : Source n} (sender : a ∈ externalSources cache factor x y (edges.get i).weight) :
    attach edges i x y edge a ⟨.late,.write .direct⟩ ∈ operations edges cache factor ∧
    attach edges i x y edge a ⟨.late,.scalar rfl⟩ ∈ operations edges cache factor ∧
    attach edges i x y edge a ⟨.entry,.write .exterior⟩ ∈ operations edges cache factor := by
  exact ⟨exterior_target cache factor i edge outside sender (by simp [externalTargets,wakeTargets,soft]),
    exterior_target cache factor i edge outside sender (by simp [externalTargets,wakeTargets,soft]),
    exterior_target cache factor i edge outside sender (by simp [externalTargets,wakeTargets,soft])⟩

theorem exterior_hard_source {b : Nat} (cache : Table n b) (factor : ℝ≥0) {x y : Fin n} {w : ℝ≥0}
    (hard : (cache.get x).hard = true) : (⟨.hard,.direct ⟨x,.hard⟩⟩ : Source n) ∈ externalSources cache factor x y w := by
  simp [externalSources,direct,hard]

theorem exterior_late_direct_source {b : Nat} (cache : Table n b) (factor : ℝ≥0) {x y : Fin n} {w : ℝ≥0}
    (soft : (cache.get x).hard = false) : (⟨.late,.direct ⟨x,.late⟩⟩ : Source n) ∈ externalSources cache factor x y w := by
  simp [externalSources,direct,soft]

theorem exterior_late_terminal_source {b : Nat} (cache : Table n b) (factor : ℝ≥0) {x y : Fin n} {w : ℝ≥0}
    (soft : (cache.get x).hard = false) :
    (⟨.lateClone,.terminal ⟨x,.late⟩⟩ : Source n) ∈ externalSources cache factor x y w := by
  simp [externalSources,direct,terminal,soft]

theorem exterior_early_terminal_source {b : Nat} (cache : Table n b) (factor : ℝ≥0) {x y : Fin n} {w : ℝ≥0}
    (soft : (cache.get x).hard = false) (eligible : earlyEligible cache factor x y w = true) :
    (⟨.earlyClone,.terminal ⟨x,.early⟩⟩ : Source n) ∈ externalSources cache factor x y w := by
  simp [externalSources,direct,terminal,soft,eligible]

end UndirectedSSSP.NativeRoles
