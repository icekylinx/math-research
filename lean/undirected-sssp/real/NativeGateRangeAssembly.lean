import NativeGateFloor
import NativeBucketHierarchy

/-! The native outer gate sweeps supply both the attained gate stamp and the
attained directional seed naming that gate's finite window. All gates that
use the same name contribute to one directly indexed numerical interval. -/
namespace UndirectedSSSP.NativeGateRangeAssembly

open scoped NNReal BigOperators
open ShadowCompiler (Input)
open ReferenceShadows (Stamp finiteStamp CorridorLink GateLink)
open ReferenceGateWindows (Code Windows Location)
open NativeGatePriceIndex (Family)

noncomputable section

variable {q b n e names : Nat} {C : Type*}

structure Packet where
  directional : Stamp
  gate : Stamp

def Packets (P : Input q b C Code) : Vector (Option Packet) q :=
  let incoming := ShadowCompiler.values P false
  let outgoing := ShadowCompiler.values P true
  Vector.ofFn fun x =>
    let both := max (incoming.get (P.position x)) (outgoing.get (P.position x).rev)
    (finiteStamp both).bind fun direction =>
      (finiteStamp (max both (P.radius x))).map fun gate => ⟨direction,gate⟩

private theorem finite_iff {d : Code} {a : Stamp} : finiteStamp d=some a ↔ d=(a:Code) := by
  induction d using WithTop.recTopCoe <;> simp [finiteStamp]

private theorem infinite_iff {d : Code} : finiteStamp d=none ↔ d=⊤ := by
  induction d using WithTop.recTopCoe <;> simp [finiteStamp]

def directional (P : Input q b C Code) (x : Fin q) : Code :=
  max (ShadowCompiler.income P x) (ShadowCompiler.outgo P x)

theorem packets_read (P : Input q b C Code) (x : Fin q) :
    (Packets P).get x=(finiteStamp (directional P x)).bind fun dir =>
      (finiteStamp (ShadowCompiler.price P x)).map fun gate => ⟨dir,gate⟩ :=
  Vector.getElem_ofFn _

theorem packet_exact (P : Input q b C Code) (x : Fin q) {read : Packet} :
    (Packets P).get x=some read ↔
      directional P x=(read.directional:Code) ∧ ShadowCompiler.price P x=(read.gate:Code) := by
  rw [packets_read]
  constructor
  · intro found
    obtain ⟨dir,directionalAt,gateAt⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨gate,finiteGate,rfl⟩ := Option.map_eq_some_iff.mp gateAt
    exact ⟨finite_iff.mp directionalAt,finite_iff.mp finiteGate⟩
  · rintro ⟨dir,gate⟩
    rw [finite_iff.mpr dir,finite_iff.mpr gate]
    rfl

theorem packet_gate_complete (P : Input q b C Code) (x : Fin q) (tag : Stamp)
    (finite : (ReferenceGateWindows.names P).get x=some tag) :
    ∃ p,(Packets P).get x=some p ∧ p.gate=tag := by
  rw [ReferenceGateWindows.names_read] at finite
  rw [packets_read,finite]
  cases hit : finiteStamp (directional P x) with
  | none =>
    have impossible := (le_max_left (directional P x) (P.radius x))
    change directional P x≤ShadowCompiler.price P x at impossible
    rw [infinite_iff.mp hit,finite_iff.mp finite] at impossible
    simp at impossible
  | some dir => exact ⟨⟨dir,tag⟩,rfl,rfl⟩

theorem packet_spacing (P : Input q b C Code) (x : Fin q) {read : Packet}
    (present : (Packets P).get x=some read) : (ofLex read.directional).1≤(ofLex read.gate).1 := by
  obtain ⟨atDir,atGate⟩ := (packet_exact P x).mp present
  have below : directional P x≤ShadowCompiler.price P x := le_max_left _ _
  rw [atDir,atGate] at below
  exact Prod.Lex.monotone_fst _ _ (WithTop.coe_le_coe.mp below)

theorem packet_seed (P : Input q b C Code) (x : Fin q) {read : Packet}
    (present : (Packets P).get x=some read) :
    ReferenceGateWindows.Reached P false (P.position x) read.directional ∨
      ReferenceGateWindows.Reached P true (P.position x).rev read.directional := by
  obtain ⟨exact,_⟩ := (packet_exact P x).mp present
  unfold directional at exact
  rcases le_total (ShadowCompiler.income P x) (ShadowCompiler.outgo P x) with h | h
  · rw [max_eq_right h] at exact
    exact .inr (ReferenceGateWindows.values_origin P true exact)
  · rw [max_eq_left h] at exact
    exact .inl (ReferenceGateWindows.values_origin P false exact)

/-- Every positive packet inserts the directional attaining price and the
literal gate price at the one family address. -/
structure Query (n : Nat) where
  name : Fin n
  lower : ℝ≥0
  price : ℝ≥0

private def addQuery (table : Vector (Option (Family ℝ≥0)) n) (w : Query n) :
    Vector (Option (Family ℝ≥0)) n :=
  let range := match table.get w.name with
    | none => ⟨w.lower,w.price⟩
    | some old => ⟨min w.lower old.low,max w.price old.high⟩
  table.set w.name.val (some range) w.name.isLt

private theorem read_add (table : Vector (Option (Family ℝ≥0)) n) (w : Query n) :
    (addQuery table w).get w.name=
      some (match table.get w.name with
        | none => (⟨w.lower,w.price⟩ : Family ℝ≥0)
        | some old => ⟨min w.lower old.low,max w.price old.high⟩) :=
  Vector.getElem_set_self _

private theorem read_other (table : Vector (Option (Family ℝ≥0)) n) (w : Query n)
    (i : Fin n) (different : w.name≠i) : (addQuery table w).get i=table.get i :=
  Vector.getElem_set_ne w.name.isLt i.isLt (fun h => different (Fin.ext h))

def catalog (rows : List (Query n)) : Vector (Option (Family ℝ≥0)) n :=
  rows.foldr (fun w table => addQuery table w) (Vector.replicate n none)

theorem catalog_covers (rows : List (Query n)) (w : Query n) (present : w∈rows) :
    ∃ range,(catalog rows).get w.name=some range ∧ range.low≤w.lower ∧ w.price≤range.high := by
  induction rows with
  | nil => simp at present
  | cons head tail ih =>
    change ∃ range,(addQuery (catalog tail) head).get w.name=some range ∧ range.low≤w.lower ∧ w.price≤range.high
    rcases List.mem_cons.mp present with rfl | later
    · rw [read_add]
      cases (catalog tail).get w.name with
      | none => exact ⟨_,rfl,le_rfl,le_rfl⟩
      | some old => exact ⟨_,rfl,min_le_left _ _,le_max_left _ _⟩
    · obtain ⟨old,read,lo,hi⟩ := ih later
      by_cases same : head.name=w.name
      · rw [←same,read_add,same,read]
        exact ⟨_,rfl,(min_le_right _ _).trans lo,hi.trans (le_max_right _ _)⟩
      · rw [read_other _ _ _ same]
        exact ⟨old,read,lo,hi⟩

theorem catalog_attained (rows : List (Query n)) (i : Fin n) (f : Family ℝ≥0)
    (found : (catalog rows).get i=some f) :
    (∃ row∈rows,row.name=i ∧ row.lower=f.low) ∧ ∃ row∈rows,row.name=i ∧ row.price=f.high := by
  induction rows generalizing f with
  | nil =>
    have empty : (catalog ([] : List (Query n))).get i=none := Vector.getElem_replicate _
    rw [empty] at found
    contradiction
  | cons head tail ih =>
    change (addQuery (catalog tail) head).get i=some f at found
    by_cases same : head.name=i
    · rw [←same,read_add,same] at found
      cases h : (catalog tail).get i with
      | none =>
        rw [h] at found
        cases Option.some.inj found
        exact ⟨⟨head,List.mem_cons_self,same,rfl⟩,head,List.mem_cons_self,same,rfl⟩
      | some old =>
        rw [h] at found
        cases Option.some.inj found
        obtain ⟨⟨l,hl,eqL,valL⟩,u,hu,eqU,valU⟩ := ih _ h
        constructor
        · rcases le_total head.lower old.low with lo | lo
          · exact ⟨head,List.mem_cons_self,same,(min_eq_left lo).symm⟩
          · exact ⟨l,List.mem_cons_of_mem _ hl,eqL,valL.trans (min_eq_right lo).symm⟩
        · rcases le_total head.price old.high with hi | hi
          · exact ⟨u,List.mem_cons_of_mem _ hu,eqU,valU.trans (max_eq_right hi).symm⟩
          · exact ⟨head,List.mem_cons_self,same,(max_eq_left hi).symm⟩
    · rw [read_other _ _ _ same] at found
      obtain ⟨⟨l,hl,eqL,valL⟩,u,hu,eqU,valU⟩ := ih _ found
      exact ⟨⟨l,List.mem_cons_of_mem _ hl,eqL,valL⟩,u,List.mem_cons_of_mem _ hu,eqU,valU⟩

/-- Positive finite family envelopes are tested exactly before allocation of
regions. This check inspects the attained numerical endpoints. -/
def validate (height : Nat) (rows : Vector (Option (Family ℝ≥0)) n) : Bool :=
  let limit : ℝ≥0 := 2^height
  (List.finRange n).all fun i => match rows.get i with
    | none => true
    | some w => decide (0<w.low ∧ w.low≤w.high ∧ w.high≤w.low*limit)

theorem validate_iff (height : Nat) (rows : Vector (Option (Family ℝ≥0)) n) :
    validate height rows=true ↔ NativeGatePriceIndex.ValidInput height rows := by
  unfold validate
  rw [List.all_eq_true]
  constructor
  · intro ok i f found
    have valid := ok i (List.mem_finRange _)
    rw [found] at valid
    exact ⟨(of_decide_eq_true valid).1,(of_decide_eq_true valid).2.1,(of_decide_eq_true valid).2.2⟩
  · intro valid i _
    cases found : rows.get i with
    | none => rfl
    | some f =>
      have proof := valid i f found
      exact decide_eq_true ⟨proof.positive,proof.increasing,proof.cap⟩

def checked (height : Nat) (rows : Vector (Option (Family ℝ≥0)) n) : Option (Windows n) :=
  if ok : validate height rows=true then
    some (NativeGatePriceIndex.materialize height rows ((validate_iff height rows).mp ok))
  else none

def gateQuery (names e : Nat) (p : Packet) : Option (Query (names+e)) :=
  if named : (ofLex p.directional).2<names then
    some ⟨(⟨(ofLex p.directional).2,named⟩ : Fin names).castAdd e,(ofLex p.directional).1,(ofLex p.gate).1⟩
  else none

def gateQueries (names e : Nat) (saved : Vector (Option Packet) q) : List (Query (names+e)) :=
  (List.finRange q).filterMap fun x => (saved.get x).bind (gateQuery names e)

def corridorQuery (names : Nat) (row : CorridorLink n e) : Query (names+e) :=
  ⟨row.dart.1.natAdd names,row.price,row.price⟩

def queries (names : Nat) (saved : Vector (Option Packet) q) (corridors : List (CorridorLink n e)) :
    List (Query (names+e)) :=
  gateQueries names e saved ++ corridors.map (corridorQuery names)

theorem query_count (names : Nat) (saved : Vector (Option Packet) q) (corridors : List (CorridorLink n e)) :
    (queries names saved corridors).length≤q+corridors.length := by
  rw [queries,List.length_append,List.length_map]
  apply Nat.add_le_add_right
  exact (List.length_filterMap_le _ _).trans_eq List.length_finRange

theorem gate_query_mem (names : Nat) (saved : Vector (Option Packet) q) (corridors : List (CorridorLink n e))
    (x : Fin q) (p : Packet) (stored : saved.get x=some p) {w : Query (names+e)} (got : gateQuery names e p=some w) :
    w∈queries names saved corridors := by
  apply List.mem_append_left
  exact List.mem_filterMap.mpr ⟨x,List.mem_finRange _,by rw [stored]; exact got⟩

theorem corridor_query_mem (names : Nat) (saved : Vector (Option Packet) q) (corridors : List (CorridorLink n e))
    (r : CorridorLink n e) (present : r∈corridors) : corridorQuery names r∈queries names saved corridors :=
  List.mem_append_right _ (List.mem_map.mpr ⟨r,present,rfl⟩)

def queryStamp (w : Query n) : Stamp := toLex (w.price,w.name.val)

theorem checked_query (height : Nat) (rows : List (Query n)) (table : Windows n)
    (built : checked height (catalog rows)=some table) (w : Query n) (present : w∈rows) (ordered : w.lower≤w.price) :
    ∃ band loc,table.windows.get w.name=some band ∧
      ReferenceGateWindows.registered table (queryStamp w)=some loc ∧
      ReferenceGateWindows.GlobalPred table loc.index w.price ∧
      band.high.val-band.low.val≤2*height+1 ∧ w.price<2*table.value loc.index := by
  unfold checked at built
  split at built
  · rename_i ok
    cases Option.some.inj built
    obtain ⟨family,atFamily,lower,upper⟩ := catalog_covers rows w present
    obtain ⟨band,loc,hband,registered,previous,width,_⟩ := NativeGatePriceIndex.named_predecessor
      height (catalog rows) ((validate_iff _ _).mp ok) atFamily (queryStamp w) rfl (lower.trans ordered) upper
    have floor := NativeGateFloor.predecessor_floor height (catalog rows) ((validate_iff _ _).mp ok)
      atFamily (lower.trans ordered) upper previous
    exact ⟨band,loc,hband,registered,previous,width,floor.2⟩
  · contradiction

section Shared

variable {r : Nat}

/-- Use one hull table for all supplied branches. Corridor cut names enter
once, independently of how many branch-local sweeps reuse those cuts. -/
def sharedQueries (names : Nat) (saved : Vector (Vector (Option Packet) q) r)
    (corridors : List (CorridorLink n e)) : List (Query (names+e)) :=
  (List.finRange r).flatMap (fun k => gateQueries names e (saved.get k)) ++ corridors.map (corridorQuery names)

theorem sharedQuery_count (names : Nat) (saved : Vector (Vector (Option Packet) q) r)
    (corridors : List (CorridorLink n e)) :
    (sharedQueries names saved corridors).length≤r*q+corridors.length := by
  have size (ks : List (Fin r)) : (ks.flatMap (fun k => gateQueries names e (saved.get k))).length≤ks.length*q := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have head : (gateQueries names e (saved.get k)).length≤q :=
        (List.length_filterMap_le _ _).trans_eq List.length_finRange
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact (Nat.add_le_add head ih).trans_eq (Nat.add_comm _ _)
  simp only [sharedQueries,List.length_append,List.length_map]
  exact Nat.add_le_add_right (by simpa only [List.length_finRange] using size (List.finRange r)) _

private theorem live_names (input : Vector (Option (Family ℝ≥0)) n) :
    ((NativeGatePriceIndex.finiteRows input).map NativeGatePriceIndex.Named.id).Nodup := by
  have same (xs : List (Fin n)) :
      ((xs.filterMap (fun i => (input.get i).map (fun f => (⟨i,f⟩ : NativeGatePriceIndex.Named ℝ≥0 n)))).map
        NativeGatePriceIndex.Named.id) = xs.filter (fun i => (input.get i).isSome) := by
    induction xs with
    | nil => rfl
    | cons i tail ih =>
      cases status : input.get i with
      | none => simp [status,ih]
      | some _ => simp [status,ih]
  unfold NativeGatePriceIndex.finiteRows
  rw [same]
  exact (List.nodup_finRange n).filter _

private theorem gate_name (names e : Nat) (p : Packet) {w : Query (names+e)}
    (got : gateQuery names e p=some w) : ∃ i : Fin names,w.name=i.castAdd e := by
  unfold gateQuery at got
  split at got
  · cases Option.some.inj got
    exact ⟨_,rfl⟩
  · contradiction

/-- Only used directional families and actual cuts are sorted, independently
of how many gates and branch-local copies selected those names. -/
theorem shared_family_count (names : Nat) (saved : Vector (Vector (Option Packet) q) r)
    (corridors : List (CorridorLink n e)) :
    (NativeGatePriceIndex.finiteRows (catalog (sharedQueries names saved corridors))).length≤names+corridors.length := by
  let input := catalog (sharedQueries names saved corridors)
  let used := (NativeGatePriceIndex.finiteRows input).map NativeGatePriceIndex.Named.id
  let main := (Finset.univ : Finset (Fin names)).image (fun i => i.castAdd e)
  let cut := (corridors.map (fun row => row.dart.1.natAdd names)).toFinset
  have contained : used.toFinset⊆main∪cut := by
    intro i hi
    obtain ⟨entry,usedEntry,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    have read := (NativeGatePriceIndex.finiteRows_mem input entry).mp usedEntry
    obtain ⟨⟨w,registered,address,_⟩,_⟩ := catalog_attained _ entry.id entry.family read
    apply Finset.mem_union.mpr
    rcases List.mem_append.mp registered with good | corridor
    · left
      obtain ⟨branch,_,mem⟩ := List.mem_flatMap.mp good
      obtain ⟨x,_,hit⟩ := List.mem_filterMap.mp mem
      obtain ⟨packet,_,got⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨family,id⟩ := gate_name names e packet got
      exact Finset.mem_image.mpr ⟨family,Finset.mem_univ _,id.symm.trans address⟩
    · right
      obtain ⟨c,present,rfl⟩ := List.mem_map.mp corridor
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c,present,address⟩)
  have left : main.card≤names := (Finset.card_image_le).trans_eq (by simp)
  have right : cut.card≤corridors.length := by
    exact (List.toFinset_card_le _).trans_eq (by simp)
  have cover := Finset.card_le_card contained
  have both := Finset.card_union_le main cut
  have length : used.toFinset.card=(NativeGatePriceIndex.finiteRows input).length := by
    rw [List.toFinset_card_of_nodup (live_names input)]
    simp
  rw [length] at cover
  exact cover.trans (both.trans (Nat.add_le_add left right))

def names_fit (names : Nat) (saved : Vector (Vector (Option Packet) q) r) : Bool :=
  (List.finRange r).all fun branch =>
    (List.finRange q).all fun x => match (saved.get branch).get x with
      | none => true
      | some a => decide ((ofLex a.directional).2<names)

theorem name_fits (names : Nat) (saved : Vector (Vector (Option Packet) q) r)
    (fit : names_fit names saved=true) (branch : Fin r) (x : Fin q) {p : Packet}
    (present : (saved.get branch).get x=some p) : (ofLex p.directional).2<names := by
  have branchFit := List.all_eq_true.mp fit branch (List.mem_finRange _)
  have key := List.all_eq_true.mp branchFit x (List.mem_finRange _)
  rw [present] at key
  exact of_decide_eq_true key

def locateGate (table : Windows (names+e)) (p : Packet) : Option Location :=
  (gateQuery names e p).bind fun w => ReferenceGateWindows.registered table (queryStamp w)

def gateLocations (table : Windows (names+e)) (saved : Vector (Option Packet) q) : Vector (Option Location) q :=
  Vector.ofFn fun x => (saved.get x).bind (locateGate table)

def cutLocation (table : Windows (names+e)) (w : CorridorLink n e) : Option Location :=
  ReferenceGateWindows.registered table (queryStamp (corridorQuery names w))

def cutLocations (table : Windows (names+e)) (corridors : List (CorridorLink n e)) :
    Vector (Option Location) e :=
  corridors.foldr (fun row a => a.set row.dart.1.val (cutLocation table row) row.dart.1.isLt)
    (Vector.replicate e none)

theorem cuts_read (table : Windows (names+e)) (corridors : List (CorridorLink n e))
    (coherent : ∀ a∈corridors,∀ b∈corridors,a.dart.1=b.dart.1 → a.price=b.price)
    (row : CorridorLink n e) (mem : row∈corridors) :
    (cutLocations table corridors).get row.dart.1=cutLocation table row := by
  induction corridors with
  | nil => simp at mem
  | cons a tail ih =>
    change ((cutLocations table tail).set a.dart.1.val _ a.dart.1.isLt).get row.dart.1=_
    by_cases same : a.dart.1=row.dart.1
    · have read : ((cutLocations table tail).set a.dart.1.val (cutLocation table a) a.dart.1.isLt).get row.dart.1 =
          cutLocation table a := same ▸ Vector.getElem_set_self a.dart.1.isLt
      rw [read]
      unfold cutLocation queryStamp corridorQuery
      dsimp only
      rw [same,coherent _ List.mem_cons_self _ mem same]
    · have read : ((cutLocations table tail).set a.dart.1.val (cutLocation table a) a.dart.1.isLt).get row.dart.1 =
          (cutLocations table tail).get row.dart.1 :=
        Vector.getElem_set_ne a.dart.1.isLt row.dart.1.isLt (fun h => same (Fin.ext h))
      rw [read]
      exact ih (fun x hx y hy => coherent x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        ((List.mem_cons.mp mem).resolve_left (fun h => same (congrArg (fun w => w.dart.1) h.symm)))

structure Shared (names e r q : Nat) where
  windows : Windows (names+e)
  gates : Vector (Vector (Option Location) q) r
  cuts : Vector (Option Location) e

def prepare (names height : Nat) (saved : Vector (Vector (Option Packet) q) r)
    (corridors : List (CorridorLink n e)) : Option (Shared names e r q) :=
  if names_fit names saved then
    (checked height (catalog (sharedQueries names saved corridors))).map fun table =>
      ⟨table,saved.map (gateLocations table),cutLocations table corridors⟩
  else none

private theorem prepare_eq (names height : Nat) (saved : Vector (Vector (Option Packet) q) r)
    (corridors : List (CorridorLink n e)) {out : Shared names e r q}
    (built : prepare names height saved corridors=some out) :
    names_fit names saved=true ∧ checked height (catalog (sharedQueries names saved corridors))=some out.windows ∧
      out.gates=saved.map (gateLocations out.windows) ∧ out.cuts=cutLocations out.windows corridors := by
  unfold prepare at built
  split at built
  · obtain ⟨table,eq,rfl⟩ := Option.map_eq_some_iff.mp built
    exact ⟨by assumption,eq,rfl,rfl⟩
  · contradiction

theorem prepare_gate (names height : Nat) (Ps : Vector (Input q b C Code) r)
    (corridors : List (CorridorLink n e)) {out : Shared names e r q}
    (built : prepare names height (Ps.map Packets) corridors=some out)
    (branch : Fin r) (x : Fin q) {p : Packet} (present : (Packets (Ps.get branch)).get x=some p) :
    ∃ loc,(out.gates.get branch).get x=some loc ∧
      directional (Ps.get branch) x=(p.directional:Code) ∧
      ShadowCompiler.price (Ps.get branch) x=(p.gate:Code) ∧
      ReferenceGateWindows.GlobalPred out.windows loc.index (ofLex p.gate).1 ∧
      (ofLex p.gate).1<2*out.windows.value loc.index := by
  let saved := Ps.map Packets
  obtain ⟨fit,table,gateEq,_⟩ := prepare_eq names height saved corridors built
  have branchRead : saved.get branch=Packets (Ps.get branch) := Vector.getElem_map _ _
  have stored : (saved.get branch).get x=some p := branchRead ▸ present
  have bounded := name_fits names saved fit branch x stored
  let w : Query (names+e) :=
    ⟨(⟨(ofLex p.directional).2,bounded⟩ : Fin names).castAdd e,(ofLex p.directional).1,(ofLex p.gate).1⟩
  have got : gateQuery names e p=some w := dite_eq_left bounded
  have used : w∈sharedQueries names saved corridors := by
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨branch,List.mem_finRange _,List.mem_filterMap.mpr
      ⟨x,List.mem_finRange _,by rw [stored]; exact got⟩⟩
  obtain ⟨_,loc,_,hit,exact,_,rounded⟩ := checked_query height _ out.windows table w used (packet_spacing (Ps.get branch) x present)
  refine ⟨loc,?_,(packet_exact _ _).mp present |>.1,(packet_exact _ _).mp present |>.2,exact,rounded⟩
  rw [gateEq,show (saved.map (gateLocations out.windows)).get branch=
    gateLocations out.windows (saved.get branch) from Vector.getElem_map _ _]
  have read : (gateLocations out.windows (saved.get branch)).get x =
      ((saved.get branch).get x).bind (locateGate out.windows) := Vector.getElem_ofFn _
  rw [read,stored]
  change (gateQuery names e p).bind _ = _
  rw [got]
  exact hit

theorem prepare_cut (names height : Nat) (saved : Vector (Vector (Option Packet) q) r)
    (corridors : List (CorridorLink n e)) {out : Shared names e r q}
    (built : prepare names height saved corridors=some out)
    (coherent : ∀ a∈corridors,∀ b∈corridors,a.dart.1=b.dart.1 → a.price=b.price)
    (row : CorridorLink n e) (present : row∈corridors) :
    ∃ loc,out.cuts.get row.dart.1=some loc ∧ ReferenceGateWindows.GlobalPred out.windows loc.index row.price ∧
      row.price<2*out.windows.value loc.index := by
  obtain ⟨_,table,_,cutEq⟩ := prepare_eq names height saved corridors built
  have used : corridorQuery names row∈sharedQueries names saved corridors :=
    List.mem_append_right _ (List.mem_map.mpr ⟨row,present,rfl⟩)
  obtain ⟨_,loc,_,hit,exact,_,rounded⟩ := checked_query height _ out.windows table _ used le_rfl
  exact ⟨loc,cutEq.symm ▸ (cuts_read out.windows corridors coherent row present).trans hit,exact,rounded⟩

/-- The shadow sweep already names the demanded state or corridor cut.
Read the previously located index from that demand's original slot. -/
def copyLocation (out : Shared names e r q) (branch : Fin r) (tag : Stamp) : Option Location :=
  let key := (ofLex tag).2
  if gate : key<q then (out.gates.get branch).get ⟨key,gate⟩
  else if corridor : key-q<e then out.cuts.get ⟨key-q,corridor⟩ else none

theorem copy_gate (out : Shared names e r q) (branch : Fin r) (x : Fin q) (price : ℝ≥0) :
    copyLocation out branch (toLex (price,x.val))=(out.gates.get branch).get x := by
  unfold copyLocation
  rw [ofLex_toLex]
  change (if gate : x.val<q then (out.gates.get branch).get ⟨x.val,gate⟩
    else if corridor : x.val-q<e then out.cuts.get ⟨x.val-q,corridor⟩ else none) = _
  rw [dite_eq_left x.isLt]

theorem copy_corridor (out : Shared names e r q) (branch : Fin r) (x : Fin e) (price : ℝ≥0) :
    copyLocation out branch (toLex (price,q+x.val))=out.cuts.get x := by
  have outside : ¬q+x.val<q := by omega
  simp only [copyLocation,ofLex_toLex,dite_eq_right outside,Nat.add_sub_cancel_left,dite_eq_left x.isLt]

theorem copy_source (out : Shared names e r q) (branch : Fin r)
    (source : NativeBucketHierarchy.Source n q e) :
    copyLocation out branch (match source with
      | .gate link => link.demand.stamp
      | .corridor link => toLex (link.price,q+link.dart.1.val)
      | .inherited link => link.stamp) =
    (match source with
      | .gate link => (out.gates.get branch).get link.state
      | .corridor link => out.cuts.get link.dart.1
      | .inherited link => copyLocation out branch link.stamp) := by
  cases source with
  | gate link => exact copy_gate out branch link.state link.price
  | corridor link => exact copy_corridor out branch link.dart.1 link.price
  | inherited link => rfl

end Shared

section Native

variable {num m k r : Nat} {s : Fin num} {es : OriginalMarks.Original num m}
variable {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
variable {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}

local notation "Pivots" => ReferencePivots.Result g included
private abbrev Edges (out : Pivots) := (HostReferencePairs.representatives out.reference.edges).length
private abbrev Host (out : Pivots) := ReferenceCorridors.Slot out

structure Branch (out : Pivots) (q b : Nat) (C : Type*) where
  anchor : Fin q → Host out
  radiusName : Fin q → Nat
  input : Input q b C Code

def branchInputs (out : Pivots) (cases : Vector (Branch out q b C) r) : Vector (Input q b C Code) r :=
  let radii := ReferenceGateWindows.ownerRadius out
  cases.map (fun x => ReferenceGateWindows.withRadii radii x.anchor x.radiusName x.input)

theorem branchInput_read (out : Pivots) (cases : Vector (Branch out q b C) r) (c : Fin r) :
    (branchInputs out cases).get c=ReferenceGateWindows.actualInput out (cases.get c).anchor
      (cases.get c).radiusName (cases.get c).input := Vector.getElem_map _ _

def gateValue (packets : Vector (Option Packet) q) (i : Fin q) : Option ℝ≥0 :=
  (packets.get i).map fun p => (ofLex p.gate).1

private def branchShadows (out : Pivots) (owner : ReferenceShadows.ParentIndex out.reference.index.size (Edges out))
    (corridors : List (CorridorLink out.reference.index.size (Edges out)))
    (anchor : Fin q → Host out) (saved : Vector (Option Packet) q) : ReferenceShadows.Batch out q :=
  let gates := ReferenceShadows.gateLinks anchor (gateValue saved)
  let demand := gates.map GateLink.demand ++ corridors.flatMap (CorridorLink.demands q)
  ⟨gates,corridors,ReferenceShadows.treeLinks owner demand⟩

structure Result (out : Pivots) (names r q : Nat) where
  shared : Shared names (Edges out) r q
  saved : Vector (Vector (Option Packet) q) r
  shadows : Vector (ReferenceShadows.Batch out q) r

def compile (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r) :
    Option (Result out names r q) :=
  let owner := ReferenceShadows.ownerIndex out
  let radii := ReferenceShadows.ownerRadii owner (fun id => ReferenceCorridors.price out (id,false))
  let planned := cases.map (fun x => ReferenceGateWindows.withRadii radii x.anchor x.radiusName x.input)
  let saved := planned.map Packets
  let corridors := ReferenceShadows.corridorLinks out
  (prepare names height saved corridors).map fun shared =>
    ⟨shared,saved,Vector.ofFn fun branch =>
      branchShadows out owner corridors (cases.get branch).anchor (saved.get branch)⟩

private theorem compile_data (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result) :
    result.saved=(branchInputs out cases).map Packets ∧
      prepare names height result.saved (ReferenceShadows.corridorLinks out)=some result.shared ∧
      ∀ k,(result.shadows.get k)=ReferenceShadows.compile out (cases.get k).anchor (gateValue (result.saved.get k)) := by
  obtain ⟨shared,eq,rfl⟩ := Option.map_eq_some_iff.mp built
  exact ⟨rfl,eq,fun _ => Vector.getElem_ofFn _⟩

theorem corridor_coherent (out : Pivots) :
    ∀ a∈ReferenceShadows.corridorLinks out,∀ b∈ReferenceShadows.corridorLinks out,
      a.dart.1=b.dart.1 → a.price=b.price := by
  intro a ha b hb same
  obtain ⟨left,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨right,_,rfl⟩ := List.mem_map.mp hb
  change left.edge.1=right.edge.1 at same
  change ReferenceCorridors.price out left.edge=ReferenceCorridors.price out right.edge
  unfold ReferenceCorridors.price
  rw [same]

theorem actual_gate (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result)
    (branch : Fin r) (row : GateLink out.reference.index.size q) (present : row∈(result.shadows.get branch).gates) :
    ∃ packet loc,(result.saved.get branch).get row.state=some packet ∧
      (result.shared.gates.get branch).get row.state=some loc ∧
      ShadowCompiler.price (ReferenceGateWindows.actualInput out (cases.get branch).anchor
        (cases.get branch).radiusName (cases.get branch).input) row.state=(packet.gate:Code) ∧
      (ofLex packet.gate).1=row.price ∧ ReferenceGateWindows.GlobalPred result.shared.windows loc.index row.price ∧
      row.price<2*result.shared.windows.value loc.index := by
  obtain ⟨saved,prepared,ran⟩ := compile_data out names height cases built
  rw [ran branch] at present
  have admitted := (ReferenceShadows.gate_link_iff (cases.get branch).anchor (gateValue (result.saved.get branch)) row).mp present
  obtain ⟨packet,found,price⟩ := Option.map_eq_some_iff.mp admitted.2
  have lookup : (Packets ((branchInputs out cases).get branch)).get row.state=some packet := by
    simpa only [saved,show ((branchInputs out cases).map Packets).get branch =
      Packets ((branchInputs out cases).get branch) from Vector.getElem_map _ _] using found
  rw [saved] at prepared
  obtain ⟨loc,placed,_,exactGate,previous,rounded⟩ :=
    prepare_gate names height (branchInputs out cases) (ReferenceShadows.corridorLinks out) prepared branch row.state lookup
  rw [branchInput_read] at exactGate
  exact ⟨packet,loc,found,placed,exactGate,price,price ▸ previous,price ▸ rounded⟩

theorem all_finite_gates (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result)
    (branch : Fin r) (x : Fin q) (tag : Stamp)
    (finite : ShadowCompiler.price (ReferenceGateWindows.actualInput out (cases.get branch).anchor
        (cases.get branch).radiusName (cases.get branch).input) x=(tag:Code)) :
    ∃ loc, ⟨x,(cases.get branch).anchor x,(ofLex tag).1⟩∈(result.shadows.get branch).gates ∧
      (result.shared.gates.get branch).get x=some loc ∧
      ReferenceGateWindows.GlobalPred result.shared.windows loc.index (ofLex tag).1 := by
  obtain ⟨saved,_,ran⟩ := compile_data out names height cases built
  let P := ReferenceGateWindows.actualInput out (cases.get branch).anchor
    (cases.get branch).radiusName (cases.get branch).input
  have read : result.saved.get branch=Packets P := by
    rw [saved]
    have mapRead : ((branchInputs out cases).map Packets).get branch =
        Packets ((branchInputs out cases).get branch) := Vector.getElem_map _ _
    rw [mapRead,branchInput_read]
  obtain ⟨packet,stored,attained⟩ := packet_gate_complete P x tag
    ((ReferenceGateWindows.names_read P x).trans (finite_iff.mpr finite))
  let row : GateLink out.reference.index.size q := ⟨x,(cases.get branch).anchor x,(ofLex tag).1⟩
  have emitted : row∈(result.shadows.get branch).gates := by
    rw [ran branch]
    apply (ReferenceShadows.gate_link_iff (cases.get branch).anchor (gateValue (result.saved.get branch)) row).mpr
    refine ⟨rfl,?_⟩
    change ((result.saved.get branch).get x).map _=_
    rw [read,stored]
    simp [attained,row]
  obtain ⟨_,loc,_,indexed,_,_,prices,_⟩ := actual_gate out names height cases built branch row emitted
  exact ⟨loc,emitted,indexed,prices⟩

theorem actual_cut (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result)
    (branch : Fin r) (row : CorridorLink out.reference.index.size (Edges out))
    (present : row∈(result.shadows.get branch).corridors) :
    ∃ loc,result.shared.cuts.get row.dart.1=some loc ∧ ReferenceGateWindows.GlobalPred result.shared.windows loc.index row.price ∧
      row.price<2*result.shared.windows.value loc.index := by
  obtain ⟨_,prepared,ran⟩ := compile_data out names height cases built
  rw [ran branch] at present
  exact prepare_cut names height result.saved (ReferenceShadows.corridorLinks out) prepared (corridor_coherent out) row present

set_option maxHeartbeats 1200000 in
theorem actual_inherited (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result)
    (branch : Fin r) (link : ReferenceShadows.TreeLink out.reference.index.size (Edges out))
    (present : link∈(result.shadows.get branch).inherited) :
    ∃ loc,copyLocation result.shared branch link.stamp=some loc ∧
      ReferenceGateWindows.GlobalPred result.shared.windows loc.index (ofLex link.stamp).1 ∧
      (ofLex link.stamp).1<2*result.shared.windows.value loc.index := by
  obtain ⟨_,_,ran⟩ := compile_data out names height cases built
  let batch := result.shadows.get branch
  let demand := batch.gates.map GateLink.demand ++ batch.corridors.flatMap (CorridorLink.demands q)
  have body : batch.inherited=ReferenceShadows.treeLinks (ReferenceShadows.ownerIndex out) demand := by
    dsimp only [batch,demand]
    rw [ran branch]
    rfl
  have actual : link∈ReferenceShadows.treeLinks (ReferenceShadows.ownerIndex out) demand := body ▸ present
  obtain ⟨_,row,mem,_,stamp⟩ := ReferenceShadows.tree_link_origin (ReferenceShadows.ownerIndex out) demand actual
  rw [←stamp]
  rcases List.mem_append.mp mem with gate | cut
  · obtain ⟨row,used,rfl⟩ := List.mem_map.mp gate
    obtain ⟨packet,loc,_,indexed,_,_,price,rounded⟩ := actual_gate out names height cases built branch row used
    exact ⟨loc,(copy_gate result.shared branch row.state row.price).trans indexed,price,rounded⟩
  · obtain ⟨row,used,isDemand⟩ := List.mem_flatMap.mp cut
    obtain ⟨loc,indexed,price,rounded⟩ := actual_cut out names height cases built branch row used
    simp only [CorridorLink.demands,List.mem_cons,List.mem_nil_iff,or_false] at isDemand
    rcases isDemand with rfl | rfl <;>
      exact ⟨loc,(copy_corridor result.shared branch row.dart.1 row.price).trans indexed,price,rounded⟩

def linkLocation (out : Pivots) (result : Result out names r q) (branch : Fin r)
    (source : NativeBucketHierarchy.Source out.reference.index.size q (Edges out)) : Option Location :=
  match source with
  | .gate row => (result.shared.gates.get branch).get row.state
  | .corridor row => result.shared.cuts.get row.dart.1
  | .inherited row => copyLocation result.shared branch row.stamp

theorem actual_source (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result)
    (branch : Fin r) (source : NativeBucketHierarchy.Source out.reference.index.size q (Edges out))
    (present : source∈NativeBucketHierarchy.sources out (result.shadows.get branch)) :
    ∃ loc,linkLocation out result branch source=some loc ∧
      ReferenceGateWindows.GlobalPred result.shared.windows loc.index source.price ∧
      source.price<2*result.shared.windows.value loc.index := by
  cases source with
  | gate row =>
    have used := (NativeBucketHierarchy.source_gate out (result.shadows.get branch) row).mp present
    obtain ⟨_,loc,_,indexed,_,_,price,rounded⟩ := actual_gate out names height cases built branch row used
    exact ⟨loc,indexed,price,rounded⟩
  | corridor row =>
    have used := (NativeBucketHierarchy.source_corridor out (result.shadows.get branch) row).mp present
    exact actual_cut out names height cases built branch row used
  | inherited row =>
    have used := (NativeBucketHierarchy.source_inherited out (result.shadows.get branch) row).mp present
    exact actual_inherited out names height cases built branch row used

private def located (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result)
    (branch : Fin r) (source : NativeBucketHierarchy.Source out.reference.index.size q (Edges out))
    (present : source∈NativeBucketHierarchy.sources out (result.shadows.get branch)) : Location :=
  (linkLocation out result branch source).get (by
    obtain ⟨loc,found,_⟩ := actual_source out names height cases built branch source present
    simp [found])

private theorem located_exact (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result)
    (branch : Fin r) (source : NativeBucketHierarchy.Source out.reference.index.size q (Edges out))
    (present : source∈NativeBucketHierarchy.sources out (result.shadows.get branch)) :
    let loc := located out names height cases built branch source present
    ReferenceGateWindows.GlobalPred result.shared.windows loc.index source.price ∧
      source.price<2*result.shared.windows.value loc.index := by
  obtain ⟨loc,found,previous,rounded⟩ := actual_source out names height cases built branch source present
  have same : located out names height cases built branch source present=loc := by
    apply Option.some.inj
    exact (Option.some_get (by simp [found])).trans found
  rw [same]
  exact ⟨previous,rounded⟩

def bucket (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result)
    (branch : Fin r) (source : NativeBucketHierarchy.Source out.reference.index.size q (Edges out))
    (present : source∈NativeBucketHierarchy.sources out (result.shadows.get branch)) :
    Fin result.shared.windows.values.size :=
  let loc := located out names height cases built branch source present
  ⟨loc.index,(Nat.lt_succ_self _).trans (located_exact out names height cases built branch source present).1.1⟩

def heights (table : Windows n) : Vector ℝ≥0 table.values.size := ⟨table.values,rfl⟩

theorem height_ascending (table : Windows n) :
    ∀ i j,i≤j → (heights table).get i≤(heights table).get j :=
  table.ascending

theorem bucket_price (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result)
    (branch : Fin r) (source : NativeBucketHierarchy.Source out.reference.index.size q (Edges out))
    (present : source∈NativeBucketHierarchy.sources out (result.shadows.get branch)) :
    let table := result.shared.windows
    let k := bucket out names height cases built branch source present
    (heights table).get k≤source.price ∧ source.price<2*(heights table).get k := by
  intro table k
  have eq : (heights table).get k=table.value k.val := (table.value_at k).symm
  rw [eq]
  have numeric := located_exact out names height cases built branch source present
  exact ⟨numeric.1.2.1,numeric.2⟩

def hierarchy (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result) (branch : Fin r) :=
  NativeBucketHierarchy.batchForest out (result.shadows.get branch) (heights result.shared.windows)
    (bucket out names height cases built branch)

/-- Merging a bucket records a genuine original gate, cut or inherited
shadow incidence, with its attained physical support bounded by the bucket. -/
theorem hierarchy_price (out : Pivots) (names height : Nat) (cases : Vector (Branch out q b C) r)
    {result : Result out names r q} (built : compile out names height cases=some result) (branch : Fin r)
    {tree : NativeMergeHierarchy.Tree (out.reference.index.size+q)
      (NativeBucketHierarchy.Source out.reference.index.size q (Edges out)) ℝ≥0}
    (atTree : tree∈NativeMergeHierarchy.forest (hierarchy out names height cases built branch))
    {link : NativeMergeHierarchy.Link (out.reference.index.size+q)
      (NativeBucketHierarchy.Source out.reference.index.size q (Edges out)) ℝ≥0}
    (inside : link∈tree.links) : link.height≤link.id.price ∧ link.id.price≤2*link.height := by
  let bank := heights result.shared.windows
  let active := result.shadows.get branch
  let index := bucket out names height cases built branch
  have all (row : NativeBucketHierarchy.Registered out.reference.index.size q (Edges out) result.shared.windows.values.size)
      (registered : row∈NativeBucketHierarchy.register out active index) :
      bank.get row.2≤row.1.price ∧ row.1.price≤2*bank.get row.2 := by
    obtain ⟨present,eq⟩ := (NativeBucketHierarchy.register_mem out active index row.1 row.2).mp registered
    obtain ⟨below,above⟩ := bucket_price out names height cases built branch row.1 present
    change index row.1 present=row.2 at eq
    rw [←eq]
    exact ⟨below,above.le⟩
  exact NativeBucketHierarchy.forest_attained bank _ (height_ascending _) all atTree inside

/-- Two rounds of eight shifts share the same finite name catalog and one
physical corridor table. The input branch type retains both coordinates. -/
def twoRounds (out : Pivots) (names height : Nat)
    (cases : Fin 2 → Fin 8 → Branch out q b C) : Option (Result out names (2*8) q) :=
  compile out names height (Vector.ofFn fun i => cases i.divNat i.modNat)

theorem twoRounds_read (out : Pivots) (names height : Nat) (cases : Fin 2 → Fin 8 → Branch out q b C)
    {result : Result out names (2*8) q} (built : twoRounds out names height cases=some result)
    (round : Fin 2) (shift : Fin 8) :
    result.saved.get (Fin.mkDivMod round shift) =
      Packets (ReferenceGateWindows.actualInput out (cases round shift).anchor
        (cases round shift).radiusName (cases round shift).input) := by
  let branches : Vector (Branch out q b C) (2*8) := Vector.ofFn fun i => cases i.divNat i.modNat
  let key := Fin.mkDivMod round shift
  have stored : branches.get key=cases round shift := by
    have read : branches.get key=cases key.divNat key.modNat := Vector.getElem_ofFn _
    simpa only [Fin.divNat_mkDivMod,Fin.modNat_mkDivMod,key] using read
  obtain ⟨saved,_,_⟩ := compile_data out names height branches built
  rw [saved]
  change ((branchInputs out branches).map Packets).get key=_
  have read : ((branchInputs out branches).map Packets).get key =
      Packets ((branchInputs out branches).get key) := Vector.getElem_map _ _
  rw [read,branchInput_read,stored]

end Native

end

end UndirectedSSSP.NativeGateRangeAssembly
