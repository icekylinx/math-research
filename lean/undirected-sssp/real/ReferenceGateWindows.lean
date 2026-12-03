import ReferenceShadows
import ShadowCompiler
import DyadicTable

/-! Materialize attained finite planning gates, attach them to the native
owner index, and read their registered price windows by integer name. -/

noncomputable section

namespace UndirectedSSSP.ReferenceGateWindows

open scoped NNReal
open ReferenceShadows (Stamp finiteStamp)
open ShadowCompiler (Input Row)

abbrev Code := WithTop Stamp

variable {q b : Nat} {C : Type*}

private theorem finite_iff {value : Code} {tag : Stamp} :
    finiteStamp value = some tag ↔ value = (tag : Code) := by
  induction value using WithTop.recTopCoe <;> simp [finiteStamp]

/-- Reuse the two actual block sweeps, retaining a gate's source price and
source name in the same stamp. The top value has no finite gate. -/
def names (P : Input q b C Code) : Vector (Option Stamp) q :=
  let forward := ShadowCompiler.values P false
  let backward := ShadowCompiler.values P true
  Vector.ofFn fun i => finiteStamp (max (max (forward.get (P.position i))
    (backward.get (P.position i).rev)) (P.radius i))

theorem names_read (P : Input q b C Code) (i : Fin q) :
    (names P).get i = finiteStamp (ShadowCompiler.price P i) :=
  Vector.getElem_ofFn i.isLt

def numerical (P : Input q b C Code) (i : Fin q) : Option ℝ≥0 :=
  ((names P).get i).map fun name => (ofLex name).1

theorem numerical_read (P : Input q b C Code) (i : Fin q) (price : ℝ≥0) :
    numerical P i = some price ↔ ∃ tag : Stamp,
      ShadowCompiler.price P i = (tag : Code) ∧ (ofLex tag).1 = price := by
  unfold numerical
  rw [names_read]
  constructor
  · intro got
    rcases h : finiteStamp (ShadowCompiler.price P i) with _ | tag
    · simp [h] at got
    · refine ⟨tag,finite_iff.mp h,?_⟩
      exact Option.some.inj (by simpa only [h,Option.map_some] using got)
  · rintro ⟨tag,eq,rfl⟩
    rw [finite_iff.mpr eq]
    rfl

private theorem min_choice {D : Type*} [LinearOrder D] (x y : D) :
    min x y = x ∨ min x y = y := by
  rcases le_total x y with left | right
  · exact Or.inl (min_eq_left left)
  · exact Or.inr (min_eq_right right)

private theorem max_choice {D : Type*} [LinearOrder D] (x y : D) :
    max x y = x ∨ max x y = y := by
  rcases le_total x y with left | right
  · exact Or.inr (max_eq_right left)
  · exact Or.inl (max_eq_left right)

/-- Depositing reset rows keeps either an actual initial register or the
price and name of an actual reset row at its depositing endpoint. -/
theorem deposit_origin (P : Input q b C Code) (rev : Bool) (a : Vector Code b)
    (rows : List (Row (Fin q) Code)) (i : Fin b) :
    (ShadowCompiler.deposit P rev a rows).get i = a.get i ∨
      ∃ edge ∈ rows, edge.reset = true ∧ ShadowCompiler.dest P rev edge = i ∧
        (ShadowCompiler.deposit P rev a rows).get i = edge.cost := by
  induction rows generalizing a with
  | nil => exact Or.inl rfl
  | cons edge rest ih =>
    let next := if edge.reset then GateSweep.write a (ShadowCompiler.dest P rev edge) edge.cost else a
    have branch : ShadowCompiler.deposit P rev a (edge::rest) =
        ShadowCompiler.deposit P rev next rest := rfl
    rw [branch]
    rcases ih next with old | ⟨source,member,reset,ends,eq⟩
    · by_cases enabled : edge.reset = true
      · by_cases placed : ShadowCompiler.dest P rev edge = i
        · have atI : next.get i = min edge.cost (a.get i) := by
            change (if edge.reset then GateSweep.write a (ShadowCompiler.dest P rev edge) edge.cost else a).get i = _
            rw [ite_eq_left enabled,GateSweep.read_write,ite_eq_left placed,placed]
          rcases min_choice edge.cost (a.get i) with edgePrice | register
          · exact Or.inr ⟨edge,List.mem_cons_self,enabled,placed,old.trans (atI.trans edgePrice)⟩
          · exact Or.inl (old.trans (atI.trans register))
        · exact Or.inl (old.trans (by
            change (if edge.reset then GateSweep.write a (ShadowCompiler.dest P rev edge) edge.cost else a).get i = _
            rw [ite_eq_left enabled,GateSweep.read_write,ite_eq_right placed]))
      · exact Or.inl (old.trans (by simp [next,enabled]))
    · exact Or.inr ⟨source,List.mem_cons_of_mem _ member,reset,ends,eq⟩

/-- The threshold name has a real initial register or a real reset incidence,
and its source can reach the relevant block in the selected direction. -/
def Reached (P : Input q b C Code) (rev : Bool) (i : Fin b) (tag : Stamp) : Prop :=
  ∃ source : Fin b, GateSweep.reaches (ShadowCompiler.rows P rev) source i ∧
    ((if rev then P.back else P.front).get source = (tag : Code) ∨
      ∃ edge ∈ P.rows, edge.reset = true ∧ ShadowCompiler.dest P rev edge = source ∧ edge.cost = (tag : Code))

theorem values_origin (P : Input q b C Code) (rev : Bool) {i : Fin b} {tag : Stamp}
    (finite : (ShadowCompiler.values P rev).get i = (tag : Code)) : Reached P rev i tag := by
  let initial := if rev then P.back else P.front
  let registered := ShadowCompiler.deposit P rev initial P.rows
  obtain ⟨source,route,attained⟩ := GateSweep.attained (ShadowCompiler.rows P rev)
    registered (List.finRange b) i
  have stamp : registered.get source = (tag : Code) := attained.symm.trans finite
  refine ⟨source,route,?_⟩
  rcases deposit_origin P rev initial P.rows source with old | ⟨edge,listed,enclosed,toSource,value⟩
  · exact Or.inl (old.symm.trans stamp)
  · exact Or.inr ⟨edge,listed,enclosed,toSource,value.symm.trans stamp⟩

inductive Cause (P : Input q b C Code) (i : Fin q) (tag : Stamp) : Prop
  | income (hit : Reached P false (P.position i) tag)
  | outgo (hit : Reached P true (P.position i).rev tag)
  | radius (hit : P.radius i = (tag : Code))

/-- Every finite gate's name is inherited from the attaining incoming or
outgoing threshold, or its own radius register. -/
theorem name_cause (P : Input q b C Code) (i : Fin q) (tag : Stamp)
    (found : (names P).get i = some tag) : Cause P i tag := by
  rw [names_read,finite_iff] at found
  unfold ShadowCompiler.price at found
  rcases max_choice (max (ShadowCompiler.income P i) (ShadowCompiler.outgo P i)) (P.radius i) with directional | radius
  · rw [directional] at found
    rcases max_choice (ShadowCompiler.income P i) (ShadowCompiler.outgo P i) with front | back
    · rw [front] at found
      exact .income (values_origin P false found)
    · rw [back] at found
      exact .outgo (values_origin P true found)
  · exact .radius (radius.symm.trans found)

theorem numerical_pays (P : Input q b C Code) (i : Fin q) {radius price : ℝ≥0}
    (input : ((toLex (radius,0) : Stamp) : Code) ≤ P.radius i)
    (found : numerical P i = some price) : radius ≤ price := by
  obtain ⟨tag,hit,eq⟩ := (numerical_read P i price).mp found
  have pay : ((toLex (radius,0) : Stamp) : Code) ≤ (tag : Code) := by
    rw [← hit]
    exact input.trans (le_max_right _ _)
  have disj := Prod.Lex.toLex_le_toLex.mp (WithTop.coe_le_coe.mp pay)
  rcases disj with lt | ⟨same,_⟩
  · exact lt.le.trans eq.le
  · exact (same.trans eq).le

/-- Erase a name without changing either the real value or infinity. -/
def erase (value : Code) : WithTop ℝ≥0 :=
  value.map (fun tag => (ofLex tag).1)

private theorem erase_mono : Monotone erase := by
  intro a b order
  induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe
  · exact le_rfl
  · simp at order
  · exact le_top
  · have compared := Prod.Lex.toLex_le_toLex.mp (WithTop.coe_le_coe.mp order)
    rcases compared with lt | ⟨same,_⟩
    · exact WithTop.coe_le_coe.mpr lt.le
    · exact WithTop.coe_le_coe.mpr same.le

private def eraseRow {V : Type*} (row : Row V Code) : Row V (WithTop ℝ≥0) :=
  ⟨row.tail,row.head,erase row.cost,row.reset⟩

/-- The numerical planning input keeps the actual graph and block indices. Its
strict tests compare prices without using the source-name tie-breaker. -/
def eraseInput (P : Input q b C Code) : Input q b C (WithTop ℝ≥0) :=
  ⟨P.owner,P.position,erase ∘ P.radius,P.rows.map eraseRow,P.corridors.map eraseRow,
    P.front.map erase,P.back.map erase⟩

private theorem erase_get {n : Nat} (a : Vector Code n) (j : Fin n) :
    (a.map erase).get j = erase (a.get j) := Vector.getElem_map erase j.isLt

private theorem erase_write {n : Nat} (a : Vector Code n) (j : Fin n) (value : Code) :
    (GateSweep.write a j value).map erase = GateSweep.write (a.map erase) j (erase value) := by
  unfold GateSweep.write
  rw [Vector.map_set,erase_mono.map_min,erase_get]

private theorem erase_scatter {n : Nat} (value : Code) (a : Vector Code n) (xs : List (Fin n)) :
    (GateSweep.scatter value a xs).map erase = GateSweep.scatter (erase value) (a.map erase) xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [GateSweep.scatter,ih,erase_write]

private theorem erase_sweep {n : Nat} (adj : GateSweep.Rows n) (a : Vector Code n) (xs : List (Fin n)) :
    (GateSweep.run adj a xs).map erase = GateSweep.run adj (a.map erase) xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [GateSweep.run,GateSweep.run,ih,erase_scatter,erase_get]

private theorem erase_deposit (P : Input q b C Code) (rev : Bool) (a : Vector Code b)
    (xs : List (Row (Fin q) Code)) :
    (ShadowCompiler.deposit P rev a xs).map erase =
      ShadowCompiler.deposit (eraseInput P) rev (a.map erase) (xs.map eraseRow) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases reset : x.reset
    · simpa only [ShadowCompiler.deposit,List.foldl_cons,List.map_cons,eraseRow,reset,
        Bool.false_eq_true,ite_false] using ih a
    · change (ShadowCompiler.deposit P rev (if x.reset then
        GateSweep.write a (ShadowCompiler.dest P rev x) x.cost else a) xs).map erase =
        ShadowCompiler.deposit (eraseInput P) rev (if x.reset then
          GateSweep.write (a.map erase) (ShadowCompiler.dest P rev x) (erase x.cost) else a.map erase)
          (xs.map eraseRow)
      simp only [reset,ite_true,ih,erase_write]

private theorem erase_rows (P : Input q b C Code) (rev : Bool) :
    ShadowCompiler.rows (eraseInput P) rev = ShadowCompiler.rows P rev := by
  funext i
  simp only [ShadowCompiler.rows,eraseInput,List.filter_map,List.map_map]
  rfl

theorem erase_values (P : Input q b C Code) (rev : Bool) :
    ShadowCompiler.values (eraseInput P) rev = (ShadowCompiler.values P rev).map erase := by
  unfold ShadowCompiler.values GateSweep.forward
  rw [erase_sweep,erase_rows,erase_deposit]
  unfold eraseInput
  cases rev <;> rfl

/-- Forgetting source names after both named sweeps gives exactly the
numerical gate. -/
theorem erase_price (P : Input q b C Code) (i : Fin q) :
    ShadowCompiler.price (eraseInput P) i = erase (ShadowCompiler.price P i) := by
  simp only [ShadowCompiler.price,ShadowCompiler.income,ShadowCompiler.outgo,erase_values,
    erase_mono.map_max,erase_get]
  rfl

private def finiteValue (p : WithTop ℝ≥0) : Option ℝ≥0 :=
  WithTop.recTopCoe none some p

theorem numerical_exact (P : Input q b C Code) (i : Fin q) :
    numerical P i = finiteValue (ShadowCompiler.price (eraseInput P) i) := by
  rw [numerical,names_read,erase_price]
  generalize ShadowCompiler.price P i = tag
  induction tag using WithTop.recTopCoe <;> rfl

/-- All sites of a numerical provisional atom have the same finite gate
price and the same absence of a finite gate. Attaining names may differ. -/
theorem atom_numerical (P : Input q b C Code) (geo : ShadowCompiler.Geometry (eraseInput P))
    {x y : Fin q} (same : Bottleneck.Path (ThresholdComponents.arc (ShadowCompiler.atoms (eraseInput P))) x y) :
    numerical P x = numerical P y := by
  induction same with
  | nil => rfl
  | @cons x y z edge _ ih =>
    apply Eq.trans _ ih
    rw [numerical_exact,numerical_exact]
    apply congrArg finiteValue
    obtain ⟨row,used,atom,ends⟩ := (ShadowCompiler.atom_iff (eraseInput P)).mp edge
    have equal := ShadowCompiler.atom_price (eraseInput P) geo used atom
    rcases ends with ⟨h,k⟩ | ⟨k,h⟩
    · simpa only [h,k] using equal
    · exact (by simpa only [h,k] using equal.symm)

/-- Each attained source name and its numerical window are registered at a
direct integer address. The stored endpoints bracket possible queries. -/
structure Window (size : Nat) where
  low : Fin size
  high : Fin size
  width_pos : low < high

structure Windows (names : Nat) where
  values : Array ℝ≥0
  windows : Vector (Option (Window values.size)) names
  ascending : ∀ i j : Fin values.size, i ≤ j → values[i.val] ≤ values[j.val]

structure Location where
  index : Nat
  comparisons : Nat

variable {count : Nat}

def Windows.value (table : Windows count) (i : Nat) : ℝ≥0 :=
  table.values[i]?.getD 0

theorem Windows.value_at (table : Windows count) (i : Fin table.values.size) :
    table.value i.val = table.values[i.val] := by
  simp [Windows.value]

def Windows.covers (table : Windows count) (w : Window table.values.size) (price : ℝ≥0) : Prop :=
  table.value w.low.val ≤ price ∧ price < table.value w.high.val

def locate (table : Windows count) (w : Window table.values.size) (price : ℝ≥0) :
    Option Location :=
  if table.value w.low.val ≤ price then
    if price < table.value w.high.val then
      let result := DyadicTable.locate table.values 0 price w.low.val (w.high.val - w.low.val)
      some ⟨result.1,result.2 + 2⟩
    else none
  else none

def GlobalPred (table : Windows count) (i : Nat) (price : ℝ≥0) : Prop :=
  i + 1 < table.values.size ∧ table.value i ≤ price ∧ price < table.value (i+1) ∧
    ∀ j : Fin table.values.size, table.value j.val ≤ price → j.val ≤ i

/-- A successful window lookup finds the global predecessor. The two
endpoint checks are included in the reported comparison count. -/
theorem locate_spec (table : Windows count) (w : Window table.values.size) (price : ℝ≥0)
    {loc : Location} (found : locate table w price = some loc) :
    table.covers w price ∧ w.low.val ≤ loc.index ∧ loc.index < w.high.val ∧
      GlobalPred table loc.index price ∧
      loc.comparisons ≤ DyadicTable.bits (w.high.val - w.low.val) + 2 := by
  unfold locate at found
  split at found
  · rename_i low
    split at found
    · rename_i upper
      cases Option.some.inj found
      have bounds : w.low.val ≤ w.high.val := w.width_pos.le
      have end_eq : w.low.val + (w.high.val - w.low.val) = w.high.val :=
        Nat.add_sub_of_le bounds
      let r := DyadicTable.locate table.values 0 price w.low.val (w.high.val - w.low.val)
      have basic := DyadicTable.predecessor_spec table.value price w.low.val
        (w.high.val - w.low.val) low
      change w.low.val ≤ r.1 ∧ r.1 ≤ w.low.val + (w.high.val - w.low.val) ∧
        table.value r.1 ≤ price ∧ (r.1 = w.low.val + (w.high.val - w.low.val) ∨ price < table.value (r.1 + 1)) at basic
      rw [end_eq] at basic
      obtain ⟨fromLo,toHigh,below,next⟩ := basic
      have justBefore : price < table.value (r.1+1) := by
        rcases next with endPosition | follows
        · rw [endPosition] at below
          exact (not_lt_of_ge below upper).elim
        · exact follows
      have strict : r.1 < w.high.val :=
        toHigh.lt_of_ne (fun eq => not_lt_of_ge (eq ▸ below) upper)
      have nextIn : r.1+1 < table.values.size := lt_of_le_of_lt (Nat.succ_le_of_lt strict) w.high.isLt
      refine ⟨⟨low,upper⟩,fromLo,strict,⟨nextIn,below,justBefore,?_⟩,?_⟩
      · intro j accepted
        by_contra! later
        let nextIndex : Fin table.values.size := ⟨r.1+1,nextIn⟩
        have order : nextIndex ≤ j := Nat.succ_le_of_lt later
        have monotone := table.ascending nextIndex j order
        have step : table.value (r.1+1) ≤ table.value j.val := by
          rw [table.value_at nextIndex,table.value_at j]
          exact monotone
        exact not_lt_of_ge (step.trans accepted) justBefore
      · exact Nat.add_le_add_right (DyadicTable.comparisons table.value price w.low.val _) 2
    · cases found
  · cases found

theorem locate_exists (table : Windows count) (w : Window table.values.size) (price : ℝ≥0)
    (covers : table.covers w price) : ∃ loc, locate table w price = some loc := by
  obtain ⟨low,high⟩ := covers
  unfold locate
  rw [ite_eq_left low,ite_eq_left high]
  exact ⟨_,rfl⟩

def registered (table : Windows count) (tag : Stamp) : Option Location :=
  if name : (ofLex tag).2 < count then
    (table.windows.get ⟨(ofLex tag).2,name⟩).bind fun w => locate table w (ofLex tag).1
  else none

theorem registered_exact (table : Windows count) (tag : Stamp) {loc : Location}
    (hit : registered table tag = some loc) :
    ∃ (name : Fin count) (w : Window table.values.size),
      name.val = (ofLex tag).2 ∧ table.windows.get name = some w ∧
      GlobalPred table loc.index (ofLex tag).1 ∧
      loc.comparisons ≤ DyadicTable.bits (w.high.val - w.low.val) + 2 := by
  unfold registered at hit
  split at hit
  · rename_i found
    obtain ⟨w,win,atWindow⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨⟨(ofLex tag).2,found⟩,w,rfl,win,(locate_spec _ _ _ atWindow).2.2.2⟩
  · cases hit

theorem registered_exists (table : Windows count) (tag : Stamp)
    (name : Fin count) (same : name.val = (ofLex tag).2) (w : Window table.values.size)
    (present : table.windows.get name = some w) (covers : table.covers w (ofLex tag).1) :
    ∃ loc, registered table tag = some loc := by
  obtain ⟨loc,hit⟩ := locate_exists table w _ covers
  have valid : (ofLex tag).2 < count := same ▸ name.isLt
  refine ⟨loc,?_⟩
  have addr : (⟨(ofLex tag).2,valid⟩ : Fin count) = name := Fin.ext same.symm
  rw [registered,dite_eq_left valid,addr,present]
  exact hit

structure NamedLocation where
  tag : Stamp
  location : Location

/-- Retain the exact attained name next to the integer price position. -/
def registerNames (table : Windows count) (gates : Vector (Option Stamp) q) :
    Vector (Option NamedLocation) q :=
  Vector.ofFn fun i => (gates.get i).bind fun tag =>
    (registered table tag).map fun loc => ⟨tag,loc⟩

theorem registered_gate (table : Windows count) (P : Input q b C Code) (i : Fin q)
    (out : NamedLocation) (found : (registerNames table (names P)).get i = some out) :
    ShadowCompiler.price P i = (out.tag : Code) ∧ Cause P i out.tag ∧
      GlobalPred table out.location.index (ofLex out.tag).1 := by
  have read : (registerNames table (names P)).get i =
      ((names P).get i).bind (fun tag => (registered table tag).map fun loc => ⟨tag,loc⟩) :=
    Vector.getElem_ofFn i.isLt
  rw [read] at found
  obtain ⟨tag,saved,selected⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨loc,registeredHit,rfl⟩ := Option.map_eq_some_iff.mp selected
  obtain ⟨_,_,_,_,predecessor,_⟩ := registered_exact table tag registeredHit
  exact ⟨finite_iff.mp ((names_read P i).symm.trans saved),name_cause P i tag saved,predecessor⟩

/-- Add the named inherited owner radius to the current state's radius
register before evaluating the gate maximum. -/
def withRadii {n : Nat} (radii : Vector ℝ≥0 n) (anchor : Fin q → Fin n)
    (radiusName : Fin q → Nat) (P : Input q b C Code) : Input q b C Code :=
  { P with
    radius := fun i =>
      max (P.radius i) ((toLex (radii.get (anchor i),radiusName i) : Stamp) : Code) }

theorem with_radii_gate_pays {n : Nat} (radii : Vector ℝ≥0 n) (anchor : Fin q → Fin n)
    (radiusName : Fin q → Nat) (P : Input q b C Code) (i : Fin q) {price : ℝ≥0}
    (found : numerical (withRadii radii anchor radiusName P) i = some price) :
    radii.get (anchor i) ≤ price := by
  apply numerical_pays (withRadii radii anchor radiusName P) i _ found
  have tag : (toLex (radii.get (anchor i),0) : Stamp) ≤
      toLex (radii.get (anchor i),radiusName i) := Prod.Lex.toLex_le_toLex.mpr
        (.inr ⟨rfl,Nat.zero_le _⟩)
  exact (WithTop.coe_le_coe.mpr tag).trans (le_max_right _ _)

section Native

variable {num m k : Nat} {s : Fin num} {es : OriginalMarks.Original num m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ x, OriginalMarks.selected p x=true → g.stage.hard.get x=true}

local notation "Pivots" => ReferencePivots.Result g included

private abbrev Host (out : Pivots) := ReferenceCorridors.Slot out

def ownerRadius (out : Pivots) : Vector ℝ≥0 out.reference.index.size :=
  ReferenceShadows.ownerRadii (ReferenceShadows.ownerIndex out)
    (fun id => ReferenceCorridors.price out (id,false))

def actualInput (out : Pivots) (anchor : Fin q → Host out)
    (radiusName : Fin q → Nat) (P : Input q b C Code) : Input q b C Code :=
  withRadii (ownerRadius out) anchor radiusName P

structure Native (out : Pivots) (q : Nat) where
  gates : Vector (Option Stamp) q
  located : Vector (Option NamedLocation) q
  shadows : ReferenceShadows.Batch out q

/-- Share the actual named gate table between window registration and shadow
construction. The shadow demand's state ID indexes that same table. -/
def compile (out : Pivots) (table : Windows count) (anchor : Fin q → Host out)
    (radiusName : Fin q → Nat) (P : Input q b C Code) : Native out q :=
  let owner := ReferenceShadows.ownerIndex out
  let radii := ReferenceShadows.ownerRadii owner (fun id => ReferenceCorridors.price out (id,false))
  let saved := names (withRadii radii anchor radiusName P)
  let gates := fun i => (saved.get i).map (fun tag => (ofLex tag).1)
  ⟨saved,registerNames table saved,ReferenceShadows.compileOn out owner anchor gates⟩

/-- A successful registration names the actual finite price gate of a native
state and fixes its global predecessor. -/
theorem compiled_registered (out : Pivots) (table : Windows count) (anchor : Fin q → Host out)
    (radiusName : Fin q → Nat) (P : Input q b C Code) {i : Fin q} {placed : NamedLocation}
    (present : (compile out table anchor radiusName P).located.get i = some placed) :
    ShadowCompiler.price (actualInput out anchor radiusName P) i = (placed.tag : Code) ∧
      Cause (actualInput out anchor radiusName P) i placed.tag ∧
      GlobalPred table placed.location.index (ofLex placed.tag).1 :=
  registered_gate table (actualInput out anchor radiusName P) i placed present

/-- Every finite emitted gate pays the actual hard-reference radius at its
shadow anchor. Its name remains available at the emitted state ID. -/
theorem compiled_gate (out : Pivots) (table : Windows count) (anchor : Fin q → Host out)
    (radiusName : Fin q → Nat) (P : Input q b C Code)
    {link : ReferenceShadows.GateLink out.reference.index.size q}
    (present : link ∈ (compile out table anchor radiusName P).shadows.gates) :
    link.shadow = anchor link.state ∧ (ownerRadius out).get link.shadow ≤ link.price ∧
      ∃ tag, (compile out table anchor radiusName P).gates.get link.state = some tag ∧
        (ofLex tag).1 = link.price := by
  let named := actualInput out anchor radiusName P
  have step := (ReferenceShadows.gate_link_iff anchor (numerical named) link).mp present
  refine ⟨step.1, step.1 ▸ ?_, ?_⟩
  · exact with_radii_gate_pays (ownerRadius out) anchor radiusName P link.state step.2
  · obtain ⟨tag,equal,price⟩ := (numerical_read named link.state link.price).mp step.2
    exact ⟨tag,(names_read named link.state).trans (finite_iff.mpr equal),price⟩

end Native

end UndirectedSSSP.ReferenceGateWindows
