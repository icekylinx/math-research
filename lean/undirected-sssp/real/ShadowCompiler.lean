import ShadowCycles
import GateSweep

/-! Compile the gate arrays, strict atoms, and corridor core identifiers
from finite planning rows. Threshold comparisons are strict; equality waits
until the next open class. -/
namespace UndirectedSSSP.ShadowCompiler
variable {n b : Nat} {C D : Type*} [DecidableEq C] [LinearOrder D]

structure Row (V D : Type*) where
  tail : V
  head : V
  cost : D
  reset : Bool

structure Input (n b : Nat) (C D : Type*) where
  owner : Fin n → C
  position : Fin n → Fin b
  radius : Fin n → D
  rows : List (Row (Fin n) D)
  corridors : List (Row C D)
  front : Vector D b
  back : Vector D b

variable (p : Input n b C D)

def src (rev : Bool) (e : Row (Fin n) D) : Fin b :=
  if rev then (p.position e.head).rev else p.position e.tail
def dest (rev : Bool) (e : Row (Fin n) D) : Fin b :=
  if rev then (p.position e.tail).rev else p.position e.head

def rows (rev : Bool) (x : Fin b) : List (Fin b) :=
  (p.rows.filter (fun e => !e.reset && decide (src p rev e=x ∧ x<dest p rev e))).map (dest p rev)

omit [DecidableEq C] [LinearOrder D] in
theorem rows_order (rev : Bool) (x : Fin b) (y : Fin b) (mem : y∈rows p rev x) : x<y := by
  obtain ⟨e,h,eq⟩ := List.mem_map.mp mem
  obtain ⟨_,test⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  exact eq ▸ (of_decide_eq_true test).2

omit [DecidableEq C] [LinearOrder D] in
theorem row_mem (rev : Bool) {e : Row (Fin n) D} (real : e∈p.rows) (normal : e.reset=false)
    (order : src p rev e<dest p rev e) : dest p rev e ∈ rows p rev (src p rev e) := by
  exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨real,by simp [normal,order]⟩,rfl⟩

def deposit (rev : Bool) (a : Vector D b) (es : List (Row (Fin n) D)) : Vector D b :=
  es.foldl (fun acc e => if e.reset then GateSweep.write acc (dest p rev e) e.cost else acc) a

omit [DecidableEq C] in
theorem deposit_le (rev : Bool) (a : Vector D b) (es : List (Row (Fin n) D)) (x : Fin b) :
    (deposit p rev a es).get x≤a.get x := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    change (deposit p rev (if e.reset then GateSweep.write a (dest p rev e) e.cost else a) es).get x ≤ a.get x
    apply (ih _).trans
    by_cases h : e.reset=true
    · rw [if_pos h,GateSweep.read_write]
      split
      · rename_i same
        rw [same]
        exact min_le_right _ _
      · rfl
    · rw [if_neg h]

omit [DecidableEq C] in
theorem seed_le (rev : Bool) (a : Vector D b) (es : List (Row (Fin n) D)) {e : Row (Fin n) D}
    (real : e∈es) (reset : e.reset=true) : (deposit p rev a es).get (dest p rev e)≤e.cost := by
  induction es generalizing a with
  | nil => cases real
  | cons r rs ih =>
    obtain rfl | later := List.mem_cons.mp real
    · change (deposit p rev (if e.reset then _ else _) rs).get _≤e.cost
      rw [if_pos reset]
      apply (deposit_le _ _ _ _ _).trans
      rw [GateSweep.read_write,if_pos rfl]
      exact min_le_left _ _
    · exact ih _ later

def values (rev : Bool) : Vector D b :=
  let start := if rev then p.back else p.front
  GateSweep.forward (rows p rev) (deposit p rev start p.rows)
def income (x : Fin n) := (values p false).get (p.position x)
def outgo (x : Fin n) := (values p true).get (p.position x).rev
def price (x : Fin n) := max (max (income p x) (outgo p x)) (p.radius x)

omit [DecidableEq C] in
theorem ordinary_decrease (rev : Bool) {e : Row (Fin n) D} (real : e∈p.rows) (normal : e.reset=false)
    (leg : src p rev e≤dest p rev e) : (values p rev).get (dest p rev e)≤(values p rev).get (src p rev e) := by
  obtain lt | eq := lt_or_eq_of_le leg
  · exact GateSweep.arc_min _ _ (rows_order p rev) (row_mem p _ real normal lt)
  · rw [eq]

omit [DecidableEq C] in
theorem reset_decrease (rev : Bool) {e : Row (Fin n) D} (real : e∈p.rows) (reset : e.reset=true) :
    (values p rev).get (dest p rev e)≤e.cost :=
  (GateSweep.decreases _ _ _ _).trans (seed_le p rev _ p.rows real reset)

def sameRow (e : Row (Fin n) D) : Prop :=
  e.reset=false ∧ p.position e.tail=p.position e.head ∧ e.cost<max (price p e.tail) (price p e.head)

def joins (es : List (Row X D)) (x y : X) := ∃ e∈es,
  (e.tail=x ∧ e.head=y) ∨ (e.tail=y ∧ e.head=x)

noncomputable def atoms : List (Fin n × Fin n) := by
  classical exact (p.rows.filter (fun e => decide (sameRow p e))).map (fun e => (e.tail,e.head))
def cuts (s : D) : List (C × C) :=
  (p.corridors.filter (fun c => decide (c.cost<s))).map (fun c => (c.tail,c.head))

def cheapPath (maxCost : D) (x y : C) :=
  Bottleneck.Path (fun a b => ∃ c∈p.corridors,c.cost≤maxCost ∧
    ((c.tail=a ∧ c.head=b) ∨ (c.tail=b ∧ c.head=a))) x y

omit [DecidableEq C] in
theorem path_at {z s : D} {x y : C} (paid : cheapPath p z x y) (light : z<s) :
    Bottleneck.Path (ThresholdComponents.arc (cuts p s)) x y := by
  apply paid.mono
  rintro a b ⟨c,known,h,ends⟩
  have listed : (c.tail,c.head)∈cuts p s := List.mem_map.mpr
    ⟨c,List.mem_filter.mpr ⟨known,decide_eq_true (h.trans_lt light)⟩,rfl⟩
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl listed
  · exact .inr listed

/-- Local geometric facts on the actual planning rows. The ordinary rows
respect the topological numbers of the macro-free block DAG. -/
structure Geometry (p : Input n b C D) : Prop where
  ordered : ∀ e∈p.rows,e.reset=false → p.position e.tail≤p.position e.head
  radius : ∀ e∈p.rows,p.radius e.tail≠p.radius e.head →
    max (p.radius e.tail) (p.radius e.head) ≤ e.cost
  reset : ∀ e∈p.rows,e.reset=true → p.radius e.tail≤e.cost
  owner : ∀ e∈p.rows,cheapPath p e.cost (p.owner e.tail) (p.owner e.head)

omit [DecidableEq C] in
theorem atom_iff {x y : Fin n} :
    ThresholdComponents.arc (atoms p) x y ↔ ∃ e∈p.rows, sameRow p e ∧
      ((e.tail=x ∧ e.head=y) ∨ (e.tail=y ∧ e.head=x)) := by
  classical
  have oriented (a b : Fin n) : (a,b)∈atoms p ↔ ∃e∈p.rows,sameRow p e ∧ e.tail=a ∧ e.head=b := by
    constructor
    · intro h
      obtain ⟨e,he,eq⟩ := List.mem_map.mp h
      exact ⟨e,(List.mem_filter.mp he).1,of_decide_eq_true (List.mem_filter.mp he).2,Prod.mk.inj eq⟩
    · rintro ⟨e,h,yes,ends⟩
      exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨h,decide_eq_true yes⟩,Prod.ext ends.1 ends.2⟩
  unfold ThresholdComponents.arc
  rw [oriented,oriented]
  aesop

noncomputable def gates : ShadowCycles.Gates (Fin n) C (Fin n) D :=
  ⟨income p,outgo p,p.radius,p.owner,ThresholdComponents.names (atoms p),fun x => (p.position x).val⟩

omit [DecidableEq C] in
theorem atom_price (geo : Geometry p) {e : Row (Fin n) D} (edge : e∈p.rows) (same : sameRow p e) :
    price p e.tail=price p e.head := by
  obtain ⟨_,place,cheap⟩ := same
  have incomeEq : income p e.tail=income p e.head := by simp [income,place]
  have outEq : outgo p e.tail=outgo p e.head := by simp [outgo,place]
  by_cases eq : p.radius e.tail=p.radius e.head
  · simp [price,incomeEq,outEq,eq]
  have bound := geo.radius e edge eq
  have r1 := (le_max_left _ _).trans bound
  have r2 := (le_max_right _ _).trans bound
  let seed := max (income p e.head) (outgo p e.head)
  have above : e.cost<seed := by
    by_contra! no
    have x : price p e.tail≤e.cost := by unfold price;rw [incomeEq,outEq];exact max_le no r1
    have y : price p e.head≤e.cost := max_le no r2
    exact (not_lt_of_ge (max_le x y)) cheap
  unfold price
  rw [incomeEq,outEq]
  change max seed _=max seed _
  rw [max_eq_left (r1.trans above.le),max_eq_left (r2.trans above.le)]


structure Together (p : Input n b C D) (s : D) (x y : Fin n) : Prop where
  pos : p.position x=p.position y
  val : price p x=price p y
  core : price p x<s → ThresholdComponents.names (cuts p s) (p.owner x)=
    ThresholdComponents.names (cuts p s) (p.owner y)

theorem Together.flip {s : D} {x y : Fin n} (t : Together p s x y) : Together p s y x :=
  ⟨t.pos.symm,t.val.symm,fun h => (t.core (t.val.trans_lt h)).symm⟩

theorem Together.trans {s : D} {x y z : Fin n} (a : Together p s x y) (b : Together p s y z) :
    Together p s x z := ⟨a.pos.trans b.pos,a.val.trans b.val,fun h => (a.core h).trans
    (b.core (a.val.symm.trans_lt h))⟩

theorem one_atom (geo : Geometry p) (s : D) {e : Row (Fin n) D} (h : e∈p.rows) (yes : sameRow p e) :
    Together p s e.tail e.head := by
  have eq := atom_price p geo h yes
  refine ⟨yes.2.1,eq,?_⟩
  intro low
  have small := yes.2.2
  rw [←eq,max_self] at small
  exact (ThresholdComponents.components_iff _ _ _).mpr (path_at p (geo.owner e h) (small.trans low))

theorem atom_data (geo : Geometry p) (s : D) {x y : Fin n}
    (eq : (gates p).atom x=(gates p).atom y) : Together p s x y := by
  have path := (ThresholdComponents.components_iff (atoms p) x y).mp eq
  clear eq
  induction path with
  | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
  | cons edge _ ih =>
    obtain ⟨e,h,yes,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := (atom_iff p).mp edge
    · exact (one_atom p geo s h yes).trans p ih
    · exact ((one_atom p geo s h yes).flip p).trans p ih

noncomputable def hop (geo : Geometry p) (s : D) {x y : Fin n}
    (eq : (gates p).atom x=(gates p).atom y) :
    ShadowCycles.AtomHop (gates p) s (cuts p s) x y := by
  have data := atom_data p geo s eq
  refine ⟨eq,congrArg Fin.val data.pos,?_,?_,data.val,?_⟩
  · change (values p false).get _=(values p false).get _
    rw [data.pos]
  · change (values p true).get (p.position x).rev=(values p true).get (p.position y).rev
    rw [data.pos]
  · intro opened
    exact (ThresholdComponents.components_iff _ _ _).mp (data.core opened)

noncomputable def realArc (geo : Geometry p) (s : D) (e : Row (Fin n) D)
    (real : e∈p.rows) (light : e.cost<s) :
    ShadowCycles.Arc (gates p) s (cuts p s) e.tail e.head := by
  refine ⟨e.cost,light,e.reset,?_,?_,?_,?_,geo.reset e real,?_,path_at p (geo.owner e real) light,?_,?_⟩
  · intro normal
    exact ordinary_decrease p false real normal (geo.ordered e real normal)
  · intro normal
    exact ordinary_decrease p true real normal (Fin.rev_le_rev.mpr (geo.ordered e real normal))
  · exact reset_decrease p false real
  · exact reset_decrease p true real
  · by_cases eq : p.radius e.tail=p.radius e.head
    · change p.radius e.head≤max (p.radius e.tail) e.cost
      rw [eq];exact le_max_left _ _
    · exact ((le_max_right _ _).trans (geo.radius e real eq)).trans (le_max_right _ _)
  · exact fun normal => geo.ordered e real normal
  · intro normal rank cheap
    have same : p.position e.tail=p.position e.head := Fin.ext rank
    apply ThresholdComponents.edge_names
    exact (atom_iff p).mpr ⟨e,real,⟨normal,same,cheap⟩,.inl ⟨rfl,rfl⟩⟩

noncomputable def identify (s : D) (x : Fin n) := ShadowCycles.block (gates p) (cuts p s) s x

theorem link (geo : Geometry p) (s : D) {x y : Fin n} (same : identify p s x=identify p s y) :
    Nonempty (ShadowCycles.Step (gates p) s (cuts p s) x y) := by
  unfold identify ShadowCycles.block at same
  by_cases ox : ShadowCycles.opened (gates p) s x <;> by_cases oy : ShadowCycles.opened (gates p) s y
  · simp only [if_pos ox,if_pos oy,Sum.inl.injEq] at same
    exact ⟨.shadow ox oy same⟩
  · simp [ox,oy] at same
  · simp [ox,oy] at same
  · simp only [if_neg ox,if_neg oy,Sum.inr.injEq] at same
    exact ⟨.atom (hop p geo s same)⟩


theorem numbered {T : Type*} {rel : T → T → Prop} {x y : T} (p : Bottleneck.Path rel x y) :
    ∃ k, ∃ site : Nat → T, site 0=x ∧ site k=y ∧ ∀ i<k,rel (site i) (site (i+1)) := by
  induction p with
  | nil x => exact ⟨0,fun _ => x,rfl,rfl,by simp⟩
  | @cons x z y edge _ ih =>
    obtain ⟨k,site,start,stop,step⟩ := ih
    let longer : Nat → T | 0 => x | j+1 => site j
    refine ⟨k+1,longer,rfl,stop,?_⟩
    intro i bound
    cases i with
    | zero => change rel x (site 0);rw [start];exact edge
    | succ i => exact step i (by omega)

def quotientArc (s : D) (a b : Sum C (Fin n)) :=
  ∃ e∈p.rows,e.cost<s ∧ identify p s e.tail=a ∧ identify p s e.head=b

theorem lifted (geo : Geometry p) (s : D) {a b : Sum C (Fin n)}
    (path : Bottleneck.Path (quotientArc p s) a b) :
    ∀ x y, identify p s x=a → identify p s y=b →
      Bottleneck.Path (fun i j => Nonempty (ShadowCycles.Step (gates p) s (cuts p s) i j)) x y := by
  induction path with
  | nil a =>
    intro x y hx hy
    exact .cons (link p geo s (hx.trans hy.symm)) (.nil _)
  | cons edge _ ih =>
    intro x y hx hy
    obtain ⟨e,real,light,lo,hi⟩ := edge
    exact .cons (link p geo s (hx.trans lo.symm)) (.cons ⟨.row (realArc p geo s e real light)⟩
      (ih _ _ hi hy))

/-- Every quotient row on a directed cycle is a loop. Removing the loops
therefore gives a DAG at this strict threshold. -/
theorem acyclic (geo : Geometry p) (s : D) {a b : Sum C (Fin n)}
    (edge : quotientArc p s a b) (back : Bottleneck.Path (quotientArc p s) b a) : a=b := by
  classical
  obtain ⟨e,real,light,ha,hb⟩ := edge
  obtain ⟨k,site,first,last,travel⟩ := numbered (lifted p geo s back _ _ hb ha)
  let cycle : Nat → Fin n | 0 => e.tail | j+1 => site j
  have closed : cycle (k+1)=cycle 0 := last
  have moves (j : Nat) (hj : j<k+1) :
      ShadowCycles.Step (gates p) s (cuts p s) (cycle j) (cycle (j+1)) := by
    cases j with
    | zero =>
      change ShadowCycles.Step _ _ _ e.tail (site 0)
      rw [first]
      exact .row (realArc p geo s e real light)
    | succ j => exact Classical.choice (travel j (by omega))
  have rigid := ShadowCycles.strict_cycle (gates p) s (cuts p s) cycle (k+1) closed moves 0 (by omega)
  change identify p s e.tail=identify p s (site 0) at rigid
  rw [first,ha,hb] at rigid
  exact rigid

end UndirectedSSSP.ShadowCompiler
