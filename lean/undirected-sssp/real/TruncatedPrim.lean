import Kruskal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Prod.Lex
import SSSP.LocalCosts

/-! Truncated Prim on original oriented incidence IDs. The handle array stores
one current best physical edge per outside target. Partial scans, the cut rule,
and charges for discarding an overflowing live heap use those actual IDs. -/
namespace UndirectedSSSP.TruncatedPrim
open Finset

abbrev Site (n : Nat) := Fin n
abbrev Dart (m : Nat) := Fin m × Bool

structure Graph (n m : Nat) (W : Type*) where
  edge : Fin m → Kruskal.Edge (Site n) W
  /-- Tied numerical weights can be made injective by attaching the original ID. -/
  unique : Function.Injective (fun e => (edge e).cost)

def tail (g : Graph n m W) (p : Dart m) : Site n := if p.2 then (g.edge p.1).y else (g.edge p.1).x
def head (g : Graph n m W) (p : Dart m) : Site n := if p.2 then (g.edge p.1).x else (g.edge p.1).y
def price (g : Graph n m W) (p : Dart m) : W := (g.edge p.1).cost

def input (g : Graph n m W) := (List.finRange m).map g.edge

theorem in_input (g : Graph n m W) (e : Fin m) : g.edge e∈input g := by simp [input]

def eligible (g : Graph n m W) (S : Finset (Site n)) (p : Dart m) := tail g p∈S ∧ head g p∉S
instance (g : Graph n m W) (S : Finset (Site n)) (p : Dart m) : Decidable (eligible g S p) :=
  inferInstanceAs (Decidable (_ ∧ _))

abbrev Table (n m : Nat) := Vector (Option (Dart m)) n

def read (t : Table n m) (v : Site n) := t[v.val]'v.isLt

def write (t : Table n m) (v : Site n) (o : Option (Dart m)) : Table n m := t.set v.val o v.isLt

private theorem read_write (t : Table n m) (x y : Site n) (o : Option (Dart m)) :
    read (write t x o) y = if y=x then o else read t y := by
  simp only [read,write,Vector.getElem_set]
  by_cases eq : y=x
  · subst y; simp
  · have no : x.val≠y.val := fun h => eq (Fin.ext h.symm)
    simp [eq,no]

structure Represents [LE W] (g : Graph n m W) (possible : Dart m→Prop) (t : Table n m) : Prop where
  origin : ∀ y d, read t y=some d → possible d ∧ head g d=y
  cheapest : ∀d, possible d → ∃e, read t (head g d)=some e ∧ price g e≤price g d

private theorem rep_congr [LE W] {g : Graph n m W} {P Q : Dart m→Prop} {t : Table n m}
    (h : Represents g P t) (eq : ∀d,P d↔Q d) : Represents g Q t := by
  exact ⟨fun y d yes => ⟨(eq d).mp (h.origin y d yes).1,(h.origin y d yes).2⟩,
    fun d yes => h.cheapest d ((eq d).mpr yes)⟩

def blank (n m : Nat) : Table n m := Vector.replicate n none

theorem blank_rep [LE W] (g : Graph n m W) : Represents g (fun _ => False) (blank n m) := by
  constructor <;> simp [blank,read]

def offer [LinearOrder W] (g : Graph n m W) (t : Table n m) (d : Dart m) : Table n m :=
  let y := head g d
  match read t y with
  | none => write t y (some d)
  | some e => if price g d < price g e then write t y (some d) else t

private theorem updated [LinearOrder W] (g : Graph n m W) (t : Table n m) (d : Dart m) :
    (∀y, y≠head g d → read (offer g t d) y=read t y) ∧
    ∃ p, read (offer g t d) (head g d)=some p ∧
      (p=d ∨ read t (head g d)=some p) ∧ price g p≤price g d ∧
      ∀z, read t (head g d)=some z → price g p≤price g z := by
  cases old : read t (head g d) with
  | none =>
    simp only [offer,old,read_write]
    exact ⟨fun y ne => if_neg ne,d,by simp,Or.inl rfl,le_rfl,by simp⟩
  | some z =>
    by_cases cheaper : price g d<price g z
    · simp only [offer,old,if_pos cheaper,read_write]
      exact ⟨fun y ne => if_neg ne,d,by simp,Or.inl rfl,le_rfl,by intro v eq; cases eq; exact cheaper.le⟩
    · simp only [offer,old,if_neg cheaper]
      exact ⟨fun _ _ => trivial,z,rfl,Or.inr rfl,le_of_not_gt cheaper,by intro v eq; cases eq; exact le_rfl⟩

theorem offer_rep [LinearOrder W] (g : Graph n m W) (P : Dart m→Prop) (t : Table n m)
    (previous : Represents g P t) (d : Dart m) : Represents g (fun z => P z ∨ z=d) (offer g t d) := by
  obtain ⟨other,p,slot,actual,le,oldLe⟩ := updated g t d
  constructor
  · intro y a eq
    by_cases target : y=head g d
    · subst y; have same := Option.some.inj (eq.symm.trans slot); subst a
      rcases actual with rfl | old
      · exact ⟨Or.inr rfl,rfl⟩
      · obtain ⟨orig,hd⟩ := previous.origin _ _ old; exact ⟨Or.inl orig,hd⟩
    · obtain ⟨orig,hd⟩ := previous.origin _ _ (by rw [←other y target]; exact eq)
      exact ⟨Or.inl orig,hd⟩
  · intro a member
    rcases member with before | rfl
    · obtain ⟨b,hb,cheaper⟩ := previous.cheapest a before
      by_cases target : head g a=head g d
      · rw [target] at hb ⊢; exact ⟨p,slot,(oldLe b hb).trans cheaper⟩
      · exact ⟨b,(other _ target).trans hb,cheaper⟩
    · exact ⟨p,slot,le⟩

def feed [LinearOrder W] (g : Graph n m W) (t : Table n m) (ds : List (Dart m)) := ds.foldl (offer g) t

theorem feed_rep [LinearOrder W] (g : Graph n m W) (P : Dart m→Prop) (t : Table n m)
    (prev : Represents g P t) (ds : List (Dart m)) : Represents g (fun z => P z ∨ z∈ds) (feed g t ds) := by
  induction ds generalizing t P with
  | nil => exact rep_congr prev (by simp)
  | cons d ds ih =>
    have step := ih _ _ (offer_rep g P t prev d)
    apply rep_congr step
    intro z; simp only [List.mem_cons]; tauto

/-- Removing the handle of the newly reached vertex removes exactly that target
from the mathematical boundary, preserving all other current witnesses. -/
theorem retire_rep [LinearOrder W] (g : Graph n m W) (P : Dart m→Prop) (t : Table n m)
    (prev : Represents g P t) (v : Site n) :
    Represents g (fun d => P d ∧ head g d≠v) (write t v none) := by
  constructor
  · intro y d got
    by_cases same : y=v
    · simp [read_write,same] at got
    · have old : read t y=some d := by simpa [read_write,same] using got
      obtain ⟨was,hd⟩ := prev.origin _ _ old
      exact ⟨⟨was,by simpa [hd] using same⟩,hd⟩
  · intro d yes
    obtain ⟨a,ha,le⟩ := prev.cheapest d yes.1
    exact ⟨a,by simpa [read_write,yes.2] using ha,le⟩

/-- Tag the original numerical edge weight with its immutable, distinct edge
position. Parallel equal weights receive a strict common order in every pass. -/
def tagged (original : Fin m → Kruskal.Edge (Site n) W) : Graph n m (W ×ₗ Fin m) where
  edge i := ⟨(original i).x,toLex ((original i).cost,i),(original i).y⟩
  unique := by intro i j equal; exact congrArg (fun a => (ofLex a).2) equal

structure Rows (g : Graph n m W) where
  row : Site n→List (Dart m)
  belongs : ∀x d,d∈row x ↔ tail g d=x
  single : ∀x,(row x).Nodup

def allDarts (m : Nat) : List (Dart m) :=
  (List.finRange m).map (fun i => (i,false)) ++ (List.finRange m).map (fun i => (i,true))

private theorem all_mem (d : Dart m) : d∈allDarts m := by
  obtain ⟨i,b⟩ := d; cases b <;> simp [allDarts]

private theorem all_unique (m : Nat) : (allDarts m).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · exact List.Nodup.map (fun _ _ h => congrArg Prod.fst h) (List.nodup_finRange m)
  · exact List.Nodup.map (fun _ _ h => congrArg Prod.fst h) (List.nodup_finRange m)
  · intro x hx y hy equal
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    cases equal

private abbrev Banks (n m : Nat) := Vector (List (Dart m)) n
private def insertRow (g : Graph n m W) (bank : Banks n m) (d : Dart m) : Banks n m :=
  let x := tail g d
  bank.set x.val (d::bank[x.val]'x.isLt) x.isLt

private theorem bank_read (g : Graph n m W) (bank : Banks n m) (d : Dart m) (x : Site n) :
    (insertRow g bank d)[x.val]'x.isLt = if tail g d=x then d::bank[x.val]'x.isLt else bank[x.val]'x.isLt := by
  simp only [insertRow,Vector.getElem_set]
  by_cases equal : tail g d=x
  · simp [equal]
  · have ne : (tail g d).val≠x.val := fun h => equal (Fin.ext h)
    simp [ne,equal]

/-- Build the input incidence arrays with one direct-address prepend per dart.
The adjacency order is the reverse of the local insertion order. -/
private def buildBank (g : Graph n m W) : List (Dart m)→Banks n m
  | [] => Vector.replicate n []
  | d::ds => insertRow g (buildBank g ds) d

private theorem bank_member (g : Graph n m W) (ds : List (Dart m)) (x : Site n) (z : Dart m) :
    z∈(buildBank g ds)[x.val]'x.isLt ↔ z∈ds ∧ tail g z=x := by
  induction ds with
  | nil => simp [buildBank]
  | cons d ds ih =>
    rw [buildBank,bank_read]
    by_cases same : tail g d=x
    · simp only [if_pos same,List.mem_cons,ih]; constructor
      · rintro (rfl | ⟨was,hd⟩); exact ⟨Or.inl rfl,same⟩; exact ⟨Or.inr was,hd⟩
      · rintro ⟨eq | was,hd⟩; exact Or.inl eq; exact Or.inr ⟨was,hd⟩
    · simp only [if_neg same,List.mem_cons,ih]; constructor
      · rintro ⟨was,hd⟩; exact ⟨Or.inr was,hd⟩
      · rintro ⟨rfl | was,hd⟩; contradiction; exact ⟨was,hd⟩

private theorem bank_nodup (g : Graph n m W) (ds : List (Dart m)) (nd : ds.Nodup) (x : Site n) :
    ((buildBank g ds)[x.val]'x.isLt).Nodup := by
  induction ds with
  | nil => simp [buildBank]
  | cons d ds ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    rw [buildBank,bank_read]
    split
    · exact List.nodup_cons.mpr ⟨fun present => absent ((bank_member g ds x d).mp present).1,ih rest⟩
    · exact ih rest

def rowsOn (g : Graph n m W) (darts : List (Dart m))
    (complete : ∀ d, d ∈ darts) (distinct : darts.Nodup) : Rows g :=
  let bank := buildBank g darts
  { row := fun x => bank[x.val]'x.isLt
    belongs := by
      intro x d
      change d ∈ (buildBank g darts)[x.val]'x.isLt ↔ tail g d = x
      rw [bank_member]
      simp [complete]
    single := fun x => bank_nodup g _ distinct x }

theorem rowsOn_order (g : Graph n m W) (darts : List (Dart m))
    (complete : ∀ d, d ∈ darts) (distinct : darts.Nodup) (x : Site n) :
    (rowsOn g darts complete distinct).row x = darts.filter (fun d => decide (tail g d = x)) := by
  show (buildBank g darts)[x.val]'x.isLt = _
  clear complete distinct
  induction darts with
  | nil => simp [buildBank]
  | cons d ds ih =>
    rw [buildBank, bank_read, ih]
    by_cases h : tail g d = x <;> simp [h]

def rows (g : Graph n m W) : Rows g :=
  rowsOn g (allDarts m) all_mem (all_unique m)

def scanned [LinearOrder W] (g : Graph n m W) (A : Rows g) (S : Finset (Site n))
    (t : Table n m) (v : Site n) : Table n m :=
  feed g (write t v none) ((A.row v).filter (fun d => decide (head g d∉insert v S)))

/-- Scan a newly added vertex's actual adjacency list. Stored old handles and
these physical outgoing darts suffice for its entire enlarged cut. -/
theorem scan_correct [LinearOrder W] (g : Graph n m W) (A : Rows g) (S : Finset (Site n))
    (t : Table n m) (accurate : Represents g (eligible g S) t) (v : Site n) :
    Represents g (eligible g (insert v S)) (scanned g A S t v) := by
  apply rep_congr (feed_rep g _ _ (retire_rep g _ t accurate v) _)
  intro d
  simp only [List.mem_filter,A.belongs,decide_eq_true_eq,eligible,Finset.mem_insert,not_or]
  tauto

theorem empty_cut [LinearOrder W] (g : Graph n m W) : Represents g (eligible g ∅) (blank n m) :=
  rep_congr (blank_rep g) (by simp [eligible])

def domain (t : Table n m) : Finset (Site n) := univ.filter (fun y => (read t y).isSome)

theorem domain_mem (t : Table n m) (y : Site n) : y∈domain t ↔ ∃d,read t y=some d := by
  simp [domain,Option.isSome_iff_exists]

/-- The live count can be maintained with a single increment or decrement at
the target slot. No enumeration of the other handles is required. -/
theorem domain_write (t : Table n m) (y : Site n) (o : Option (Dart m)) :
    domain (write t y o) = if o.isSome then insert y (domain t) else (domain t).erase y := by
  ext x
  cases o <;> by_cases eq : x=y <;> simp [domain,read_write,eq]

/-- The specification of a handled minimum extraction. The reference fold uses
only the physical edge-key order and returns a particular input incidence. -/
def least [LinearOrder W] (g : Graph n m W) : List (Dart m)→Option (Dart m)
  | [] => none
  | p::ps => match least g ps with
    | none => some p
    | some v => some (if price g p<price g v then p else v)

private theorem least_spec [LinearOrder W] (g : Graph n m W) (ps : List (Dart m)) :
    (least g ps=none ↔ ps=[]) ∧ ∀ p, least g ps=some p → p∈ps ∧ ∀z∈ps,price g p≤price g z := by
  induction ps with
  | nil => simp [least]
  | cons p ps ih =>
    cases old : least g ps with
    | none => have e := ih.1.mp old; subst ps; simp [least]
    | some q =>
      obtain ⟨inQ,lo⟩ := ih.2 q old
      by_cases cheap : price g p<price g q
      · simp only [least,old,if_pos cheap,Option.some.injEq,reduceCtorEq,List.cons_ne_nil,iff_self,
          true_and,List.mem_cons]
        intro e he; subst e
        exact ⟨Or.inl rfl,fun z h => h.elim (fun eqq => eqq ▸ le_rfl) (fun src => cheap.le.trans (lo z src))⟩
      · simp only [least,old,if_neg cheap,Option.some.injEq,reduceCtorEq,List.cons_ne_nil,iff_self,
          true_and,List.mem_cons]
        intro e he; subst e
        exact ⟨Or.inr inQ,fun z h => h.elim (fun eqq => eqq ▸ le_of_not_gt cheap) (lo z)⟩

def handles (t : Table n m) : List (Dart m) := (List.finRange n).filterMap (read t)

def extract [LinearOrder W] (g : Graph n m W) (t : Table n m) := least g (handles t)

private theorem mem_handles (t : Table n m) (p : Dart m) : p∈handles t ↔ ∃v,read t v=some p := by
  simp [handles,List.mem_filterMap]

/-- An extraction on the maintained array returns a genuine cut incidence and
its key is at most the key of every physical dart on that cut. -/
theorem extract_minimum [LinearOrder W] (g : Graph n m W) (S : Finset (Site n)) (t : Table n m)
    (accurate : Represents g (eligible g S) t) (p : Dart m) (chosen : extract g t=some p) :
    eligible g S p ∧ ∀z,eligible g S z → price g p≤price g z := by
  obtain ⟨inH,lo⟩ := (least_spec g (handles t)).2 p chosen
  obtain ⟨y,hy⟩ := (mem_handles t p).mp inH
  refine ⟨(accurate.origin y p hy).1,?_⟩
  intro z openEdge
  obtain ⟨a,slot,atMost⟩ := accurate.cheapest z openEdge
  exact (lo a ((mem_handles t a).mpr ⟨_,slot⟩)).trans atMost

/-- Every extract is an actual edge in the *same* lexicographic Kruskal forest,
including when its target was scanned in an earlier growth. -/
theorem safe_minimum [LinearOrder W] (g : Graph n m W) (S : Finset (Site n)) (p : Dart m)
    (inside : eligible g S p) (low : ∀d,eligible g S d → price g p≤price g d) :
    g.edge p.1∈Kruskal.forest (input g) := by
  let e := g.edge p.1
  have cross : ¬(e.x∈S ↔ e.y∈S) := by
    obtain ⟨a,b⟩ := inside
    cases orient : p.2 <;> simp only [tail,head,orient,Bool.false_eq_true,if_false,if_true,e] at a b ⊢ <;> tauto
  let side := fun x => decide ((x∈S) ↔ (e.x∈S))
  have yes : side e.x=true := by simp [side]
  have no : side e.y=false := by simp [side,iff_comm,cross]
  apply Kruskal.cheapest_cut _ (in_input _ _) side yes no
  intro f member cuts near
  obtain ⟨i,_,eq⟩ := List.mem_map.mp member; subst f
  have hit : ¬((g.edge i).x∈S ↔ (g.edge i).y∈S) := by
    intro same; apply cuts
    simp [side,same]
  have orient : ∃dir : Bool,eligible g S (i,dir) := by
    by_cases hx : (g.edge i).x∈S
    · exact ⟨false,hx,fun hy => hit ⟨fun _ => hy,fun _ => hx⟩⟩
    · by_cases hy : (g.edge i).y∈S
      · exact ⟨true,hy,hx⟩
      · exact False.elim (hit (by simp [hx,hy]))
  obtain ⟨dir,oriented⟩ := orient
  have bound := low (i,dir) oriented
  have same : i=p.1 := g.unique (le_antisymm near bound)
  exact congrArg g.edge same

theorem safe_extract [LinearOrder W] (g : Graph n m W) (S : Finset (Site n)) (t : Table n m)
    (accurate : Represents g (eligible g S) t) (p : Dart m) (chosen : extract g t=some p) :
    g.edge p.1∈Kruskal.forest (input g) :=
  let h := extract_minimum g S t accurate p chosen
  safe_minimum g S p h.1 h.2

/-- An actual local cut and directed extraction which certify an original ID. -/
def CutWitness [LE W] (g : Graph n m W) (i : Fin m) :=
  ∃S : Finset (Site n), ∃p : Dart m, p.1=i ∧ eligible g S p ∧ ∀d,eligible g S d → price g p≤price g d

/-- The actual stored dart pays the clearing cost of its single target handle. -/
def receipt (t : Table n m) (v : {v // v∈domain t}) : Dart m :=
  (read t v.val).get (Finset.mem_filter.mp v.property).2

private theorem slot_receipt (t : Table n m) (v : {v // v∈domain t}) :
    read t v.val=some (receipt t v) := by
  simp [receipt,Option.some_get]

def payments (t : Table n m) := (domain t).attach.image (receipt t)

def incidences (g : Graph n m W) (S : Finset (Site n)) : Finset (Dart m) :=
  univ.filter (fun d => tail g d∈S)

/-- The witness is the exact outstanding handle's input-edge orientation, not
a factor paid to the last scanned vertex. Distinct targets have distinct
witnesses, all of whose tails were scanned in this growth. -/
theorem clearing [LinearOrder W] (g : Graph n m W) (S : Finset (Site n)) (t : Table n m)
    (accurate : Represents g (eligible g S) t) :
    (payments t).card=(domain t).card ∧ payments t⊆incidences g S := by
  have indiv (v : {v // v∈domain t}) := accurate.origin _ _ (slot_receipt t v)
  constructor
  · rw [payments,Finset.card_image_of_injective _ (by
      intro x y eq
      apply Subtype.ext
      exact (indiv x).2.symm.trans ((congrArg (head g) eq).trans (indiv y).2)),Finset.card_attach]
  · intro d h
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(indiv v).1.1⟩

theorem all_incidences (g : Graph n m W) : (incidences g univ).card=2*m := by
  simp [incidences,Fintype.card_prod,Nat.mul_comm]

private theorem exhausted_cut [LinearOrder W] (g : Graph n m W) (S : Finset (Site n)) (t : Table n m)
    (accurate : Represents g (eligible g S) t) (exhausted : extract g t=none) :
    ∀d,¬eligible g S d := by
  have empty := (least_spec g (handles t)).1.mp exhausted
  intro d crossing
  obtain ⟨v,slot,_⟩ := accurate.cheapest d crossing
  have yes := (mem_handles t v).mpr ⟨_,slot⟩
  simp [empty] at yes

def arc (g : Graph n m W) (ids : List (Fin m)) (x y : Site n) : Prop :=
  ∃p : Dart m, p.1∈ids ∧ tail g p=x ∧ head g p=y

abbrev Walk (g : Graph n m W) (ids : List (Fin m)) := Bottleneck.Path (arc g ids)

theorem widen {g : Graph n m W} {a b : List (Fin m)} (inc : a⊆b) {x y : Site n}
    (w : Walk g a x y) : Walk g b x y := w.mono (fun ⟨d,yes,s,t⟩ => ⟨d,inc yes,s,t⟩)

private theorem traverse {g : Graph n m W} {ids : List (Fin m)} {x : Site n} (d : Dart m)
    (walk : Walk g ids x (tail g d)) : Walk g (d.1::ids) x (head g d) :=
  (widen (List.subset_cons_self _ _) walk).append (.cons ⟨d,List.mem_cons_self,rfl,rfl⟩ (.nil _))

private theorem back {g : Graph n m W} {ids : List (Fin m)} {x y : Site n} (w : Walk g ids x y) :
    Walk g ids y x := by
  apply Kruskal.reverse_path (r := arc g ids) _ w
  rintro u v ⟨⟨i,dir⟩,mem,rfl,rfl⟩
  refine ⟨(i,!dir),mem,?_,?_⟩ <;> cases dir <;> rfl

theorem incidences_union (g : Graph n m W) (a b : Finset (Site n)) :
    incidences g (a∪b)=incidences g a∪incidences g b := by
  ext p; simp [incidences]

theorem disjoint_incidences (g : Graph n m W) (a b : Finset (Site n)) (dis : Disjoint a b) :
    Disjoint (incidences g a) (incidences g b) := by
  apply Finset.disjoint_left.mpr
  intro p left right
  exact Finset.disjoint_left.mp dis (Finset.mem_filter.mp left).2 (Finset.mem_filter.mp right).2

theorem one_row (g : Graph n m W) (A : Rows g) (v : Site n) :
    (A.row v).length=(incidences g {v}).card := by
  rw [←List.toFinset_card_of_nodup (A.single v)]
  apply congrArg Finset.card
  ext p; simp [incidences,A.belongs]

/-- Actual counters along a growth. Every extraction records its live heap size
immediately before it runs; the total scanned word count is physical row length. -/
structure Charges [LE W] (g : Graph n m W) (B : Nat) (S : Finset (Site n)) (ids : List (Fin m)) where
  scans : Nat
  widths : List Nat
  scanned : scans=(incidences g S).card
  visits : widths.length=ids.length
  cap : ∀v∈widths,v≤B
  vertices : List (Site n)
  enumerates : ∀v,v∈vertices ↔ v∈S
  site_count : vertices.length=S.card
  witnessed : ∀i∈ids,CutWitness g i

def recordPull [LE W] (g : Graph n m W) (c : Charges g B S ids) (count : Nat) (v : Fin m) (h : count≤B) (cut : CutWitness g v) :
    Charges g B S (v::ids) :=
  ⟨c.scans,count::c.widths,c.scanned,congrArg (·+1) c.visits,
    by intro z hz; rcases List.mem_cons.mp hz with rfl | old; exact h; exact c.cap z old,
   c.vertices,c.enumerates,c.site_count,by intro z hz; rcases List.mem_cons.mp hz with rfl | before; exact cut; exact c.witnessed z before⟩

def recordScan [LE W] (g : Graph n m W) (A : Rows g) (c : Charges g B S ids) (v : Site n) (fresh : v∉S) :
    Charges g B (insert v S) ids :=
  ⟨(A.row v).length+c.scans,c.widths,by
    have eq : insert v S={v}∪S := by ext i; simp
    rw [eq,incidences_union,Finset.card_union_of_disjoint (disjoint_incidences g _ _ (by simpa using fresh)),
      one_row,c.scanned],c.visits,c.cap,v::c.vertices,by intro x; rw [List.mem_cons,Finset.mem_insert,c.enumerates x],
    by rw [List.length_cons,Finset.card_insert_of_notMem fresh]; exact congrArg (·+1) c.site_count,c.witnessed⟩

inductive Finish (n : Nat) where
  | overflow
  | exhausted
  | attached (v : Site n)
  deriving Repr,DecidableEq

/-- One growth's scanned sites, all extracted physical edge IDs, final handle
array, stopping reason, and their certified relationship to the graph. -/
structure Growth [LinearOrder W] (g : Graph n m W) (prior : Finset (Site n)) (B : Nat) (seed : Site n) where
  members : Finset (Site n)
  kept : List (Fin m)
  final : Table n m
  stop : Finish n
  seed_mem : seed∈members
  separate : Disjoint members prior
  frontier : Represents g (eligible g members) final
  safe : ∀i∈kept,g.edge i∈Kruskal.forest (input g)
  joined : ∀v∈members,Walk g kept seed v
  pulls : kept.length≤members.card
  charges : Charges g B members kept
  reason : match stop with
    | .overflow => B<(domain final).card
    | .exhausted => ∀d,¬eligible g members d
    | .attached v => v∈prior ∧ Walk g kept seed v

/-- A concrete bounded growth. The stop test is performed after scanning the
new row and before any further extract. The last edge into an earlier tree is
recorded, and its target's row is never scanned a second time. -/
def growAux [LinearOrder W] (g : Graph n m W) (A : Rows g) (prior : Finset (Site n))
    (B : Nat) (seed : Site n) (S : Finset (Site n)) (t : Table n m) (ids : List (Fin m))
    (started : seed∈S) (dis : Disjoint S prior) (good : Represents g (eligible g S) t)
    (safe : ∀i∈ids,g.edge i∈Kruskal.forest (input g)) (conn : ∀v∈S,Walk g ids seed v)
    (count : ids.length+1≤S.card) (cost : Charges g B S ids) : Growth g prior B seed :=
  if over : B<(domain t).card then
    ⟨S,ids,t,.overflow,started,dis,good,safe,conn,by omega,cost,over⟩
  else match hx : extract g t with
  | none => ⟨S,ids,t,.exhausted,started,dis,good,safe,conn,by omega,cost,exhausted_cut g S t good hx⟩
  | some p =>
    let z := head g p
    have selected := extract_minimum g S t good p hx
    have isCut := selected.1
    have certificate : CutWitness g p.1 := ⟨S,p,rfl,selected⟩
    have newSafe := safe_extract g S t good p hx
    have safe' : ∀i∈p.1::ids,g.edge i∈Kruskal.forest (input g) := by
      intro i hi; rcases List.mem_cons.mp hi with rfl | h; exact newSafe; exact safe i h
    have oldConn : ∀v∈S,Walk g (p.1::ids) seed v := fun v hv => widen (List.subset_cons_self _ _) (conn v hv)
    have arrived : Walk g (p.1::ids) seed z := traverse p (conn (tail g p) isCut.1)
    if old : z∈prior then
      ⟨S,p.1::ids,t,.attached z,started,dis,good,safe',oldConn,count,recordPull g cost _ p.1 (Nat.le_of_not_gt over) certificate,old,arrived⟩
    else
      have fresh : z∉S := isCut.2
      have sz : (insert z S).card=S.card+1 := Finset.card_insert_of_notMem fresh
      have cap : (insert z S).card≤n := by simpa using (Finset.card_le_univ (insert z S))
      growAux g A prior B seed (insert z S) (scanned g A S t z) (p.1::ids)
        (Finset.mem_insert_of_mem started) (by simpa [Finset.disjoint_insert_left,old] using dis)
        (scan_correct g A S t good z) safe'
        (by intro x mem; rcases Finset.mem_insert.mp mem with rfl | inside; exact arrived; exact oldConn x inside)
        (by simp only [List.length_cons,sz]; omega)
        (recordScan g A (recordPull g cost _ p.1 (Nat.le_of_not_gt over) certificate) z fresh)
termination_by n-S.card
decreasing_by
  have fresh : head g p∉S := (extract_minimum g S t good p hx).1.2
  have cap : (insert (head g p) S).card≤n := by simpa using Finset.card_le_univ (insert (head g p) S)
  rw [Finset.card_insert_of_notMem fresh] at cap ⊢
  omega

def oneGrowth [LinearOrder W] (g : Graph n m W) (A : Rows g) (prior : Finset (Site n))
    (B : Nat) (seed : Site n) (fresh : seed∉prior) : Growth g prior B seed :=
  growAux g A prior B seed {seed} (scanned g A ∅ (blank n m) seed) []
    (by simp) (by simpa using fresh)
    (by simpa using scan_correct g A ∅ (blank n m) (empty_cut g) seed)
    (by simp) (by
      intro v h
      have e : v=seed := Finset.mem_singleton.mp h
      subst v; exact .nil _)
    (by simp) ⟨(A.row seed).length,[],one_row g A seed,rfl,by simp,[seed],by simp,by simp,by simp⟩

/-- The usual cut characterization of connectedness includes a singleton and
the empty universe without any exception in the pass definitions. -/
def Connected (g : Graph n m W) := ∀ S : Finset (Site n), S.Nonempty → S≠univ → ∃d,eligible g S d

private def paint (a : Vector (Site n) n) (r : Site n) : List (Site n) → Vector (Site n) n
  | [] => a
  | v::vs => paint (a.set v.val r v.isLt) r vs

private theorem paint_read (a : Vector (Site n) n) (r : Site n) (sites : List (Site n)) (x : Site n) :
    (paint a r sites)[x.val]'x.isLt=if x∈sites then r else a[x.val]'x.isLt := by
  induction sites generalizing a with
  | nil => simp [paint]
  | cons v vs ih =>
    rw [paint,ih,Vector.getElem_set]
    by_cases same : v=x
    · subst v; simp
    · have ne : v.val≠x.val := fun h => same (Fin.ext h)
      by_cases mem : x∈vs <;> simp [same,Ne.symm same,ne,mem]

structure Labels (g : Graph n m W) (S roots : Finset (Site n)) (es : List (Fin m)) where
  map : Vector (Site n) n
  connected : ∀x∈S,map[x.val]'x.isLt∈roots ∧ Walk g es x (map[x.val]'x.isLt)
  fixed : ∀r∈roots,map[r.val]'r.isLt=r

structure PassState [LinearOrder W] (g : Graph n m W) (B : Nat) where
  seen : Finset (Site n)
  roots : Finset (Site n)
  edges : List (Fin m)
  widths : List Nat
  scans : Nat
  clears : Nat
  roots_inside : roots⊆seen
  safe : ∀i∈edges,g.edge i∈Kruskal.forest (input g)
  covers : ∀v∈seen,∃r∈roots,Walk g edges v r
  read_count : scans=(incidences g seen).card
  clear_bound : clears≤scans
  extract_count : widths.length=edges.length
  extract_bound : edges.length≤seen.card
  at_extract : ∀w∈widths,w≤B
  root_credit : (roots.card-1)*B≤scans
  witnessed : ∀i∈edges,CutWitness g i
  labels : Labels g seen roots edges
  unrestricted : n≤B → roots.card≤1

def start [LinearOrder W] (g : Graph n m W) (B : Nat) : PassState g B :=
  ⟨∅,∅,[],[],0,0,by simp,by simp,by simp,by simp [incidences],by simp,by simp,by simp,by simp,by simp,by simp,⟨Vector.ofFn id,by simp,by simp⟩,by simp⟩

private def nextRoots (r : Finset (Site n)) (s : Site n) : Finish n→Finset (Site n)
  | .attached _ => r
  | .overflow => insert s r
  | .exhausted => insert s r

private theorem old_roots (r : Finset (Site n)) (s : Site n) (f : Finish n) : r⊆nextRoots r s f := by
  cases f <;> simp [nextRoots]

/-- Every vertex in a completed growth receives one representative-vector write;
previously scanned vertices keep their original root, including the attachment
point. Its input IDs are explicitly recorded by the scanning loop. -/
private def nextLabels [LinearOrder W] (g : Graph n m W) (c : PassState g B) (seed : Site n)
    (batch : Growth g c.seen B seed) :
    Labels g (batch.members∪c.seen) (nextRoots c.roots seed batch.stop) (batch.kept++c.edges) := by
  let name := match batch.stop with
    | .attached v => c.labels.map[v.val]'v.isLt
    | _ => seed
  have newName : name∈nextRoots c.roots seed batch.stop ∧ Walk g (batch.kept++c.edges) seed name := by
    have why := batch.reason
    cases f : batch.stop with
    | overflow => exact ⟨by simp [name,f,nextRoots],by simp [name,f]; exact .nil _⟩
    | exhausted => exact ⟨by simp [name,f,nextRoots],by simp [name,f]; exact .nil _⟩
    | attached v =>
      rw [f] at why
      have old := c.labels.connected v why.1
      exact ⟨by simpa [name,f,nextRoots] using old.1,by simpa [name,f] using
        (widen (List.subset_append_left _ _) why.2).append (widen (List.subset_append_right _ _) old.2)⟩
  let names := paint c.labels.map name batch.charges.vertices
  have view (x : Site n) : names[x.val]'x.isLt = if x∈batch.members then name else c.labels.map[x.val]'x.isLt := by
    rw [show names=paint _ _ _ from rfl,paint_read]
    by_cases inside : x∈batch.members
    · rw [if_pos ((batch.charges.enumerates x).mpr inside),if_pos inside]
    · rw [if_neg (fun h => inside ((batch.charges.enumerates x).mp h)),if_neg inside]
  refine ⟨names,?_,?_⟩
  · intro x yes
    rcases Finset.mem_union.mp yes with recent | previous
    · rw [view,if_pos recent]
      exact ⟨newName.1,(widen (List.subset_append_left _ _) (back (batch.joined x recent))).append newName.2⟩
    · have before := c.labels.connected x previous
      have no : x∉batch.members := fun h => Finset.disjoint_left.mp batch.separate h previous
      rw [view,if_neg no]
      exact ⟨old_roots _ _ _ before.1,widen (List.subset_append_right _ _) before.2⟩
  · intro r hr
    have stable (old : r∈c.roots) : names[r.val]'r.isLt=r := by
      have notNew : r∉batch.members := fun h => Finset.disjoint_left.mp batch.separate h (c.roots_inside old)
      rw [view,if_neg notNew]; exact c.labels.fixed r old
    cases stopped : batch.stop with
    | attached v => exact stable (by simpa [stopped,nextRoots] using hr)
    | overflow | exhausted =>
      simp [stopped,nextRoots] at hr
      rcases hr with rfl | old
      · rw [view,if_pos batch.seed_mem]; simp [name,stopped]
      · exact stable old

private theorem credit_step [LinearOrder W] (g : Graph n m W) (connected : Connected g)
    (c : PassState g B) (batch : Growth g c.seen B seed) :
    ((nextRoots c.roots seed batch.stop).card-1)*B≤batch.charges.scans+c.scans := by
  have own : seed∉c.seen := Finset.disjoint_left.mp batch.separate batch.seed_mem
  have new : seed∉c.roots := fun h => own (c.roots_inside h)
  have stop := batch.reason
  cases ty : batch.stop with
  | attached v =>
    simp only [ty] at stop
    simpa [nextRoots] using Nat.le_trans c.root_credit (Nat.le_add_left c.scans batch.charges.scans)
  | overflow =>
    rw [ty] at stop
    have clear := clearing g batch.members batch.final batch.frontier
    have pay := Finset.card_le_card clear.2
    rw [clear.1,←batch.charges.scanned] at pay
    have bank := c.root_credit
    simp only [nextRoots,Finset.card_insert_of_notMem new,Nat.add_sub_cancel]
    rw [Nat.sub_one_mul] at bank
    omega
  | exhausted =>
    rw [ty] at stop
    have all : batch.members=univ := by
      by_contra missing
      obtain ⟨d,h⟩ := connected batch.members ⟨seed,batch.seed_mem⟩ missing
      exact stop d h
    have none : c.roots=∅ := Finset.eq_empty_of_forall_notMem (fun r hr =>
      Finset.disjoint_left.mp batch.separate (all ▸ Finset.mem_univ r) (c.roots_inside hr))
    simp [nextRoots,none]

/-- Appending an independently grown tree adds a representative. A tree that
hits a prior vertex instead takes that vertex's existing representative by a
walk of retained original edge IDs. -/
def extend [LinearOrder W] (g : Graph n m W) (connected : Connected g) (c : PassState g B)
    (seed : Site n) (batch : Growth g c.seen B seed) : PassState g B := by
  let seen := batch.members∪c.seen
  let roots := nextRoots c.roots seed batch.stop
  let edges := batch.kept++c.edges
  have old : ∀x∈c.seen,∃r∈roots,Walk g edges x r := by
    intro x hx
    obtain ⟨r,mem,walk⟩ := c.covers x hx
    exact ⟨r,old_roots _ _ _ mem,widen (List.subset_append_right _ _) walk⟩
  have group : ∃r∈roots,Walk g edges seed r := by
    have reason := batch.reason
    cases ty : batch.stop with
    | overflow => exact ⟨seed,by simp [roots,ty,nextRoots],.nil _⟩
    | exhausted => exact ⟨seed,by simp [roots,ty,nextRoots],.nil _⟩
    | attached v =>
      rw [ty] at reason
      obtain ⟨r,mem,way⟩ := old v reason.1
      exact ⟨r,mem,(widen (List.subset_append_left _ _) reason.2).append way⟩
  have clear := clearing g batch.members batch.final batch.frontier
  have fee := Finset.card_le_card clear.2
  rw [clear.1,←batch.charges.scanned] at fee
  refine ⟨seen,roots,edges,batch.charges.widths++c.widths,batch.charges.scans+c.scans,
    (domain batch.final).card+c.clears,?_,?_,?_,?_,Nat.add_le_add fee c.clear_bound,?_,?_,?_,
    credit_step g connected c batch,?_,nextLabels g c seed batch,?_⟩
  · intro r hr
    cases ty : batch.stop <;> simp [roots,ty,nextRoots] at hr
    all_goals first | exact Finset.mem_union_right _ (c.roots_inside hr) | skip
    all_goals rcases hr with rfl | hr; exact Finset.mem_union_left _ batch.seed_mem; exact Finset.mem_union_right _ (c.roots_inside hr)
  · intro i hi
    exact (List.mem_append.mp hi).elim (batch.safe i) (c.safe i)
  · intro x hx
    rcases Finset.mem_union.mp hx with new | before
    · obtain ⟨r,mem,way⟩ := group
      exact ⟨r,mem,(widen (List.subset_append_left _ _) (back (batch.joined x new))).append way⟩
    · exact old x before
  · rw [batch.charges.scanned,c.read_count,incidences_union,Finset.card_union_of_disjoint (disjoint_incidences g _ _ batch.separate)]
  · change (batch.charges.widths++c.widths).length=(batch.kept++c.edges).length
    simp only [List.length_append]; exact congrArg₂ (·+·) batch.charges.visits c.extract_count
  · change (batch.kept++c.edges).length≤(batch.members∪c.seen).card
    rw [List.length_append,Finset.card_union_of_disjoint batch.separate]
    exact Nat.add_le_add batch.pulls c.extract_bound
  · intro w yes; exact (List.mem_append.mp yes).elim (batch.charges.cap w) (c.at_extract w)
  · intro i hi; exact (List.mem_append.mp hi).elim (batch.charges.witnessed i) (c.witnessed i)

  · intro fullCap
    have why := batch.reason
    cases stopping : batch.stop with
    | attached v => simpa [roots,stopping,nextRoots] using c.unrestricted fullCap
    | overflow =>
      rw [stopping] at why
      have cap : (domain batch.final).card≤n := by simpa using Finset.card_le_univ (domain batch.final)
      omega
    | exhausted =>
      rw [stopping] at why
      have all : batch.members=univ := by
        by_contra missing
        obtain ⟨d,good⟩ := connected _ ⟨seed,batch.seed_mem⟩ missing
        exact why d good
      have none : c.roots=∅ := Finset.eq_empty_of_forall_notMem (fun r hr =>
        Finset.disjoint_left.mp batch.separate (all ▸ Finset.mem_univ r) (c.roots_inside hr))
      simp [roots,stopping,nextRoots,none]

/-- Scan a seed permutation once, skipping earlier scanned seeds. -/
def growPass [LinearOrder W] (g : Graph n m W) (conn : Connected g) (A : Rows g) (B : Nat) :
    List (Site n)→PassState g B→PassState g B
  | [],s => s
  | v::vs,s => if already : v∈s.seen then growPass g conn A B vs s
    else growPass g conn A B vs (extend g conn s v (oneGrowth g A s.seen B v already))

private theorem pass_reaches [LinearOrder W] (g : Graph n m W) (conn : Connected g) (A : Rows g)
    (B : Nat) (vs : List (Site n)) (s : PassState g B) (v : Site n) (present : v∈s.seen ∨ v∈vs) :
    v∈(growPass g conn A B vs s).seen := by
  induction vs generalizing s with
  | nil => simpa [growPass] using present
  | cons x xs ih =>
    rw [growPass]
    split
    · rename_i hx
      apply ih; rcases present with h | newer; exact Or.inl h
      rcases List.mem_cons.mp newer with rfl | h; exact Or.inl hx; exact Or.inr h
    · rename_i hx
      apply ih
      change v∈(oneGrowth g A s.seen B x hx).members∪s.seen ∨ _
      rcases present with h | newer; exact Or.inl (Finset.mem_union_right _ h)
      rcases List.mem_cons.mp newer with rfl | h
      · exact Or.inl (Finset.mem_union_left _ (oneGrowth g A s.seen B v hx).seed_mem)
      · exact Or.inr h

def pass [LinearOrder W] (g : Graph n m W) (conn : Connected g) (B : Nat) :=
  growPass g conn (rows g) B (List.finRange n) (start g B)

theorem pass_full [LinearOrder W] (g : Graph n m W) (conn : Connected g) (B : Nat) :
    (pass g conn B).seen=univ := Finset.eq_univ_iff_forall.mpr (fun v =>
      pass_reaches g conn (rows g) B (List.finRange n) (start g B) v (Or.inr (by simp)))

open UndirectedSSSP.Accounting (bits)

/-- One unit for each seed test, row incidence, or cleared handle, plus the
logarithmic delete-min allowance at each extraction's *actual* live size.
A standard handled heap realizes these primitive charges. The reference
`extract` fold above defines the ordered answer, not that heap realization. -/
def cost [LinearOrder W] {g : Graph n m W} (s : PassState g B) :=
  n+s.scans+s.clears+(s.widths.map (fun w => bits (2+w))).sum

private theorem width_sum (xs : List Nat) (B : Nat) (all : ∀w∈xs,w≤B) :
    (xs.map (fun w => bits (2+w))).sum≤xs.length*bits (2+B) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := all x (by simp)
    have v : bits (2+x)≤bits (2+B) := UndirectedSSSP.LocalCosts.bits_mono (by omega)
    have rest := ih (fun y hy => all y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

/-- Physical one-pass bounds. `B=0` still has the scan, clearing and extraction
bounds; the quotient-size guarantee uses a positive threshold. -/
theorem pass_bounds [LinearOrder W] (g : Graph n m W) (conn : Connected g) (B : Nat) :
    let s := pass g conn B
    s.scans=2*m ∧ s.clears≤2*m ∧ s.edges.length≤n ∧
    cost s≤4*m+n*(1+bits (2+B)) ∧ (0<B → s.roots.card≤1+2*m/B) ∧
    (n≤B → s.roots.card≤1) ∧ ∀x,∃r∈s.roots,Walk g s.edges x r := by
  let s := pass g conn B
  have full : s.seen=univ := pass_full _ _ _
  have scans := s.read_count
  rw [full,all_incidences] at scans
  have clear := s.clear_bound
  have sizes := s.extract_bound
  rw [full] at sizes
  simp only [Finset.card_univ,Fintype.card_fin] at sizes
  have w := width_sum s.widths B s.at_extract
  rw [s.extract_count] at w
  have mul := Nat.mul_le_mul_right (bits (2+B)) sizes
  have credit := s.root_credit
  rw [scans] at credit
  refine ⟨scans,by change s.clears≤2*m; omega,sizes,?_,?_,s.unrestricted,?_⟩
  · change n+s.scans+s.clears+(s.widths.map (fun w => bits (2+w))).sum≤_
    rw [Nat.mul_add,Nat.mul_one]; omega
  · intro pos; change s.roots.card≤1+2*m/B; have atMost := (Nat.le_div_iff_mul_le pos).mpr credit; omega
  · intro x; exact s.covers x (full ▸ Finset.mem_univ x)

/-- Retain all original edge IDs during contraction. Old internal edges become
loops, making a parallel-edge or loop preprocessing rule unnecessary here. -/
def quotient (g : Graph n m W) (owner : Site n → Site k) : Graph k m W where
  edge i := ⟨owner (g.edge i).x,(g.edge i).cost,owner (g.edge i).y⟩
  unique := g.unique

private theorem ends_quotient (g : Graph n m W) (f : Site n→Site k) (d : Dart m) :
    tail (quotient g f) d=f (tail g d) ∧ head (quotient g f) d=f (head g d) := by
  cases dir : d.2 <;> simp [tail,head,quotient,dir]

def preimage (f : Site n→Site k) (S : Finset (Site k)) : Finset (Site n) :=
  univ.filter (fun x => f x∈S)

private theorem crosses_quotient (g : Graph n m W) (f : Site n→Site k) (S : Finset (Site k)) (d : Dart m) :
    eligible (quotient g f) S d ↔ eligible g (preimage f S) d := by
  obtain ⟨a,b⟩ := ends_quotient g f d
  simp [eligible,preimage,a,b]

theorem lift_cut [LinearOrder W] (g : Graph n m W) (owner : Site n→Site k) {i : Fin m}
    (h : CutWitness (quotient g owner) i) : CutWitness g i := by
  obtain ⟨S,p,eq,actual,low⟩ := h
  exact ⟨preimage owner S,p,eq,(crosses_quotient g owner S p).mp actual,
    fun z hz => low z ((crosses_quotient g owner S z).mpr hz)⟩

theorem connected_quotient (g : Graph n m W) (conn : Connected g) (f : Site n→Site k)
    (onto : Function.Surjective f) : Connected (quotient g f) := by
  intro S nonempty proper
  obtain ⟨r,hr⟩ := nonempty
  obtain ⟨v,hv⟩ := onto r
  have some : (preimage f S).Nonempty := ⟨v,by simp [preimage,hv,hr]⟩
  have notAll : preimage f S≠univ := by
    intro full
    apply proper
    apply Finset.eq_univ_iff_forall.mpr
    intro y; obtain ⟨x,hx⟩ := onto y
    have here : x∈preimage f S := full ▸ Finset.mem_univ x
    simpa [preimage,hx] using here
  obtain ⟨d,edge⟩ := conn _ some notAll
  exact ⟨d,(crosses_quotient g f S d).mpr edge⟩

private def roster (r : Finset (Site n)) := (List.finRange n).filter (fun x => decide (x∈r))

private theorem roster_mem (r : Finset (Site n)) (x : Site n) : x∈roster r ↔ x∈r := by simp [roster]
private theorem roster_unique (r : Finset (Site n)) : (roster r).Nodup := (List.nodup_finRange n).filter _
private theorem roster_size (r : Finset (Site n)) : (roster r).length=r.card := by
  rw [←List.toFinset_card_of_nodup (roster_unique r)]
  apply congrArg Finset.card
  ext x; simp [roster]

/-- Precompute dense quotient addresses in a single pass over the root IDs. -/
private def numberRoots (a : Vector Nat n) (first : Nat) : List (Site n)→Vector Nat n
  | [] => a
  | x::xs => numberRoots (a.set x.val first x.isLt) (first+1) xs

private theorem numbered (a : Vector Nat n) (first : Nat) (xs : List (Site n)) (nd : xs.Nodup) (x : Site n) :
    (numberRoots a first xs)[x.val]'x.isLt = if x∈xs then first+xs.idxOf x else a[x.val]'x.isLt := by
  induction xs generalizing a first with
  | nil => simp [numberRoots]
  | cons z zs ih =>
    obtain ⟨fresh,unq⟩ := List.nodup_cons.mp nd
    rw [numberRoots,ih _ _ unq,Vector.getElem_set]
    by_cases eq : z=x
    · subst z; simp [fresh]
    · have neq : z.val≠x.val := fun h => eq (Fin.ext h)
      rw [List.idxOf_cons_ne zs eq]
      by_cases member : x∈zs <;> simp [neq,Ne.symm eq,member,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- The two direction maps are direct lookups of discrete vertex IDs. The
reverse direction is a right inverse and the original retained edges physically
connect each site to its contracted representative. -/
structure Contraction (g : Graph n m W) (k : Nat) (ids : List (Fin m)) where
  owner : Site n→Site k
  rep : Site k→Site n
  inverse : ∀j,owner (rep j)=j
  path : ∀x,Walk g ids x (rep (owner x))

def compress [LinearOrder W] (g : Graph n m W) (B : Nat) (s : PassState g B) (full : s.seen=univ) :
    Contraction g s.roots.card s.edges := by
  let rs := roster s.roots
  have length : rs.length=s.roots.card := roster_size _
  let addresses := numberRoots (Vector.replicate n 0) 0 rs
  let reverse : Vector (Site n) s.roots.card := ⟨rs.toArray,by simpa using length⟩
  let back := fun j : Fin s.roots.card => reverse[j.val]'j.isLt
  have inverseRead (j : Fin s.roots.card) : back j=rs[j.val]'(by rw [length]; exact j.isLt) := by simp [back,reverse]
  have rank (r : Site n) (present : r∈rs) : addresses[r.val]'r.isLt=rs.idxOf r := by
    unfold addresses
    rw [numbered _ _ _ (roster_unique s.roots),if_pos present,Nat.zero_add]
  have label_mem (x : Site n) : s.labels.map[x.val]'x.isLt∈rs := (roster_mem _ _).mpr
    (s.labels.connected x (full ▸ Finset.mem_univ x)).1
  let address (x : Site n) : Fin s.roots.card :=
    ⟨addresses[(s.labels.map[x.val]'x.isLt).val]'(s.labels.map[x.val]'x.isLt).isLt,by
      rw [rank _ (label_mem x),←length]; exact List.idxOf_lt_length_iff.mpr (label_mem x)⟩
  have val (x : Site n) : (address x).val=rs.idxOf (s.labels.map[x.val]'x.isLt) := rank _ (label_mem x)
  refine ⟨address,back,?_,?_⟩
  · intro j
    have here : back j∈rs := by rw [inverseRead]; exact List.getElem_mem _
    have fixed := s.labels.fixed (back j) ((roster_mem s.roots _).mp here)
    apply Fin.ext
    rw [val,fixed,inverseRead]
    exact List.Nodup.idxOf_getElem (roster_unique s.roots) j.val _
  · intro x
    have eq : back (address x)=s.labels.map[x.val]'x.isLt := by
      rw [inverseRead]
      simp only [val,List.getElem_idxOf]
    rw [eq]
    exact (s.labels.connected x (full ▸ Finset.mem_univ x)).2

/-- Lift a walk through a constructed quotient using the old growth's retained
original-ID arms at the endpoints of every crossing edge. -/
theorem lift_walk (g : Graph n m W) {k : Nat} {old next : List (Fin m)}
    (C : Contraction g k old) {a b : Site k} (w : Walk (quotient g C.owner) next a b) :
    Walk g (next++old) (C.rep a) (C.rep b) := by
  induction w with
  | nil => exact .nil _
  | @cons x y z edge _ ih =>
    obtain ⟨p,used,rfl,rfl⟩ := edge
    obtain ⟨tailLift,headLift⟩ := ends_quotient g C.owner p
    rw [tailLift]
    rw [headLift] at ih
    have go := widen (List.subset_append_right next old) (back (C.path (tail g p)))
    have cross : Walk g (next++old) (tail g p) (head g p) :=
      .cons ⟨p,List.mem_append_left _ used,rfl,rfl⟩ (.nil _)
    have join := widen (List.subset_append_right next old) (C.path (head g p))
    exact ((go.append cross).append join).append ih

structure Machine [LinearOrder W] (g : Graph n m W) where
  count : Nat
  kept : List (Fin m)
  contract : Contraction g count kept
  witnessed : ∀i∈kept,CutWitness g i
  work : Nat

def initial [LinearOrder W] (g : Graph n m W) : Machine g :=
  ⟨n,[],⟨id,id,fun _ => rfl,fun _ => .nil _⟩,by simp,0⟩

def next [LinearOrder W] (g : Graph n m W) (conn : Connected g) (s : Machine g) (B : Nat) : Machine g := by
  let h := quotient g s.contract.owner
  have connected : Connected h := connected_quotient g conn _ (fun j => ⟨_,s.contract.inverse j⟩)
  let run := pass h connected B
  let c := compress h B run (pass_full h connected B)
  let ids := run.edges++s.kept
  refine ⟨run.roots.card,ids,⟨c.owner ∘ s.contract.owner,s.contract.rep ∘ c.rep,?_,?_⟩,?_,s.work+cost run⟩
  · intro j; simp only [Function.comp_apply,s.contract.inverse,c.inverse]
  · intro x
    exact (widen (List.subset_append_right run.edges s.kept) (s.contract.path x)).append
      (lift_walk g s.contract (c.path (s.contract.owner x)))
  · intro i hi
    rcases List.mem_append.mp hi with new | old
    · exact lift_cut g _ (run.witnessed i new)
    · exact s.witnessed i old

theorem next_bounds [LinearOrder W] (g : Graph n m W) (conn : Connected g) (s : Machine g) (B : Nat) :
    let result := next g conn s B
    result.count≤s.count ∧ (0<B → result.count≤1+2*m/B) ∧ (s.count≤B → result.count≤1) ∧
    result.work≤s.work+4*m+s.count*(1+bits (2+B)) := by
  let h := quotient g s.contract.owner
  have connected : Connected h := connected_quotient g conn _ (fun j => ⟨_,s.contract.inverse j⟩)
  let run := pass h connected B
  obtain ⟨_,_,_,work,small,one,_⟩ := pass_bounds h connected B
  change cost run≤_ at work
  change run.roots.card≤s.count ∧ (0<B → run.roots.card≤1+2*m/B) ∧
    (s.count≤B → run.roots.card≤1) ∧ s.work+cost run≤_
  exact ⟨by simpa using Finset.card_le_univ run.roots,small,one,by omega⟩

open UndirectedSSSP.Accounting (iterBits T L)

def four [LinearOrder W] (g : Graph n m W) (conn : Connected g) :=
  let a := next g conn (initial g) (T n)
  let b := next g conn a (iterBits 2 n)
  let c := next g conn b (iterBits 1 n)
  next g conn c n

private theorem bits_shift (n : Nat) : bits (2+n)≤bits n+2 := by
  have lt : n<2^bits n := Nat.lt_log2_self
  have greater : 0<2^bits n := Nat.pow_pos (by decide)
  have top : 2+n<2^(bits n+2) := by simp only [Nat.pow_succ]; omega
  exact (Nat.log2_lt (by omega : 2+n≠0)).2 top

private theorem later_charge (n m q B level : Nat) (positive : 0<B) (qbound : q≤1+2*m/B)
    (scale : 1+bits (2+level)≤B+3) (size : B≤3*n) :
    4*m+q*(1+bits (2+level))≤12*m+12*n := by
  have unit : 1+bits (2+level)≤4*B := by omega
  have mq := Nat.mul_le_mul_right B qbound
  rw [Nat.add_mul,Nat.one_mul] at mq
  have floor := Nat.div_mul_le_self (2*m) B
  have prod := Nat.mul_le_mul_left q unit
  rw [Nat.mul_left_comm q 4] at prod
  omega

/-- All four actual quotient passes, including the unrestricted last pass,
produce a spanning set of original IDs. Every selected edge is cut-safe in
the initial graph's fixed Kruskal forest. The total is an explicit amortized
handled-heap primitive budget, keeping its meanings from `cost`. -/
theorem four_passes [LinearOrder W] (g : Graph n m W) (conn : Connected g) (nonempty : 0<n) :
    let result := four g conn
    (∀i∈result.kept,g.edge i∈Kruskal.forest (input g)) ∧
    (∀x y : Site n,Walk g result.kept x y) ∧ result.work≤40*(m+n*L n) := by
  let a := next g conn (initial g) (T n)
  let b := next g conn a (iterBits 2 n)
  let c := next g conn b (iterBits 1 n)
  let f := next g conn c n
  have A := next_bounds g conn (initial g) (T n)
  have B := next_bounds g conn a (iterBits 2 n)
  have C := next_bounds g conn b (iterBits 1 n)
  have F := next_bounds g conn c n
  change a.count≤n ∧ (0<T n → a.count≤1+2*m/T n) ∧ _ ∧ a.work≤0+4*m+n*(1+bits (2+T n)) at A
  change b.count≤a.count ∧ (0<iterBits 2 n → b.count≤1+2*m/iterBits 2 n) ∧ _ ∧
    b.work≤a.work+4*m+a.count*(1+bits (2+iterBits 2 n)) at B
  change c.count≤b.count ∧ (0<iterBits 1 n → c.count≤1+2*m/iterBits 1 n) ∧ _ ∧
    c.work≤b.work+4*m+b.count*(1+bits (2+iterBits 1 n)) at C
  change f.count≤c.count ∧ _ ∧ (c.count≤n → f.count≤1) ∧ f.work≤c.work+4*m+c.count*(1+bits (2+n)) at F
  have one := F.2.2.1 (C.1.trans (B.1.trans A.1))
  change (∀i∈f.kept,_) ∧ (∀x y : Site n,Walk g f.kept x y) ∧ _
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨S,p,rfl,openCut,leastEdge⟩ := f.witnessed i hi
    exact safe_minimum g S p openCut leastEdge
  · intro x y
    have xx := f.contract.owner x |>.isLt
    have yy := f.contract.owner y |>.isLt
    have eq : f.contract.owner x=f.contract.owner y := Fin.ext (by omega)
    have go := f.contract.path x; rw [eq] at go
    exact go.append (back (f.contract.path y))
  · have below (i : Nat) : iterBits i n≤3*n := by have h := UndirectedSSSP.Accounting.iter_le i n; omega
    have pos (i : Nat) := UndirectedSSSP.Accounting.iter_pos i n
    have S2 := bits_shift (iterBits 2 n)
    have S1 := bits_shift (iterBits 1 n)
    have W2 := later_charge n m a.count (T n) (iterBits 2 n) (pos 3) (A.2.1 (pos 3))
      (by change 1+bits (2+iterBits 2 n)≤bits (iterBits 2 n)+3; omega) (below 3)
    have W3 := later_charge n m b.count (iterBits 2 n) (iterBits 1 n) (pos 2) (B.2.1 (pos 2))
      (by change 1+bits (2+iterBits 1 n)≤bits (iterBits 1 n)+3; omega) (below 2)
    have W4 := later_charge n m c.count (iterBits 1 n) n (pos 1) (C.2.1 (pos 1))
      (by change 1+bits (2+n)≤bits (n+2)+3; rw [Nat.add_comm n 2]; omega) (below 1)
    have shift := bits_shift (T n)
    change bits (2+T n)≤L n+2 at shift
    have q := Nat.mul_le_mul_left n (show 1+bits (2+T n)≤L n+3 by omega)
    rw [Nat.mul_add n (L n) 3] at q
    have nL : n≤n*L n := by
      change n ≤ n * iterBits 4 n
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (pos 4)
    have hA := A.2.2.2; have hB := B.2.2.2; have hC := C.2.2.2; have hF := F.2.2.2
    change f.work≤40*(m+n*L n)
    omega

end UndirectedSSSP.TruncatedPrim
