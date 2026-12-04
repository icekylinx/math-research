import NativeTwoPass
import AutomaticMarkedMST

/-! Linear postorder/preorder bottleneck propagation on a true local block
tree. The min/max passes keep the actual vertices and retained dart IDs.
Any strict or inclusive cutoff selects exactly the destinations reachable
from an admitted seed using admitted tree edges. -/
namespace UndirectedSSSP.NativeTreeGates

open MSTTreeBuilder (Named)
open TruncatedPrim (Dart)
variable {n m : Nat} {D : Type*} [LinearOrder D]

inductive Port : Named n m → Type
  | vertex (v : Fin n) : Port (.vertex v)
  | left {l r : Named n m} {d : Dart m} (x : Port l) : Port (.join l d r)
  | right {l r : Named n m} {d : Dart m} (x : Port r) : Port (.join l d r)

def Port.site : {t : Named n m} → Port t → Fin n
  | _,.vertex v => v
  | _,.left x => x.site
  | _,.right y => y.site

inductive Cache (D : Type*) : Named n m → Type _
  | vertex (v : Fin n) (score : D) : Cache D (.vertex v)
  | join {l r : Named n m} (left : Cache D l) (id : Dart m) (weight : D) (right : Cache D r) (score : D) :
      Cache D (.join l id r)

def Cache.best : {t : Named n m} → Cache D t → D
  | _,.vertex _ s => s
  | _,.join _ _ _ _ s => s

def prepare (prices : Fin m → D) (seeds : Fin n → D) : (t : Named n m) → Cache D t
  | .vertex v => .vertex v (seeds v)
  | .join l id r =>
    let a := prepare prices seeds l
    let b := prepare prices seeds r
    let w := prices id.1
    .join a id w b (min a.best (max w b.best))

/-- The incoming value is an additional gate at the actual root of this
subtree. Each child gets the best outside offer at its own root. -/
def value : {t : Named n m} → Cache D t → D → Port t → D
  | _,.vertex _ s,extra,.vertex _ => min extra s
  | _,.join a _ w b _,extra,.left x => value a (min extra (max w b.best)) x
  | _,.join a _ w b _,extra,.right y => value b (max w (min extra a.best)) y

def rootPath (prices : Fin m → D) (allow : D → Prop) : {t : Named n m} → Port t → Prop
  | _,.vertex _ => True
  | _,.left x => rootPath prices allow x
  | .join _ d _,.right y => allow (prices d.1) ∧ rootPath prices allow y

def between (prices : Fin m → D) (allow : D → Prop) : {t : Named n m} → Port t → Port t → Prop
  | _,.vertex _,.vertex _ => True
  | _,.left x,.left y => between prices allow x y
  | _,.right x,.right y => between prices allow x y
  | .join _ d _,.left x,.right y => rootPath prices allow x ∧ allow (prices d.1) ∧ rootPath prices allow y
  | .join _ d _,.right x,.left y => rootPath prices allow x ∧ allow (prices d.1) ∧ rootPath prices allow y

variable (prices : Fin m → D) (seeds : Fin n → D) (allow : D → Prop)
variable (down : ∀ {x y}, x≤y → allow y → allow x)

include down in
private theorem minOk (a b : D) : allow (min a b) ↔ allow a ∨ allow b := by
  constructor
  · intro h
    rcases le_total a b with l|r
    · exact .inl (min_eq_left l ▸ h)
    · exact .inr (min_eq_right r ▸ h)
  · exact fun h => h.elim (down (min_le_left ..)) (down (min_le_right ..))

include down in
private theorem maxOk (a b : D) : allow (max a b) ↔ allow a ∧ allow b := by
  constructor
  · exact fun h => ⟨down (le_max_left ..) h,down (le_max_right ..) h⟩
  · intro h
    rcases le_total a b with l|r
    · exact (max_eq_right l).symm ▸ h.2
    · exact (max_eq_left r).symm ▸ h.1

def RootSeed (t : Named n m) := ∃ x : Port t, allow (seeds x.site) ∧ rootPath prices allow x
def CanEnter {t : Named n m} (y : Port t) := ∃ x : Port t, allow (seeds x.site) ∧ between prices allow x y

omit [LinearOrder D] in
private theorem seed_fork (l : Named n m) (d : Dart m) (r : Named n m) :
    RootSeed prices seeds allow (.join l d r) ↔
    RootSeed prices seeds allow l ∨ (allow (prices d.1) ∧ RootSeed prices seeds allow r) := by
  constructor
  · rintro ⟨z,h,ok⟩
    cases z with
    | left x => exact .inl ⟨x,h,ok⟩
    | right x => exact .inr ⟨ok.1,x,h,ok.2⟩
  · rintro (⟨x,h,ok⟩|⟨w,x,h,ok⟩)
    · exact ⟨.left x,h,ok⟩
    · exact ⟨.right x,h,w,ok⟩

include down in
theorem best_exact (t : Named n m) : allow ((prepare prices seeds t).best) ↔ RootSeed prices seeds allow t := by
  induction t with
  | vertex v =>
    constructor
    · exact fun h => ⟨.vertex v,h,trivial⟩
    · rintro ⟨x,h,_⟩; cases x; exact h
  | join l d r il ir =>
    change allow (min (prepare prices seeds l).best (max (prices d.1) (prepare prices seeds r).best)) ↔ _
    rw [minOk allow down,maxOk allow down,il,ir,seed_fork]

omit [LinearOrder D] in
private theorem left_enter {l r : Named n m} (d : Dart m) (y : Port l) :
    CanEnter prices seeds allow (Port.left (r:=r) (d:=d) y) ↔ CanEnter prices seeds allow y ∨
      RootSeed prices seeds allow r ∧ allow (prices d.1) ∧ rootPath prices allow y := by
  constructor
  · rintro ⟨z,h,e⟩
    cases z with
    | left x => exact .inl ⟨x,h,e⟩
    | right x => exact .inr ⟨⟨x,h,e.1⟩,e.2⟩
  · rintro (⟨x,h,e⟩|⟨⟨x,h,e⟩,w,arm⟩)
    · exact ⟨.left x,h,e⟩
    · exact ⟨.right x,h,e,w,arm⟩

omit [LinearOrder D] in
private theorem right_enter {l r : Named n m} (d : Dart m) (y : Port r) :
    CanEnter prices seeds allow (Port.right (l:=l) (d:=d) y) ↔ CanEnter prices seeds allow y ∨
      RootSeed prices seeds allow l ∧ allow (prices d.1) ∧ rootPath prices allow y := by
  constructor
  · rintro ⟨z,h,e⟩
    cases z with
    | left x => exact .inr ⟨⟨x,h,e.1⟩,e.2⟩
    | right x => exact .inl ⟨x,h,e⟩
  · rintro (⟨x,h,e⟩|⟨⟨x,h,e⟩,w,arm⟩)
    · exact ⟨.right x,h,e⟩
    · exact ⟨.left x,h,e,w,arm⟩

include down in
theorem value_exact (t : Named n m) (extra : D) (y : Port t) :
    allow (value (prepare prices seeds t) extra y) ↔
      CanEnter prices seeds allow y ∨ allow extra ∧ rootPath prices allow y := by
  induction t generalizing extra with
  | vertex v =>
    cases y
    have same : CanEnter prices seeds allow (Port.vertex (m:=m) v) ↔ allow (seeds v) := by
      constructor
      · rintro ⟨x,h,_⟩; cases x; exact h
      · exact fun h => ⟨.vertex v,h,trivial⟩
    simp only [prepare,value,minOk allow down,same,rootPath,and_true,or_comm]
  | join l d r il ir =>
    cases y with
    | left x =>
      simp only [prepare,value,il,minOk allow down,maxOk allow down,best_exact prices seeds allow down,
        left_enter,rootPath]
      tauto
    | right y =>
      simp only [prepare,value,ir,minOk allow down,maxOk allow down,best_exact prices seeds allow down,
        right_enter,rootPath]
      tauto

/-- Accumulator emission performs two child passes over cached summaries.
The number of comparisons below counts those used by preparation and by
these updates, including the destination comparison in each true leaf. -/
def emit : {t : Named n m} → Cache D t → D → List (Fin n × D) → List (Fin n × D)
  | _,.vertex v s,extra,out => (v,min extra s)::out
  | _,.join a _ w b _,extra,out =>
    emit a (min extra (max w b.best)) (emit b (max w (min extra a.best)) out)

theorem emitted {t : Named n m} (c : Cache D t) (extra : D) (out : List (Fin n×D)) (v : Fin n) (d : D) :
    (v,d)∈emit c extra out ↔ (∃ x : Port t,x.site=v ∧ value c extra x=d) ∨ (v,d)∈out := by
  induction c generalizing extra out with
  | vertex a s =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with e | old
      · obtain ⟨vEq,dEq⟩ := Prod.mk.inj e
        exact .inl ⟨.vertex _,vEq.symm,dEq.symm⟩
      · exact .inr old
    · rintro (⟨x,h,k⟩|h)
      · cases x; exact List.mem_cons.mpr (.inl (Prod.ext h.symm k.symm))
      · exact List.mem_cons.mpr (.inr h)
  | join a i w b s il ir =>
    rw [emit,il,ir]
    constructor
    · rintro (⟨x,h,k⟩|⟨y,h,k⟩|old)
      · exact .inl ⟨.left x,h,k⟩
      · exact .inl ⟨.right y,h,k⟩
      · exact .inr old
    · rintro (⟨z,h,k⟩|old)
      · cases z with
        | left x => exact .inl ⟨x,h,k⟩
        | right y => exact .inr (.inl ⟨y,h,k⟩)
      · exact .inr (.inr old)

def comparisons : Named n m → Nat
  | .vertex _ => 1
  | .join l _ r => 6+comparisons l+comparisons r

theorem counted (t : Named n m) : comparisons t+6=7*(AutomaticMarkedMST.vertices t).length := by
  induction t with
  | vertex => rfl
  | join l d r il ir => simp only [comparisons,AutomaticMarkedMST.vertices,List.length_append]; omega

end UndirectedSSSP.NativeTreeGates
