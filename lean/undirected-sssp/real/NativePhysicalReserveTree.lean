import NativeColdGeometry
import NativeCertificateTrace

/-! One physical postorder computes a real representative and radius for
each named subtree. A merge uses the actual route between its child
representatives. The radius pays a concrete route from every named leaf
to the first representative, including branches containing virtual leaves. -/

noncomputable section
namespace UndirectedSSSP.NativePhysicalReserveTree
open scoped NNReal
open NativeClockGaps (Anchors Leg)
open NativeCertificateTrace (join)
open NativeCappedForest (ClockTree)
open MarkTree (Site)
open OriginalOutput (Graph)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {pts : Anchors A V}

structure Cell (A : Type*) where
  first : Option A
  radius : ℝ≥0

def bill {a b : A} (p : Leg G pts a b) : ℝ≥0 := p.horizontal+p.vertical

theorem bill_value {a b : A} (p : Leg G pts a b) : (bill p:ℝ)=p.cost := rfl

def merge (roads : ∀a b,Leg G pts a b) (l r : Cell A) : Cell A :=
  match l.first,r.first with
  | none,_ => r
  | some _,none => l
  | some a,some b => ⟨some a,max l.radius (r.radius+bill (roads a b))⟩

theorem first_merge (roads : ∀a b,Leg G pts a b) (l r : Cell A) :
    (merge roads l r).first=l.first.orElse (fun _ => r.first) := by
  cases left : l.first <;> cases right : r.first <;> simp [merge,left,right]

def Reaches (d : Cell A) (a : A) :=
  ∃b,d.first=some b ∧ ∃path : Leg G pts a b,path.cost≤(d.radius:ℝ)

theorem left (roads : ∀a b,Leg G pts a b) (l r : Cell A) {a : A} (reachable : Reaches (G:=G) (pts:=pts) l a) :
    Reaches (G:=G) (pts:=pts) (merge roads l r) a := by
  obtain ⟨b,atB,path,paid⟩ := reachable
  cases right : r.first with
  | none =>
    simp only [merge,atB,right]
    exact ⟨b,atB,path,paid⟩
  | some c =>
    refine ⟨b,by simp [merge,atB,right],path,?_⟩
    simp only [merge,atB,right]
    exact paid.trans (by exact_mod_cast (le_max_left l.radius (r.radius+bill (roads b c))))

theorem right (roads : ∀a b,Leg G pts a b) (l r : Cell A) {a : A} (reachable : Reaches (G:=G) (pts:=pts) r a) :
    Reaches (G:=G) (pts:=pts) (merge roads l r) a := by
  obtain ⟨b,atB,path,paid⟩ := reachable
  cases first : l.first with
  | none =>
    simp only [merge,first]
    exact ⟨b,atB,path,paid⟩
  | some c =>
    refine ⟨c,by simp [merge,first,atB],join path (roads c b).back,?_⟩
    simp only [merge,first,atB]
    rw [NativeCertificateTrace.join_cost,NativeCertificateTrace.back_cost]
    calc
      _≤(r.radius:ℝ)+(roads c b).cost := by linarith only [paid]
      _≤_ := by exact_mod_cast (le_max_right l.radius (r.radius+bill (roads c b)))

def data (roads : ∀a b,Leg G pts a b) : (t : ClockTree)→(Site t→Option A)→Cell A
  | .vertex b,name => ⟨name (.vertex b),0⟩
  | .join l _ r,name => merge roads (data roads l (name ∘ Site.left)) (data roads r (name ∘ Site.right))

theorem first (roads : ∀a b,Leg G pts a b) (t : ClockTree) (name : Site t→Option A) :
    (data roads t name).first=((NativeColdLeaves.listed t name).filterMap id).head? := by
  induction t with
  | vertex b => cases found : name (.vertex b) <;> simp [data,NativeColdLeaves.listed,found]
  | join l w r il ir =>
    rw [data,first_merge,il,ir,NativeColdLeaves.listed,List.filterMap_append,List.head?_append]
    cases ((NativeColdLeaves.listed l (name ∘ Site.left)).filterMap id).head? <;> rfl

theorem reached (roads : ∀a b,Leg G pts a b) (t : ClockTree) (name : Site t→Option A)
    (x : Site t) (a : A) (named : name x=some a) : Reaches (G:=G) (pts:=pts) (data roads t name) a := by
  induction x with
  | vertex b => exact ⟨a,named,NativeCertificateTrace.stationary a,by simp [data]⟩
  | left x ih => exact left roads _ _ (ih _ named)
  | right x ih => exact right roads _ _ (ih _ named)

structure Pass (A : Type*) where
  next : Nat
  value : Cell A
  rows : List (Nat×Cell A)

def run (roads : ∀a b,Leg G pts a b) :
    (t : ClockTree)→(Site t→Option A)→Nat→List (Nat×Cell A)→Pass A
  | .vertex b,name,base,tail =>
    let value : Cell A := ⟨name (.vertex b),0⟩
    ⟨base+1,value,(base,value)::tail⟩
  | .join l _ r,name,base,tail =>
    let left := run roads l (name ∘ Site.left) (base+1) tail
    let right := run roads r (name ∘ Site.right) left.next left.rows
    let value := merge roads left.value right.value
    ⟨right.next,value,(base,value)::right.rows⟩

theorem measured (roads : ∀a b,Leg G pts a b) (t : ClockTree) (name : Site t→Option A)
    (base : Nat) (tail : List (Nat×Cell A)) :
    (run roads t name base tail).next=base+NativeClockBlueprint.size t ∧
    (run roads t name base tail).value=data roads t name ∧
    (run roads t name base tail).rows.length=NativeClockBlueprint.size t+tail.length := by
  induction t generalizing base tail with
  | vertex b => simp [run,data,NativeClockBlueprint.size,Nat.add_comm]
  | join l w r il ir =>
    obtain ⟨nl,vl,rl⟩ := il (name ∘ Site.left) (base+1) tail
    obtain ⟨nr,vr,rr⟩ := ir (name ∘ Site.right)
      (run roads l (name ∘ Site.left) (base+1) tail).next
      (run roads l (name ∘ Site.left) (base+1) tail).rows
    let L := run roads l (name ∘ Site.left) (base+1) tail
    let R := run roads r (name ∘ Site.right) L.next L.rows
    change L.next=base+1+NativeClockBlueprint.size l at nl
    change R.next=L.next+NativeClockBlueprint.size r at nr
    change L.value=data roads l (name ∘ Site.left) at vl
    change R.value=data roads r (name ∘ Site.right) at vr
    change L.rows.length=NativeClockBlueprint.size l+tail.length at rl
    change R.rows.length=NativeClockBlueprint.size r+L.rows.length at rr
    change R.next=base+(1+NativeClockBlueprint.size l+NativeClockBlueprint.size r) ∧
      merge roads L.value R.value=merge roads (data roads l (name ∘ Site.left)) (data roads r (name ∘ Site.right)) ∧
      R.rows.length+1=1+NativeClockBlueprint.size l+NativeClockBlueprint.size r+tail.length
    exact ⟨by omega,congrArg₂ (merge roads) vl vr,by omega⟩

end UndirectedSSSP.NativePhysicalReserveTree
