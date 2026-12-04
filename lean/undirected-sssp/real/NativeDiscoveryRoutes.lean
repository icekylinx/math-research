import NativePricedDiscovery
import NativeClockGaps

/-! A discovery register represents the exact length of the walk it
has traversed. The previous finished representative and the current
site retain an original-graph route of exactly their clock
difference. The search itself stores only the accumulated scalar. -/
noncomputable section
namespace UndirectedSSSP.NativeDiscoveryRoutes
open scoped NNReal
open NativeClockGaps (Leg Anchors)
open NativeCertificateTrace (stationary join)
open NativePricedDiscovery (State Arc scan run empty)
open OriginalOutput (Graph)
variable {d : Nat} {A V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors A V}

abbrev Mark (d : Nat) (A : Type*) := Fin d × A × ℝ≥0

def last (base : A) (xs : List (Mark d A)) : A × ℝ≥0 :=
  match xs with
  | [] => (base,0)
  | (_,x,t)::_ => (x,t)

def Span (a b : A × ℝ≥0) : Prop := ∃leg : Leg G pts a.1 b.1,(b.2:ℝ)=(a.2:ℝ)+leg.cost

theorem still (a : A × ℝ≥0) : Span (G:=G) (pts:=pts) a a :=
  ⟨stationary _,by simp⟩

theorem advance {a : A × ℝ≥0} {x y : A} {t w : ℝ≥0} (prev : Span (G:=G) (pts:=pts) a (x,t))
    (next : ∃leg : Leg G pts x y,leg.cost=(w:ℝ)) : Span (G:=G) (pts:=pts) a (y,t+w) := by
  obtain ⟨p,h⟩ := prev
  obtain ⟨q,b⟩ := next
  exact ⟨join p q,by change ((t+w:ℝ≥0):ℝ)=(a.2:ℝ)+(join p q).cost
                     simp only [NNReal.coe_add,NativeCertificateTrace.join_cost,b];change (t:ℝ)=_ at h;linarith⟩

def Saved (base : A) : List (Mark d A)→Prop
  | [] => True
  | (_,x,t)::xs => Span (G:=G) (pts:=pts) (last base xs) (x,t) ∧ Saved base xs

def At (base : A) (s : State d A) (x : A) :=
  Saved (G:=G) (pts:=pts) base s.marks ∧ Span (G:=G) (pts:=pts) (last base s.marks) (x,s.clock)

variable (rows : Vector (List (Arc d A)) d) (dist : A→A→ℝ≥0)
  (scope : A→Prop)
  (route : ∀x y,scope x → scope y → ∃p : Leg G pts x y,p.cost=(dist x y:ℝ))

def Legal (a : Arc d A) := scope a.tail ∧ scope a.head ∧ ∃p : Leg G pts a.tail a.head,p.cost=(a.price:ℝ)

include route in
theorem trace (valid : ∀i a,a∈rows.get i → Legal (G:=G) (pts:=pts) scope a)
    (base : A) (fuel : Nat) (s : State d A) (x y : A) (todo : List (Arc d A))
    (rowsOK : ∀a∈todo,Legal (G:=G) (pts:=pts) scope a) (hx : scope x) (hy : scope y)
    (atX : At (G:=G) (pts:=pts) base s x) : At (G:=G) (pts:=pts) base (scan rows dist fuel s x y todo) y := by
  induction fuel generalizing s x y todo with
  | zero => exact ⟨atX.1,advance atX.2 (route x y hx hy)⟩
  | succ fuel ih =>
    cases todo with
    | nil => exact ⟨atX.1,advance atX.2 (route x y hx hy)⟩
    | cons a todo =>
      have good := rowsOK a List.mem_cons_self
      have tail := fun q (m : q∈todo) => rowsOK q (List.mem_cons_of_mem a m)
      let atTail := NativePricedDiscovery.move dist s x a.tail
      have moved : At (G:=G) (pts:=pts) base atTail a.tail := ⟨atX.1,advance atX.2 (route _ _ hx good.1)⟩
      by_cases fresh : s.search.owner.get a.target=none
      · let entered := NativePricedDiscovery.arrive atTail a
        let below := scan rows dist fuel entered a.head a.head (rows.get a.target)
        have arrival : At (G:=G) (pts:=pts) base entered a.head := ⟨moved.1,advance moved.2 good.2.2⟩
        have here : At (G:=G) (pts:=pts) base below a.head := ih entered _ _ _ (valid a.target) good.2.1 good.2.1 arrival
        obtain ⟨edge,paid⟩ := good.2.2
        have done_ : At (G:=G) (pts:=pts) base (NativePricedDiscovery.finish below a) a.tail :=
          ⟨⟨here.2,here.1⟩,advance (still (a.head,below.clock)) ⟨edge.back,paid⟩⟩
        rw [scan,ite_eq_left fresh]
        exact ih _ _ _ todo tail good.1 hy done_
      · rw [scan,ite_eq_right fresh]
        exact ih _ _ _ todo tail good.1 hy moved

theorem adjacent {base : A} {marks : List (Mark d A)} (saved : Saved (G:=G) (pts:=pts) base marks)
    (a b : Mark d A) (atPair : (a,b)∈marks.zip marks.tail) :
    ∃leg : Leg G pts a.2.1 b.2.1,leg.cost=(a.2.2:ℝ)-(b.2.2:ℝ) := by
  induction marks with
  | nil => contradiction
  | cons e es ih =>
    cases es with
    | nil => contradiction
    | cons x xs =>
      rcases List.mem_cons.mp atPair with eq|next
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨walk,paid⟩ := saved.1
        exact ⟨walk.back,by change (a.2.2:ℝ)=(b.2.2:ℝ)+walk.cost at paid;change walk.cost=_;linarith⟩
      · exact ih saved.2 next

include route in
theorem actual (valid : ∀i a,a∈rows.get i → Legal (G:=G) (pts:=pts) scope a)
    (base : A) (roots : List (Arc d A)) (all : ∀a∈roots,Legal (G:=G) (pts:=pts) scope a) (start : scope base) :
    Saved (G:=G) (pts:=pts) base (run rows dist base roots).marks :=
  (trace rows dist scope route valid base _ empty base base roots all start start ⟨trivial,still (base,0)⟩).1

end UndirectedSSSP.NativeDiscoveryRoutes
