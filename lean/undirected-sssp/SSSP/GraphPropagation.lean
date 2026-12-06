import SSSP.NativeCuts
import SSSP.RawRetirement
import SSSP.OriginalOutput

/-! A bridge from tagged native slices and physical original-graph walks to
the complete sequential receipt executor. Labels in the theorem are proof
specifications. Only concrete rows, writes, adjusted prices and cuts run. -/
namespace UndirectedSSSP.GraphPropagation
open UndirectedSSSP.Hardening (Length)
open UndirectedSSSP.OriginalOutput
open UndirectedSSSP.NativeCuts (Clock Cut)

variable {T : Type t} {V : Type v} {Id : Type i} {D : Type d} {P : Type p}
variable [Length D] [Clock P] [DecidableRel (fun (a b : P) => a ≤ b)]

structure Observation (T : Type t) (D : Type d) (P : Type p) where
  incoming : List (T × D)
  cuts : T → Cut P

def gate (c : Cut P) (z : P) : Bool :=
  if c.closed then decide (z ≤ c.endpoint) else decide (¬ c.endpoint ≤ z)

theorem gate_iff (c : Cut P) (z : P) : gate c z = true ↔ c.Admits z := by
  cases hb : c.closed <;> simp [gate, NativeCuts.Cut.Admits, hb]

def Observation.event (o : Observation T D P) (adjust : T → D → P) : RawRetirement.Event T D :=
  ⟨o.incoming, fun i z => gate (o.cuts i) (adjust i z)⟩

omit [Length D] in
theorem at_cut (o : Observation T D P) (adjust : T → D → P) (i : T) (z : D) :
    RawRetirement.InCut (o.event adjust) i z ↔ (o.cuts i).Admits (adjust i z) :=
  gate_iff _ _

/-- The graph supplies every literal exterior offer as a real source walk.
The geometric input states the usual three LCA cases for each protected leg,
and that its true exterior writer has actually written by this observation. -/
def Geometry (g : Graph V D Id) (s : V) (site : T → V) (seed : T → Prop)
    (leg : T → D → T → Prop) (truth : T → D) (adjust : T → D → P) :
    List (T × D) → List (Observation T D P) → Prop
  | _, [] => True
  | old, o :: tail =>
    (∀ i z, (i,z) ∈ o.incoming → OriginalWalk g s (site i) z) ∧
    (∀ i, seed i → (o.cuts i).Admits (adjust i (truth i)) →
      (i,truth i) ∈ old ++ o.incoming) ∧
    (∀ {u w v}, leg u w v → NativeCuts.LegView (o.cuts u) (o.cuts v)
      (adjust u (truth u)) (adjust v (truth v))) ∧
    Geometry g s site seed leg truth adjust (old ++ o.incoming) tail

theorem geometry_valid {g : Graph V D Id} {s : V} {site : T → V} {seed : T → Prop}
    {leg : T → D → T → Prop} {truth : T → D} {adjust : T → D → P}
    (trueDistance : ∀ i, IsDistance g s (site i) (truth i))
    (monotone : ∀ i {x y}, x ≤ y → adjust i x ≤ adjust i y)
    (os : List (Observation T D P)) (old : List (T × D))
    (native : Geometry g s site seed leg truth adjust old os) :
    RawRetirement.ValidStream seed leg truth old (os.map (fun o => o.event adjust)) := by
  induction os generalizing old with
  | nil => trivial
  | cons o rest ih =>
    obtain ⟨walks,written,legs,future⟩ := native
    refine ⟨?_, ?_, ?_, ?_, ih (old ++ o.incoming) future⟩
    · intro i w hm
      exact (trueDistance i).2 w (walks i w hm)
    · intro i si due
      exact written i si ((at_cut o adjust i _).mp due)
    · intro u w v row due
      exact (at_cut o adjust u _).mpr
        (NativeCuts.predecessor_admission (legs row) ((at_cut o adjust v _).mp due))
    · intro i smaller larger le due
      exact (at_cut o adjust i _).mpr ((o.cuts i).downward (monotone i le)
        ((at_cut o adjust i _).mp due))

theorem graph_bellman {g : Graph V D Id} {s : V} {site : T → V} {truth : T → D}
    (trueDistance : ∀ i, IsDistance g s (site i) (truth i)) (rows : T → List (T × D))
    (original : ∀ u v w, (v,w) ∈ rows u → ∃ id, Incident g id (site u) w (site v)) :
    ∀ u v w, (v,w) ∈ rows u → truth v ≤ truth u+w := by
  intro u v w hm
  obtain ⟨id,e⟩ := original u v w hm
  exact (trueDistance v).2 _ (.snoc (trueDistance u).1 e trivial)

variable [DecidableEq T] [DecidableRel (fun (a b : D) => a ≤ b)]

/-- On the selected protected original rows, every finite physical retirement
in the actual bank is the graph's exact shortest-walk length. -/
theorem original_retirement {g : Graph V D Id} {s : V} {site : T → V}
    {seed : T → Prop} {leg : T → D → T → Prop} {truth : T → D} {adjust : T → D → P}
    (antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b)
    (trueDistance : ∀ i, IsDistance g s (site i) (truth i))
    (monotone : ∀ i {x y}, x ≤ y → adjust i x ≤ adjust i y)
    (addresses : List T) (complete : ∀ i, RawRetirement.Protected seed leg i → i ∈ addresses)
    (rows : T → List (T × D)) (includes : ∀ {u w v}, leg u w v → (v,w) ∈ rows u)
    (original : ∀ u v w, (v,w) ∈ rows u → ∃ id, Incident g id (site u) w (site v))
    (tight : ∀ {u w v}, leg u w v → truth u+w = truth v)
    (os : List (Observation T D P)) (native : Geometry g s site seed leg truth adjust [] os)
    (e : RawRetirement.Event T D) (b : RawRetirement.Bank T D)
    (seen : (e,b) ∈ RawRetirement.stream rows addresses (os.map (fun o => o.event adjust)) (RawRetirement.emptyBank T D))
    {v : T} (protectedPath : RawRetirement.Protected seed leg v) :
    (∀ z, b.done v = some z → IsDistance g s (site v) z) ∧
    (RawRetirement.InCut e v (truth v) → b.done v = some (truth v)) := by
  have result := RawRetirement.stream_from_empty antisymm addresses complete rows includes
    (graph_bellman trueDistance rows original) tight _ (geometry_valid trueDistance monotone _ [] native) seen
  refine ⟨?_,result.2 protectedPath⟩
  intro z hz
  exact (result.1 protectedPath hz).symm ▸ trueDistance v

end UndirectedSSSP.GraphPropagation
