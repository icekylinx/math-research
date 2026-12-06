import NativeCertificateComponents

/-! Certified quotes with one shared certificate metric and a direct
component directory. Physical endpoint agreement and component equality
select the local certificate branch. Its numerical price is a cached
query; a route witness is retained only to prove physical soundness. -/

noncomputable section
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeCertificateRouter
open scoped NNReal
open NativeMergeHierarchy (Tree Link State Valid)
open NativeClockGaps (Anchors Leg)
open OriginalOutput (Graph)
variable {n : Nat} {A I W V J : Type*}
variable {G : Graph V ℝ≥0 J} {source : Anchors (Fin n) V} {points : Anchors A V}

def Fits (a : A) (x : Fin n) : Prop := source.site x=points.site a ∧ source.offset x=points.offset a

def Candidate (owners : Vector (Fin n) n) (a b : A) :=
  {pair : Fin n × Fin n // owners.get pair.1=owners.get pair.2 ∧
    Fits (source:=source) (points:=points) a pair.1 ∧ Fits (source:=source) (points:=points) b pair.2}

def select (owners : Vector (Fin n) n) (origin : A→Option (Fin n)) (a b : A) :
    Option (Candidate (source:=source) (points:=points) owners a b) := by
  classical
  exact match origin a,origin b with
  | some x,some y =>
    if ok : owners.get x=owners.get y ∧ Fits (source:=source) (points:=points) a x ∧
      Fits (source:=source) (points:=points) b y then some ⟨(x,y),ok⟩ else none
  | _,_ => none

def transfer {x y : Fin n} {a b : A} (path : Leg G source x y)
    (left : Fits (source:=source) (points:=points) a x) (right : Fits (source:=source) (points:=points) b y) :
    Leg G points a b where
  horizontal := path.horizontal
  path := by
    have result := path.path
    rwa [left.1,right.1] at result
  vertical := path.vertical
  shift := by
    have result := path.shift
    rwa [left.2,right.2] at result

theorem transfer_cost {x y : Fin n} {a b : A} (path : Leg G source x y)
    (left : Fits (source:=source) (points:=points) a x) (right : Fits (source:=source) (points:=points) b y) :
    (transfer path left right).cost=path.cost := rfl

structure Quote (G : Graph V ℝ≥0 J) (points : Anchors A V) (a b : A) where
  amount : ℝ≥0
  realized : ∃path : Leg G points a b,path.cost=(amount:ℝ)

def Quote.leg {a b : A} (quoted : Quote G points a b) : Leg G points a b := Classical.choose quoted.realized

theorem Quote.priced {a b : A} (quoted : Quote G points a b) : quoted.leg.cost=(quoted.amount:ℝ) :=
  Classical.choose_spec quoted.realized

variable (state : State n I W) (valid : Valid state) (fee : Link n I W→ℝ≥0)
  (legs : NativeCertificateOrder.Edges state G source)
  (paid : ∀r t (stored : state.trees.get r=some t) e (inside : e∈t.links),
    (legs r t stored e inside).cost≤(fee e:ℝ))
  (origin : A→Option (Fin n)) (fallback : ∀a b,Leg G points a b)

def build : (a b : A)→Quote G points a b :=
  let owners := NativeCertificateComponents.table state
  let cached := NativeCertificateMetricCache.query state valid fee
  fun a b => match select (source:=source) (points:=points) owners origin a b with
    | none => ⟨(fallback a b).horizontal+(fallback a b).vertical,⟨fallback a b,rfl⟩⟩
    | some candidate => ⟨cached candidate.val.1 candidate.val.2,by
        obtain ⟨r,t,stored,left,right⟩ := (NativeCertificateComponents.shared state valid _ _).mp candidate.property.1
        obtain ⟨path,priced⟩ := NativeCertificateMetricCache.realized state valid fee legs paid r t stored
          candidate.val.1 candidate.val.2 left right
        exact ⟨transfer path candidate.property.2.1 candidate.property.2.2,priced⟩⟩

def prices : A→A→ℝ≥0 :=
  let built := build state valid fee legs paid origin fallback
  fun a b => (built a b).amount

def roads : ∀a b,Leg G points a b :=
  let built := build state valid fee legs paid origin fallback
  fun a b => (built a b).leg

theorem priced (a b : A) :
    (roads state valid fee legs paid origin fallback a b).cost=(prices state valid fee legs paid origin fallback a b:ℝ) :=
  Quote.priced _

include paid in
theorem local_price (a b : A) (x y : Fin n) (left : origin a=some x) (right : origin b=some y)
    (matchesA : Fits (source:=source) (points:=points) a x) (matchesB : Fits (source:=source) (points:=points) b y)
    (t : Tree n I W) (r : Fin n) (stored : state.trees.get r=some t) (inA : x∈t.leaves) (inB : y∈t.leaves) :
    prices state valid fee legs paid origin fallback a b=NativeCertificateMetricCache.query state valid fee x y := by
  have same := (NativeCertificateComponents.read state valid r t stored x inA).trans
    (NativeCertificateComponents.read state valid r t stored y inB).symm
  simp [prices,build,select,left,right,same,matchesA,matchesB]

include paid in
theorem local_road (a b : A) (x y : Fin n) (left : origin a=some x) (right : origin b=some y)
    (matchesA : Fits (source:=source) (points:=points) a x) (matchesB : Fits (source:=source) (points:=points) b y)
    (t : Tree n I W) (r : Fin n) (stored : state.trees.get r=some t) (inA : x∈t.leaves) (inB : y∈t.leaves) :
    (roads state valid fee legs paid origin fallback a b).cost=(NativeCertificateMetricCache.query state valid fee x y:ℝ) := by
  rw [priced,local_price state valid fee legs paid origin fallback a b x y left right matchesA matchesB t r stored inA inB]

end UndirectedSSSP.NativeCertificateRouter
