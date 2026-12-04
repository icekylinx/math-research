import NativeBoughtRoots
import NativeGroupedSlots

/-! Run the sparse positive old-price forest on an arbitrary connected
source quotient. The paid large-component and closure starts seed a
single traversal of the real near incidences and compatible guard links.
The recorded parent and depth witness a short-ratio forest. -/
noncomputable section
namespace UndirectedSSSP.NativeBoughtForest
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open Bottleneck (Path)
open NativeGroupedSolve (prepared geometry positive)
open NativeRadialCompiler (parameters)
open Discovery (Record)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "M" => q.packed.size
local notation "g" => geometry q (parameters N)
local notation "P" => parameters N
local notation "u" => (g).stage.old.label
local notation "E" => HardeningPipeline.edges q.numerical
local notation "old" => Vector.ofFn (OriginalMarks.selected (prepared q (P)))

def pairs := NativeBoughtRoots.links (E) u (P).block (P).half (P).candidate (P).comparable (P).guard (old)
def roots := NativeBoughtRoots.starts (E) u (P).block (P).half (P).candidate (P).comparable

theorem paid : (roots q).length≤1+2*(N/(P).block) := by
  have bound := NativeBoughtRoots.root_count (E) u (P).block (P).half (P).candidate (P).comparable (P).halfPositive (NativeRadialCompiler.half_block N).symm
  have pair : 2*(P).half=(P).block := NativeRadialCompiler.half_block N
  rwa [pair] at bound

theorem ratio {a b : Fin N} (link : ThresholdComponents.arc (pairs q) a b) :
    u a≤4194304*u b ∧ u b≤4194304*u a := by
  simpa only [parameters,max_eq_right (by norm_num : (32:ℝ≥0)≤4194304)] using NativeBoughtRoots.price_ratio (E) u (P).block (P).half (P).candidate (P).comparable (P).guard (old) link

theorem connects (x : Fin N) (hard : (g).stage.hard.get x=true) (pos : 0<u x) :
    ∃a∈roots q,Path (ThresholdComponents.arc (pairs q)) a x := by
  have oldFree (v : Fin N) (selected : (old).get v=true) : u v=0 := by
    change (Vector.ofFn _).get v=true at selected
    rw [show (Vector.ofFn (OriginalMarks.selected (prepared q (P)))).get v=_ from Vector.getElem_ofFn v.isLt] at selected
    exact le_antisymm (((g).stage.old.exact v).2 v 0 selected .nil) zero_le
  obtain ⟨a,atA,path⟩ := NativeBoughtRoots.covered (E) u (P).block (P).half (P).candidate (P).comparable (P).guard (old) (P).halfPositive oldFree x hard pos
  exact ⟨a,atA,Kruskal.reverse_path (fun e => e.elim Or.inr Or.inl) path⟩

def twice (ps : List (Fin N × Fin N)) := ps.flatMap (fun e => [e,e.swap])

theorem twice_mem (ps : List (Fin N × Fin N)) (x y : Fin N) :
    (x,y)∈twice q ps ↔ ThresholdComponents.arc ps x y := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,listed,e⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp e with one|other
    · exact .inl (one ▸ listed)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp other)
      exact .inr listed
  · rintro (h|h)
    · exact List.mem_flatMap.mpr ⟨_,h,List.mem_cons_self⟩
    · exact List.mem_flatMap.mpr ⟨_,h,List.mem_cons_of_mem _ List.mem_cons_self⟩

def adjacent := let ps := twice q (pairs q)
  (BusinessIndex.bucketed (fun e : Fin N × Fin N => some e.1) ps).map (List.map (fun e => (e.2,())))

theorem row (x y : Fin N) : (y,())∈(adjacent q).get x ↔ ThresholdComponents.arc (pairs q) x y := by
  let rows := BusinessIndex.bucketed (fun e : Fin N × Fin N => some e.1) (twice q (pairs q))
  have read : (adjacent q).get x=(rows.get x).map (fun e => (e.2,())) := Vector.getElem_map _ x.isLt
  rw [read,BusinessIndex.bucketed_at,←twice_mem q]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,inside,eq⟩ := List.mem_map.mp h
    have l : a=x := Option.some.inj (of_decide_eq_true (List.mem_filter.mp inside).2)
    have r : b=y := congrArg Prod.fst eq
    exact l ▸ r ▸ (List.mem_filter.mp inside).1
  · intro h
    exact List.mem_map.mpr ⟨(x,y),List.mem_filter.mpr ⟨h,decide_eq_true rfl⟩,rfl⟩

theorem volume : (∑x : Fin N,((adjacent q).get x).length)≤10*M := by
  let rs := BusinessIndex.bucketed (fun e : Fin N × Fin N => some e.1) (twice q (pairs q))
  have each (x : Fin N) : ((adjacent q).get x).length=(rs.get x).length := by
    change ((rs.map (List.map (fun e : Fin N × Fin N => (e.2,())))).get x).length=_
    rw [show (rs.map (List.map (fun e : Fin N × Fin N => (e.2,())))).get x=_ from Vector.getElem_map _ x.isLt,List.length_map]
    rfl
  simp only [each]
  have bound := NativeGroupedSlots.bucket_mass (fun e : Fin N × Fin N => some e.1) (twice q (pairs q))
  have len : (twice q (pairs q)).length=2*(pairs q).length := by simp [twice,List.length_flatMap,Nat.mul_comm]
  have edges := NativeBoughtRoots.link_count (E) u (P).block (P).half (P).candidate (P).comparable (P).guard (old)
  change (pairs q).length≤5*M at edges
  exact bound.trans (len ▸ (by omega))

def seeds : List (Record (Fin N) Unit) := (roots q).map (fun a => ⟨a,none,0⟩)

def trace := let adj := adjacent q
  let initial := seeds q
  TightTreeRecovery.runFor adj.get (initial.length+10*M) (Vector.replicate N false) initial
local notation "forest" => (trace q).records

private theorem empty_ (x : Fin N) : (Vector.replicate N false).get x=false ↔ x∈(Finset.univ : Finset (Fin N)) := by
  rw [show (Vector.replicate N false).get x=false from Vector.getElem_replicate _]; simp

private theorem enough : TightTreeRecovery.pendingWork (adjacent q).get Finset.univ (seeds q)≤(seeds q).length+10*M :=
  Nat.add_le_add_left (volume q) _

theorem projection : forest=Discovery.run (adjacent q).get Finset.univ (seeds q) :=
  (TightTreeRecovery.runFor_spec _ _ _ _ _ (empty_ q) (enough q)).1

theorem visited (x : Fin N) (h : (g).stage.hard.get x=true) (p : 0<u x) : x∈Discovery.sites forest := by
  rw [projection]
  obtain ⟨a,atA,reach⟩ := connects q x h p
  let seen := Discovery.run (adjacent q).get Finset.univ (seeds q)
  have seed : a∈Discovery.sites seen := Discovery.pending _ _ _ ⟨a,none,0⟩ (List.mem_map.mpr ⟨a,atA,rfl⟩) (Finset.mem_univ _)
  have transfer {a b : Fin N} (step : ThresholdComponents.arc (pairs q) a b) (atA : a∈Discovery.sites seen) : b∈Discovery.sites seen := by
    obtain ⟨r,found,site⟩ := List.mem_map.mp atA
    exact Discovery.closed _ _ _ r found b () (site ▸ (row q a b).mpr step) (Finset.mem_univ _)
  clear atA h p
  induction reach with
  | nil => exact seed
  | cons e _ ih => exact ih (transfer e seed)

theorem once : (Discovery.sites forest).Nodup := projection q ▸ Discovery.unique _ _ _

theorem parent (r : Record (Fin N) Unit) (found : r∈forest) :
    (r.site∈roots q ∧ r.parent=none ∧ r.depth=0) ∨
    ∃a∈forest,r.parent=some (a.site,()) ∧ r.depth=a.depth+1 ∧
      u a.site≤4194304*u r.site ∧ u r.site≤4194304*u a.site := by
  rw [projection] at found ⊢
  rcases Discovery.provenance _ _ _ r found with pending|⟨a,listed,inChildren⟩
  · obtain ⟨v,member,rfl⟩ := List.mem_map.mp pending
    exact .inl ⟨member,rfl,rfl⟩
  · obtain ⟨⟨v,id⟩,edge,rfl⟩ := List.mem_map.mp inChildren
    cases id
    exact .inr ⟨a,listed,rfl,rfl,ratio q ((row q a.site v).mp edge)⟩

def actualRoots := ((forest).filter (fun r => r.parent.isNone)).map Discovery.Record.site

theorem actual_paid : (actualRoots q).length≤1+2*(N/(P).block) := by
  have sub : actualRoots q⊆roots q := by
    intro a found
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp found
    obtain ⟨inF,zero⟩ := List.mem_filter.mp member
    rcases parent q r inF with ok|⟨v,_,p,_⟩
    · exact ok.1
    · simp [p] at zero
  have order : (actualRoots q).Sublist (Discovery.sites forest) := List.filter_sublist.map _
  exact ((once q).sublist order).subperm sub |>.length_le |>.trans (paid q)

theorem work : (trace q).pops≤1+2*(N/(P).block)+10*M ∧ (trace q).scans≤10*M := by
  have rootLength : (seeds q).length=(roots q).length := List.length_map _
  have p := TightTreeRecovery.pops_le (adjacent q).get ((seeds q).length+10*M) (Vector.replicate N false) (seeds q)
  change (trace q).pops≤_ at p
  rw [rootLength] at p
  exact ⟨p.trans (Nat.add_le_add_right (paid q) _),(TightTreeRecovery.scans_le _ _ _ _ _ (empty_ q) (enough q)).trans (volume q)⟩

end UndirectedSSSP.NativeBoughtForest
