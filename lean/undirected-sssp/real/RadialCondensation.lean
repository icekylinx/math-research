import NativeRadialEnvelope
import GateSweep
import Mathlib.Order.Prod.Lex.Basic

namespace UndirectedSSSP.SCCContraction

open Bottleneck (Path)

variable {V : Type u} {C : Type v}

structure Contract (edge : V → V → Prop) (arc : C → C → Prop) where
  component : V → C
  root : C → V
  root_component : ∀ c, component (root c) = c
  to_root : ∀ x, Path edge x (root (component x))
  from_root : ∀ x, Path edge (root (component x)) x
  project_edge : ∀ {x y}, edge x y → component x ≠ component y → arc (component x) (component y)
  lift_arc : ∀ {c d}, arc c d → ∃ x y, component x = c ∧ component y = d ∧ edge x y

variable {edge : V → V → Prop} {arc : C → C → Prop}

theorem Contract.project (q : Contract edge arc) {x y : V} (path : Path edge x y) :
    Path arc (q.component x) (q.component y) := by
  classical
  induction path with
  | nil => exact .nil _
  | @cons a b c step _ ih =>
    by_cases same : q.component a = q.component b
    · simpa only [same] using ih
    · exact .cons (q.project_edge step same) ih

theorem Contract.lift_roots (q : Contract edge arc) {c d : C} (path : Path arc c d) :
    Path edge (q.root c) (q.root d) := by
  induction path with
  | nil => exact .nil _
  | @cons a b c step _ ih =>
    obtain ⟨x,y,source,target,original⟩ := q.lift_arc step
    have prefixPath : Path edge (q.root a) x := source ▸ q.from_root x
    have suffixPath : Path edge y (q.root b) := target ▸ q.to_root y
    exact (prefixPath.append (.cons original suffixPath)).append ih

/-- The final intra-component suffix can choose any original target. -/
theorem Contract.lift (q : Contract edge arc) {x y : V} (path : Path arc (q.component x) (q.component y)) :
    Path edge x y :=
  ((q.to_root x).append (q.lift_roots path)).append (q.from_root y)

theorem Contract.path_iff (q : Contract edge arc) (x y : V) :
    Path arc (q.component x) (q.component y) ↔ Path edge x y :=
  ⟨q.lift,q.project⟩

def Contract.seed (q : Contract edge arc) (seed : V → Prop) (c : C) : Prop :=
  ∃ y, q.component y = c ∧ seed y

theorem Contract.reaches_seed_iff (q : Contract edge arc) (seed : V → Prop) (x : V) :
    (∃ c, q.seed seed c ∧ Path arc (q.component x) c) ↔ (∃ y, seed y ∧ Path edge x y) := by
  constructor
  · rintro ⟨c,⟨y,atC,marked⟩,path⟩
    exact ⟨y,marked,q.lift (atC.symm ▸ path)⟩
  · rintro ⟨y,marked,path⟩
    exact ⟨q.component y,⟨y,rfl,marked⟩,q.project path⟩

/-- Maximal strongly connected classes leave no directed cycle of
distinct components. The reachability theorem itself only needs that
each supplied class is strongly connected. -/
theorem Contract.component_eq_of_mutual (q : Contract edge arc)
    (maximal : ∀ {x y}, Path edge x y → Path edge y x → q.component x = q.component y)
    {c d : C} (there : Path arc c d) (back : Path arc d c) : c = d := by
  have eq := maximal (q.lift_roots there) (q.lift_roots back)
  simpa only [q.root_component] using eq

end UndirectedSSSP.SCCContraction

/-! The envelope's sort-free sweep after a dense sink-first SCC numbering.
The row compiler keeps every crossing original incidence in the reverse DAG. -/
namespace UndirectedSSSP.RadialCondensation

open Bottleneck (Path)
open NativeRadialEnvelope (Link Rows Directed)
open SCCContraction (Contract)
open scoped BigOperators

variable {n m c : Nat} {D : Type*} [LinearOrder D]

structure Components (n c : Nat) where
  owner : Vector (Fin c) n
  roots : Vector (Fin n) c

structure Valid (edges : List (Link n m)) (q : Components n c) : Prop where
  root : ∀ a, q.owner.get (q.roots.get a)=a
  there : ∀ x, Path (Directed edges) x (q.roots.get (q.owner.get x))
  back : ∀ x, Path (Directed edges) (q.roots.get (q.owner.get x)) x
  sinkFirst : ∀ e∈edges, q.owner.get e.head≤q.owner.get e.tail

def swap (e : Link n m) : Link n m := { e with tail := e.head, head := e.tail }

def outgoing (edges : List (Link n m)) : Rows n :=
  NativeRadialEnvelope.reverseRows (edges.map swap)

theorem outgoing_iff (edges : List (Link n m)) (x y : Fin n) :
    y∈(outgoing edges).get x ↔ Directed edges x y := by
  unfold outgoing
  rw [NativeRadialEnvelope.reverseRows_arc]
  constructor
  · rintro ⟨l,h,hit,source⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
    exact ⟨e,he,source,hit⟩
  · rintro ⟨e,he,source,hit⟩
    exact ⟨swap e,List.mem_map.mpr ⟨e,he,rfl⟩,hit,source⟩

theorem transpose (edges : List (Link n m)) (x y : Fin n) :
    y∈(outgoing edges).get x ↔ x∈(NativeRadialEnvelope.reverseRows edges).get y :=
  (outgoing_iff edges x y).trans (NativeRadialEnvelope.directed_iff edges x y).symm

def addArc (owner : Vector (Fin c) n) (rows : Rows c) (e : Link n m) : Rows c :=
  let a := owner.get e.tail
  let b := owner.get e.head
  if a=b then rows else rows.set b.val (a::rows.get b) b.isLt

def reverseRows (q : Components n c) (edges : List (Link n m)) : Rows c :=
  edges.foldl (addArc q.owner) (Vector.replicate c [])

private theorem get_set {T : Type*} (a : Vector T c) (j i : Fin c) (v : T) :
    (a.set j.val v j.isLt).get i=if j=i then v else a.get i := by
  change (a.set j.val v j.isLt)[i.val]=if j=i then v else a[i.val]
  simp only [Vector.getElem_set,Fin.val_inj]

private theorem get_replicate {T : Type*} (v : T) (i : Fin c) :
    (Vector.replicate c v).get i=v := Vector.getElem_replicate _

theorem reverseRows_iff (edges : List (Link n m)) (q : Components n c) (a b : Fin c) :
    a∈(reverseRows q edges).get b ↔ a≠b ∧ ∃ e∈edges,q.owner.get e.tail=a ∧ q.owner.get e.head=b := by
  have aux (es : List (Link n m)) (rows : Rows c) :
      a∈(es.foldl (addArc q.owner) rows).get b ↔
        a∈rows.get b ∨ (a≠b ∧ ∃ e∈es,q.owner.get e.tail=a ∧ q.owner.get e.head=b) := by
    induction es generalizing rows with
    | nil => simp
    | cons e es ih =>
      rw [List.foldl_cons,ih,addArc]
      by_cases same : q.owner.get e.tail=q.owner.get e.head
      · simp only [ite_eq_left same,List.mem_cons,exists_eq_or_imp]
        grind
      · rw [ite_eq_right same,get_set]
        by_cases head : q.owner.get e.head=b
        · simp only [ite_eq_left head,List.mem_cons,exists_eq_or_imp]
          grind
        · simp only [ite_eq_right head,List.mem_cons,exists_eq_or_imp]
          grind
  simpa [reverseRows,get_replicate] using aux edges (Vector.replicate c [])

def contract (edges : List (Link n m)) (q : Components n c) (ok : Valid edges q) :
    Contract (Directed edges) (fun a b => a∈(reverseRows q edges).get b) where
  component := q.owner.get
  root := q.roots.get
  root_component := ok.root
  to_root := ok.there
  from_root := ok.back
  project_edge := by
    rintro x y ⟨e,he,rfl,rfl⟩ different
    exact (reverseRows_iff edges q _ _).mpr ⟨different,e,he,rfl,rfl⟩
  lift_arc := by
    intro a b arc
    obtain ⟨_,e,he,ha,hb⟩ := (reverseRows_iff edges q a b).mp arc
    exact ⟨e.tail,e.head,ha,hb,e,he,rfl,rfl⟩

theorem sink_order (edges : List (Link n m)) (q : Components n c) (ok : Valid edges q) :
    ∀ b a, a∈(reverseRows q edges).get b → b<a := by
  intro b a arc
  obtain ⟨different,e,he,ha,hb⟩ := (reverseRows_iff edges q a b).mp arc
  have h := ok.sinkFirst e he
  rw [ha,hb] at h
  exact lt_of_le_of_ne h (Ne.symm different)

abbrev Entry (D : Type*) (n : Nat) := Lex (D × Fin n)

def entry (seed : Vector D n) (x : Fin n) : Entry D n := toLex (seed.get x,x)

def offer (q : Components n c) (seed : Vector D n) (a : Vector (Entry D n) c) (x : Fin n) :
    Vector (Entry D n) c :=
  let j := q.owner.get x
  a.set j.val (max (a.get j) (entry seed x)) j.isLt

def componentSeeds (q : Components n c) (seed : Vector D n) : Vector (Entry D n) c :=
  (List.finRange n).foldl (offer q seed) (Vector.ofFn fun j => entry seed (q.roots.get j))

theorem component_exact (edges : List (Link n m)) (q : Components n c) (ok : Valid edges q)
    (seed : Vector D n) (j : Fin c) :
    let a := (componentSeeds q seed).get j
    (∃ x,q.owner.get x=j ∧ a=entry seed x) ∧ ∀ x,q.owner.get x=j → entry seed x≤a := by
  have aux (xs : List (Fin n)) (a : Vector (Entry D n) c)
      (start : ∃ x,q.owner.get x=j ∧ a.get j=entry seed x) :
      let b := (xs.foldl (offer q seed) a).get j
      (∃ x,q.owner.get x=j ∧ b=entry seed x) ∧ a.get j≤b ∧ ∀ x∈xs,q.owner.get x=j → entry seed x≤b := by
    induction xs generalizing a with
    | nil => exact ⟨start,le_rfl,by simp⟩
    | cons x xs ih =>
      have get : (offer q seed a x).get j =
          if q.owner.get x=j then max (a.get j) (entry seed x) else a.get j := by
        unfold offer
        rw [get_set]
        split <;> simp_all
      have next : ∃ y,q.owner.get y=j ∧ (offer q seed a x).get j=entry seed y := by
        rw [get]
        by_cases same : q.owner.get x=j
        · rw [ite_eq_left same]
          by_cases lower : a.get j≤entry seed x
          · exact ⟨x,same,max_eq_right lower⟩
          · simpa only [max_eq_left (le_of_not_ge lower)] using start
        · simpa only [ite_eq_right same] using start
      obtain ⟨winner,more,all⟩ := ih (offer q seed a x) next
      have monotone : a.get j≤(offer q seed a x).get j := by
        rw [get]; split
        · exact le_max_left _ _
        · rfl
      refine ⟨winner,monotone.trans more,?_⟩
      intro y hy same
      rcases List.mem_cons.mp hy with rfl | rest
      · exact (show entry seed y≤(offer q seed a y).get j by rw [get,ite_eq_left same]; exact le_max_right _ _).trans more
      · exact all _ rest same
  let start := Vector.ofFn (fun j => entry seed (q.roots.get j))
  have known : ∃ x,q.owner.get x=j ∧ start.get j=entry seed x := ⟨_,ok.root j,Vector.getElem_ofFn _⟩
  obtain ⟨winner,_,all⟩ := aux (List.finRange n) start known
  exact ⟨winner,fun x same => all x (List.mem_finRange _) same⟩

private theorem reverse_path {V : Type*} {P : V → V → Prop} {x y : V} (r : Path P x y) :
    Path (fun x y => P y x) y x := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih => exact ih.append (.cons e (.nil _))

def sweep (edges : List (Link n m)) (q : Components n c) (seed : Vector D n) :
    Vector (Entry D n)ᵒᵈ c :=
  let rows := reverseRows q edges
  GateSweep.forward rows.get ((componentSeeds q seed).map OrderDual.toDual)

def winner (edges : List (Link n m)) (q : Components n c) (seed : Vector D n) (x : Fin n) : Fin n :=
  (ofLex (OrderDual.ofDual ((sweep edges q seed).get (q.owner.get x)))).2

theorem sweep_exact (edges : List (Link n m)) (q : Components n c) (ok : Valid edges q)
    (seed : Vector D n) (x : Fin n) :
    Path (Directed edges) x (winner edges q seed x) ∧
      ∀ y,Path (Directed edges) x y → seed.get y≤seed.get (winner edges q seed x) := by
  let bank := reverseRows q edges
  let scalar := componentSeeds q seed
  let table := scalar.map OrderDual.toDual
  let a := q.owner.get x
  let out := sweep edges q seed
  have read (j : Fin c) : table.get j=OrderDual.toDual (scalar.get j) := Vector.getElem_map _ j.isLt
  obtain ⟨j,reachable,pick⟩ := GateSweep.attained bank.get table (List.finRange c) a
  obtain ⟨z,hz,seedEq⟩ := (component_exact edges q ok seed j).1
  have exactEntry : OrderDual.ofDual (out.get a)=entry seed z := by
    change OrderDual.ofDual ((GateSweep.forward bank.get table).get a)=_
    rw [GateSweep.forward,pick,read,seedEq]
    rfl
  have result : winner edges q seed x=z := by unfold winner; change (ofLex (OrderDual.ofDual (out.get a))).2=_; rw [exactEntry]; rfl
  refine ⟨?_,fun y path => ?_⟩
  · rw [result]
    apply (contract edges q ok).lift
    simpa only [contract,hz] using reverse_path reachable
  · have directed := reverse_path ((contract edges q ok).project path)
    have v := GateSweep.least bank.get table (sink_order edges q ok) directed
    have v' : scalar.get (q.owner.get y)≤OrderDual.ofDual (out.get a) := by
      change (GateSweep.forward bank.get table).get a≤table.get (q.owner.get y) at v
      rw [read] at v
      exact v
    have dominate := ((component_exact edges q ok seed (q.owner.get y)).2 y rfl).trans (v'.trans_eq exactEntry)
    rw [result]
    exact Prod.Lex.monotone_fst _ _ dominate

/-- The sweep is built once and read once per original site. -/
def solve (edges : List (Link n m)) (q : Components n c) (seed : Vector D n) : Vector (Fin n) n :=
  let out := sweep edges q seed
  Vector.ofFn (fun x => (ofLex (OrderDual.ofDual (out.get (q.owner.get x)))).2)

theorem solve_read (edges : List (Link n m)) (q : Components n c) (seed : Vector D n) (x : Fin n) :
    (solve edges q seed).get x=winner edges q seed x :=
  Vector.getElem_ofFn x.isLt

theorem mass (edges : List (Link n m)) (q : Components n c) :
    NativeRadialEnvelope.mass (reverseRows q edges)≤edges.length := by
  have grows (rows : Rows c) (e : Link n m) :
      NativeRadialEnvelope.mass (addArc q.owner rows e)≤NativeRadialEnvelope.mass rows+1 := by
    let a := q.owner.get e.tail
    let b := q.owner.get e.head
    by_cases h : a=b
    · simp [addArc,a,b,h]
    · let row' := rows.set b.val (a::rows.get b) b.isLt
      change NativeRadialEnvelope.mass (if a=b then rows else row') ≤ _
      rw [ite_eq_right h]
      unfold NativeRadialEnvelope.mass
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ b),
        ←Finset.sum_erase_add _ _ (Finset.mem_univ b)]
      have same : (∑ x ∈ (Finset.univ : Finset (Fin c)).erase b, (row'.get x).length)=
          ∑ x ∈ (Finset.univ : Finset (Fin c)).erase b, (rows.get x).length := by
        apply Finset.sum_congr rfl
        intro x hx
        dsimp only [row']
        rw [get_set,ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hx))]
      rw [same]
      dsimp only [row']
      rw [get_set,ite_eq_left rfl]
      simp only [List.length_cons]
      omega
  have aux (es : List (Link n m)) (a : Rows c) :
      NativeRadialEnvelope.mass (es.foldl (addArc q.owner) a)≤NativeRadialEnvelope.mass a+es.length := by
    induction es generalizing a with
    | nil => simp
    | cons e tail ih =>
      rw [List.foldl_cons]
      have i := ih (addArc q.owner a e)
      have h := grows a e
      simp only [List.length_cons]
      omega
  simpa [reverseRows,NativeRadialEnvelope.mass,get_replicate] using aux edges (Vector.replicate c [])

/-- Every original seed makes one comparison against its local register.
The DAG sweep compares one pair for each actual crossing incidence. -/
theorem comparisons (edges : List (Link n m)) (q : Components n c) :
    (List.finRange n).length + GateSweep.comparisons (reverseRows q edges).get (List.finRange c) ≤ n+edges.length := by
  rw [List.length_finRange,GateSweep.exact_comparisons]
  apply Nat.add_le_add_left
  rw [←List.sum_toFinset _ (List.nodup_finRange c)]
  have full : (List.finRange c).toFinset=Finset.univ := by ext; simp
  rw [full]
  exact mass edges q

theorem agrees (edges : List (Link n m)) (q : Components n c) (ok : Valid edges q)
    (seed : Vector D n) (x : Fin n) :
    seed.get ((solve edges q seed).get x) =
      NativeRadialEnvelope.maximum seed (NativeRadialEnvelope.search (NativeRadialEnvelope.reverseRows edges) seed).1 x := by
  rw [solve_read]
  obtain ⟨reached,dominates⟩ := sweep_exact edges q ok seed x
  obtain ⟨other,alsoDominates⟩ := NativeRadialEnvelope.search_exact (NativeRadialEnvelope.reverseRows edges) seed x
  exact le_antisymm (alsoDominates _ (reached.mono (fun arc => (NativeRadialEnvelope.directed_iff edges _ _).2 arc)))
    (dominates _ (other.mono (fun arc => (NativeRadialEnvelope.directed_iff edges _ _).1 arc)))

open scoped NNReal
open NativeRadialEnvelope (Parameters WideBudgets links seeds)

variable {s : Fin n} {k : Nat} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k}

noncomputable section

/-- Same numerical output as the general envelope, using the native SCC
rows as soon as a sink-first component numbering is available. -/
def compileBudgets (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (q : Components n c) (arm bottleneck : Vector ℝ≥0 n) (D : ℝ≥0) : WideBudgets n :=
  let cache := NativeRoles.table g
  let fixed := NativeShellBudgets.baseTable cache
  let net := links (HardeningPipeline.edges es) cache params detours
  let seed := seeds cache arm.get fixed
  let chosen := solve net q seed
  let prices : NativeShellBudgets.CachedPrices n :=
    ⟨arm,Vector.ofFn (fun x => seed.get (chosen.get x)),bottleneck⟩
  ⟨fixed,prices,Vector.ofFn (fun v => NativeShellBudgets.coordinates D (NativeShellBudgets.siteInput cache fixed prices v))⟩

theorem compile_agrees (g : HardeningPipeline.Geometry es p) (params : Parameters) (detours : Vector ℝ≥0 m)
    (q : Components n c) (ok : Valid (links (HardeningPipeline.edges es) (NativeRoles.table g) params detours) q)
    (arm bottleneck : Vector ℝ≥0 n) (D : ℝ≥0) :
    compileBudgets g params detours q arm bottleneck D =
      NativeRadialEnvelope.compileBudgets g params detours arm bottleneck D := by
  let cache := NativeRoles.table g
  let fixed := NativeShellBudgets.baseTable cache
  let edges := HardeningPipeline.edges es
  let net := links edges cache params detours
  let seed := seeds cache arm.get fixed
  have env : (Vector.ofFn (fun x => seed.get ((solve net q seed).get x))) =
      NativeRadialEnvelope.envelope edges cache params detours arm.get fixed := by
    apply Vector.ext
    intro i hi
    let x : Fin n := ⟨i,hi⟩
    change (Vector.ofFn (fun x => seed.get ((solve net q seed).get x))).get x=
      (NativeRadialEnvelope.envelope edges cache params detours arm.get fixed).get x
    have toSweep : (Vector.ofFn (fun x => seed.get ((solve net q seed).get x))).get x =
        seed.get ((solve net q seed).get x) := Vector.getElem_ofFn _
    have fromReference : (NativeRadialEnvelope.envelope edges cache params detours arm.get fixed).get x =
        NativeRadialEnvelope.maximum seed (NativeRadialEnvelope.search (NativeRadialEnvelope.reverseRows net) seed).1 x :=
      Vector.getElem_ofFn _
    rw [toSweep,fromReference]
    exact agrees net q ok seed x
  unfold compileBudgets NativeRadialEnvelope.compileBudgets
  change (⟨fixed,⟨arm,Vector.ofFn (fun x => seed.get ((solve net q seed).get x)),bottleneck⟩,_⟩ : WideBudgets n) =
    ⟨fixed,⟨arm,NativeRadialEnvelope.envelope edges cache params detours arm.get fixed,bottleneck⟩,_⟩
  rw [env]

end

end UndirectedSSSP.RadialCondensation
