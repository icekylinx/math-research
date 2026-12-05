import NativeAssignedRegularPlacement
import NativeSoftBodyPortOrdinals

/-! A numerical first-placement tree builder. It reads two saved bank
counts at each old fork and follows a cached layout once. No endpoint
list is recursively filtered through the old tree. The group slots of
the semantic frame are used only to prove the emitted tree equality. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularBuild
open NativeCappedForest (ClockTree)
open NativeSoftBodyEulerWords (Layout interval prepare)
open NativePhysicalExtremes (Position)
open NativeScopedPlacements (fronts backs lefts rights assemble)
open NativeFiberRefinement (depth packet)
open OrderedCuts (rank)
open AffordablePlacement (span)

structure Packet where
  tree : ClockTree
  nodes : Nat

def packed (w : ℝ) : Nat→Packet
  | 0 => ⟨.vertex false,1⟩
  | d+1 =>
    let a := packed w d
    let b := packed w d
    ⟨.join a.tree w b.tree,a.nodes+b.nodes+1⟩

theorem packed_tree (w : ℝ) (d : Nat) : (packed w d).tree=packet w d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [packed,packet,ih]

theorem packed_nodes (w : ℝ) (d : Nat) : (packed w d).nodes+1=2*rank.lpack (packed w d).tree := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [packed,rank.lpack];omega

structure Built where
  tree : ClockTree
  visits : Nat
  reads : Nat
  nodes : Nat

def build : {t : ClockTree}→Layout t→(Nat→Nat)→Nat→Built
  | _,.leaf m,_,_ => ⟨.vertex m,1,0,1⟩
  | _,.fork l w r width _,counts,base =>
    let first := packed w (depth (counts base))
    let last := packed w (depth (counts (base+width)))
    let low := build l counts (base+1)
    let high := build r counts (base+interval l+2)
    ⟨.join first.tree w (.join (.join low.tree w high.tree) w last.tree),
      low.visits+high.visits+1,low.reads+high.reads+2,first.nodes+last.nodes+low.nodes+high.nodes+3⟩

def count {t : ClockTree} (xs : List (Position t)) (tick : Nat) : Nat :=
  (xs.filter (fun p => decide (p.tick=tick))).length

private theorem first_count {l r : ClockTree} {w : ℝ} (xs : List (Position (.join l w r))) :
    count xs 0=(xs.filterMap fronts).length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p <;> simp_all [count,Position.tick,fronts,List.filterMap_cons,List.filter_cons,span]

private theorem last_count {l r : ClockTree} {w : ℝ} (xs : List (Position (.join l w r))) :
    count xs (span (.join l w r))=(xs.filterMap backs).length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p with
    | first x => simp_all [count,Position.tick,backs,List.filterMap_cons,List.filter_cons,span]
    | last x => simp_all [count,Position.tick,backs,List.filterMap_cons,List.filter_cons,span]
    | left p =>
      have fits := p.fits
      have ne : p.tick+1≠span (.join l w r) := by simp only [span];omega
      simp_all [count,Position.tick,backs,List.filterMap_cons,List.filter_cons,span]
    | right p =>
      have fits := p.fits
      have ne : p.tick+span l+2≠span (.join l w r) := by simp only [span];omega
      simp_all [count,Position.tick,backs,List.filterMap_cons,List.filter_cons,span]

private theorem left_count {l r : ClockTree} {w : ℝ} (xs : List (Position (.join l w r)))
    (tick : Nat) (bound : tick≤span l) : count xs (tick+1)=count (xs.filterMap lefts) tick := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p with
    | first x => simp_all [count,Position.tick,lefts,List.filterMap_cons,List.filter_cons,span]
    | last x =>
      have ne : span (.join l w r)≠tick+1 := by simp only [span];omega
      simp_all [count,Position.tick,lefts,List.filterMap_cons,List.filter_cons,span]
    | left p => by_cases equal : p.tick=tick <;> simp_all [count,Position.tick,lefts,List.filterMap_cons,List.filter_cons,span]
    | right p =>
      have ne : p.tick+span l+2≠tick+1 := by omega
      simp_all [count,Position.tick,lefts,List.filterMap_cons,List.filter_cons,span]

private theorem right_count {l r : ClockTree} {w : ℝ} (xs : List (Position (.join l w r)))
    (tick : Nat) (bound : tick≤span r) : count xs (tick+span l+2)=count (xs.filterMap rights) tick := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p with
    | first x => simp_all [count,Position.tick,rights,List.filterMap_cons,List.filter_cons,span]
    | last x =>
      have ne : span (.join l w r)≠tick+span l+2 := by simp only [span];omega
      simp_all [count,Position.tick,rights,List.filterMap_cons,List.filter_cons,span]
    | left p =>
      have fits := p.fits
      have ne : p.tick+1≠tick+span l+2 := by omega
      simp_all [count,Position.tick,rights,List.filterMap_cons,List.filter_cons,span]
    | right p => by_cases equal : p.tick=tick <;> simp_all [count,Position.tick,rights,List.filterMap_cons,List.filter_cons,span]

/-- The counted native tree is exactly the shared physical frame tree. -/
theorem exact_tree (t : ClockTree) (xs : List (Position t)) (counts : Nat→Nat) (base : Nat)
    (saved : ∀tick,tick≤span t→counts (base+tick)=count xs tick) :
    (build (prepare t) counts base).tree=(assemble t xs).tree := by
  induction t generalizing base with
  | vertex => rfl
  | join l w r il ir =>
    have low : ∀tick,tick≤span l→counts (base+1+tick)=count (xs.filterMap lefts) tick := by
      intro tick bound
      rw [show base+1+tick=base+(tick+1) by omega,saved _ (by simp only [span];omega)]
      exact left_count xs tick bound
    have high : ∀tick,tick≤span r→counts (base+interval (prepare l)+2+tick)=count (xs.filterMap rights) tick := by
      intro tick bound
      rw [NativeSoftBodyEulerWords.interval_exact]
      rw [show base+span l+2+tick=base+(tick+span l+2) by omega,saved _ (by simp only [span];omega)]
      exact right_count xs tick bound
    have first := (saved 0 (Nat.zero_le _)).trans (first_count xs)
    have last := (saved _ le_rfl).trans (last_count xs)
    simp only [Nat.add_zero] at first
    simp only [prepare,build,assemble,NativeRegularExtremes.Frame.tree,
      packed_tree,NativeExtremeGroups.group,List.length_map]
    rw [il _ _ low,ir _ _ high,first]
    simp only [NativeSoftBodyEulerWords.interval_exact] at last ⊢
    rw [show base+(span l+span r+3)=base+span (.join l w r) from rfl,last]

theorem counts (t : ClockTree) (values : Nat→Nat) (base : Nat) :
    (build (prepare t) values base).visits+1=2*rank.lpack t ∧
      (build (prepare t) values base).reads+2=2*rank.lpack t ∧
      (build (prepare t) values base).nodes+1=2*rank.lpack (build (prepare t) values base).tree := by
  induction t generalizing base with
  | vertex => exact ⟨rfl,rfl,rfl⟩
  | join l w r il ir =>
    obtain ⟨lv,lr,ln⟩ := il (base+1)
    obtain ⟨rv,rr,rn⟩ := ir (base+interval (prepare l)+2)
    have first := packed_nodes w (depth (values base))
    have last := packed_nodes w (depth (values (base+(interval (prepare l)+interval (prepare r)+3))))
    simp only [prepare,build,rank.lpack] at *
    omega

theorem work (t : ClockTree) (xs : List (Position t)) (values : Nat→Nat) (base : Nat)
    (saved : ∀tick,tick≤span t→values (base+tick)=count xs tick) :
    let out := build (prepare t) values base
    out.visits+out.reads+out.nodes≤10*rank.lpack t+4*xs.length := by
  have sizes := counts t values base
  have population := NativeScopedPlacements.population t xs
  rw [←exact_tree t xs values base saved] at population
  dsimp only
  omega

/-- One direct-address count table; all numerical requests are already
in the common source order and carry their actual old-leaf integer ID. -/
def readCounts {k : Nat} (counts : Vector Nat k) (tick : Nat) : Nat :=
  if inside : tick<k then counts.get ⟨tick,inside⟩ else 0

abbrev Input (t : ClockTree) := NativeSoftBodyPortOrdinals.Row (rank.lpack t) (span t+1)

def compile (t : ClockTree) (rows : List (Input t)) : Built :=
  let saved := NativeSoftBodyPortOrdinals.build rows
  build (prepare t) (readCounts saved.counts) 0

private theorem count_agrees (t : ClockTree) (rows : List (Input t)) (xs : List (Position t))
    (same : rows.map (fun r => r.2.val)=xs.map Position.tick) (tick : Fin (span t+1)) :
    NativeSoftBodyPortOrdinals.localCount rows tick=count xs tick.val := by
  have projected := congrArg (fun ns : List Nat => (ns.filter (fun k => decide (k=tick.val))).length) same
  simp only [List.filter_map,List.length_map] at projected
  unfold NativeSoftBodyPortOrdinals.localCount count
  simpa only [Function.comp_def,Fin.ext_iff] using projected

/-- Equality is proved against the semantic request list, while the
executed constructor consumes only the integer request stream. -/
theorem compiled_tree (t : ClockTree) (rows : List (Input t)) (xs : List (Position t))
    (same : rows.map (fun r => r.2.val)=xs.map Position.tick) :
    (compile t rows).tree=(assemble t xs).tree := by
  apply exact_tree
  intro tick bound
  have inside : tick<span t+1 := Nat.lt_succ_of_le bound
  simp only [Nat.zero_add,readCounts,dite_eq_left inside,NativeSoftBodyPortOrdinals.total]
  exact count_agrees t rows xs same ⟨tick,inside⟩

theorem compiled_work (t : ClockTree) (rows : List (Input t)) (xs : List (Position t))
    (same : rows.map (fun r => r.2.val)=xs.map Position.tick) :
    (compile t rows).visits+(compile t rows).reads+(compile t rows).nodes≤10*rank.lpack t+4*rows.length := by
  have length : rows.length=xs.length := by simpa only [List.length_map] using congrArg List.length same
  have sizes := counts t (readCounts (NativeSoftBodyPortOrdinals.build rows).counts) 0
  have population := NativeScopedPlacements.population t xs
  rw [←compiled_tree t rows xs same] at population
  change (compile t rows).visits+1=2*rank.lpack t ∧ (compile t rows).reads+2=2*rank.lpack t ∧
    (compile t rows).nodes+1=2*rank.lpack (compile t rows).tree at sizes
  omega

end UndirectedSSSP.NativeAssignedRegularBuild
