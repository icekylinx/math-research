import ForcedCrossingEndToEnd
import NativeDemandPrices

/-! Run the same seven-vertex crossing with H at the first soft body
and E at the second, as used on a high nonstrong exit to the hard hub. -/

noncomputable section

namespace UndirectedSSSP.ForcedCrossingEarly

open scoped NNReal
open ForcedCrossingRegression (numbered distance)
open NativeSelectedPaths (Context Seen CoversSite IsHard graph hard entry)
open NativeRoles (Address)
open NativeExteriorWriters (Writer Eligible input cache late)
open NativeRootForest (Job)
open OriginalOutput (Incident IsDistance)

abbrev Vertex := Fin 7
abbrev Ticket := Address 7

variable {W : ℝ≥0} {k : Nat} {p : OriginalMarks.Prepared (numbered W) (0 : Vertex) k}
variable (g : HardeningPipeline.Geometry (numbered W) p)

abbrev E (v : Vertex) : Ticket := ⟨v,.early⟩

def ticket (v : Vertex) : Ticket :=
  if v=2 then E v else ForcedCrossingJobs.ticket g v

private theorem ticket_site (v : Vertex) : (ticket g v).site=v := by
  by_cases special : v=2 <;> simp [ticket,special,ForcedCrossingJobs.ticket]

def job (v : Vertex) : Job Ticket Ticket :=
  let prior := ForcedCrossingJobs.job g v
  { prior with
    location := { prior.location with handle := fun _ => some (ticket g v) }
    handles := .leaf (ticket g v)
    owns := fun _ _ found => Option.some.inj found.symm }

@[simp] theorem job_id (v : Vertex) : (job g v).id=v.val := rfl

def jobs := (List.finRange 7).map (job g)

def context (factor : ℝ≥0) : Context g where
  factor := factor
  placed := ForcedCrossingJobs.placement
  ready := fun _ => none
  seeds := [0]
  jobs := jobs g
  ordered := by
    apply List.pairwise_map.mpr
    simpa only [job_id] using (show (List.finRange 7).Pairwise (fun a b => a.val<b.val) by decide)
  ports := by
    intro j mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨fun _ => 0,rfl⟩

theorem covers (factor : ℝ≥0) (v : Vertex) : CoversSite (context g factor) (ticket g v) := by
  refine ⟨job g v,List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩,?_,rfl,?_⟩
  · change v.val=(ticket g v).site.val
    rw [ticket_site]
  intro book _
  apply NativeCalendarCoverage.covers_of_sweep (job g v) (context g factor).rows book
  · intro site a _
    cases site
    rfl
  · intro a owned
    change a=ticket g v at owned
    subst a
    rfl
  · apply NativeCalendarCoverage.Sweep.leaf

theorem calibrated (factor : ℝ≥0) :
    NativeSeenPrices.Calibrated (context g factor) (distance W) ForcedCrossingJobs.metric := by
  intro j present
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp present
  exact ForcedCrossingJobs.calibrated g v

private theorem price_step (i : Fin 6) :
    let e := (input (numbered W)).get i
    IsDistance (graph (numbered W)) 0 e.right (distance W e.left+e.weight) := by
  have tight : ∀ i : Fin 6, let e := (input (numbered W)).get i
      distance W e.left+e.weight=distance W e.right := by
    intro i
    fin_cases i <;> first | rfl | exact zero_add _
  intro e
  rw [tight i]
  exact ForcedCrossingJobs.metric _

private theorem edge (i : Fin 6) : let e := (input (numbered W)).get i
    Incident (graph (numbered W)) i e.left e.weight e.right :=
  ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩

private theorem early_source {C : Context g} {d w : ℝ≥0} {x y : Vertex}
    (seen : Seen C (E x)) (raw : seen.record.2.direct (E x)=some d)
    (soft : ((cache g).get x).hard=false)
    (allowed : NativeRoles.earlyEligible (cache g) C.factor x y w=true) :
    Eligible (Writer.direct seen raw) y w := by
  change (⟨.early,.direct (E x)⟩ : NativeRoles.Source 7)∈_
  unfold NativeRoles.externalSources
  rw [ite_eq_right (Bool.eq_false_iff.mp soft),ite_eq_left allowed]
  exact List.mem_append_right _ List.mem_cons_self

/-- The actual H writer of the first body reaches the actual E receiver
of the second, retaining its separate exterior raw entry. E then opens
the hard hub. -/
theorem crossing (factor : ℝ≥0)
    (sourceHard : IsHard g 0) (hubHard : IsHard g 3)
    (aSoft : ((cache g).get 1).hard=false) (bSoft : ((cache g).get 2).hard=false)
    (apart : g.owner.get 1≠g.owner.get 2)
    (allow : NativeRoles.earlyEligible (cache g) factor 2 3 1=true) :
    let C := context g factor
    C.run.book.physical.exterior (entry (2 : Vertex))=some (1+W) ∧
    C.run.book.physical.direct (hard (3 : Vertex))=some (1+W+1) := by
  intro C
  have sourceCover : CoversSite C (hard 0) := by
    simpa [ticket,ForcedCrossingJobs.ticket,sourceHard,hard] using covers g factor 0
  obtain ⟨⟨src,srcRaw⟩,_⟩ := NativeSelectedPaths.source_exact C (by change (0:Nat) ∈ [0]; decide) sourceCover
  have firstCover : CoversSite C (late 1) := by
    simpa [ticket,ForcedCrossingJobs.ticket,aSoft,late] using covers g factor 1
  obtain ⟨⟨first,firstRaw⟩,_⟩ := NativeExteriorWriters.into_soft C (Writer.direct src srcRaw)
    0 (edge (W := W) 0) (NativeRoles.boundary_of_hard_left _ sourceHard) aSoft
    (Writer.hard_eligible src srcRaw sourceHard) (by change (0:Nat)<1; decide) firstCover (price_step (W := W) 0)
  have firstValue : first.record.2.direct (late 1)=some (1 : ℝ≥0) := by
    change first.record.2.direct (late 1)=some (0+1) at firstRaw
    simpa only [zero_add] using firstRaw
  let donor := Writer.direct first firstValue
  have outside := NativeRoles.boundary_of_apart (cache g) (x := 1) (y := 2)
    (by simpa only [NativeRoles.table_read] using apart)
  have allowed := Writer.late_eligible (y := 2) (w := W) first firstValue aSoft
  have secondCover : CoversSite C (E 2) := by simpa [ticket] using covers g factor 2
  let limit := NativeActivePropagation.candidate g 1 W (E 2)
  obtain ⟨second,_,secondRaw⟩ := NativeActivePropagation.observe_exterior_direct C donor
    1 (edge (W := W) 1) outside bSoft allowed (.inr (.inl rfl)) limit le_rfl
    (.later (by change (1:Nat)<2; decide)) secondCover (price_step (W := W) 1) (distance W)
    ForcedCrossingJobs.metric (calibrated g factor) (by intro impossible; exact False.elim ((by decide : (2:Nat)≠1) impossible))
  have saved := NativeExteriorWriters.exterior_retained C donor 1 (edge (W := W) 1)
    outside bSoft allowed (price_step (W := W) 1)
  have hubCover : CoversSite C (hard 3) := by
    simpa [ticket,ForcedCrossingJobs.ticket,hubHard,hard] using covers g factor 3
  have third := NativeExteriorWriters.into_hard C (Writer.direct second secondRaw) 2 (edge (W := W) 2) hubHard
    (early_source g second secondRaw bSoft allow) (by change (2:Nat)<3; decide) hubCover (price_step (W := W) 2)
  exact ⟨saved,third.2⟩

theorem actual_crossing {G A multiplier : ℝ≥0} (long : 1≤W) (nontrivial : 1<G)
    (bridge : 4*G<W) (scale : ℝ≥0 → ℝ≥0) :
    let actual := ForcedCrossingEndToEnd.geometry (G := G) (A := A) (multiplier := multiplier) long scale
    let C := context actual G
    C.run.book.physical.exterior (entry (2 : Vertex))=some (1+W) ∧
      C.run.book.physical.direct (hard (3 : Vertex))=some (1+W+1) := by
  intro actual C
  have marked (v : Vertex) : IsHard actual v ↔ ForcedCrossingRegression.hard v :=
    ForcedCrossingEndToEnd.marked long scale bridge v
  have soft (v : Vertex) (unmarked : ¬ ForcedCrossingRegression.hard v) :
      ((cache actual).get v).hard=false := Bool.eq_false_of_not_eq_true (fun yes => unmarked ((marked v).mp yes))
  have r₂ : ((cache actual).get 2).radius=1 := by
    rw [NativeRoles.table_read]
    change actual.stage.radii.label 2=1
    rw [ForcedCrossingEndToEnd.radius long scale bridge 2]
    rfl
  have r₃ : ((cache actual).get 3).radius=0 := by
    rw [NativeRoles.table_read]
    change actual.stage.radii.label 3=0
    rw [ForcedCrossingEndToEnd.radius long scale bridge 3]
    rfl
  have weak : NativeRoles.strong (cache actual) G 2 3 1=false := by
    unfold NativeRoles.strong
    rw [r₂,r₃,add_zero,mul_one]
    exact decide_eq_false (not_le_of_gt nontrivial)
  have allowed : NativeRoles.earlyEligible (cache actual) G 2 3 1=true := by
    simp [NativeRoles.earlyEligible,weak,r₂,r₃]
  exact crossing actual G ((marked 0).mpr (.inl rfl)) ((marked 3).mpr (.inr rfl))
    (soft 1 (by simp [ForcedCrossingRegression.hard])) (soft 2 (by simp [ForcedCrossingRegression.hard]))
    (ForcedCrossingEndToEnd.apart long scale bridge) allowed

theorem clock_polarity {G A multiplier : ℝ≥0} (long : 1≤W)
    (bridge : 4*G<W) (scale : ℝ≥0 → ℝ≥0) :
    let actual := ForcedCrossingEndToEnd.geometry (G := G) (A := A) (multiplier := multiplier) long scale
    let a := (cache actual).get (1 : Vertex)
    let b := (cache actual).get (2 : Vertex)
    (distance W a.host : ℝ) ≤ distance W 1 + (a.radius : ℝ)/64 ∧
      (distance W 2 : ℝ) + (b.radius : ℝ)/64 < distance W b.host := by
  intro actual a b
  have radiusA : a.radius=1 := by
    dsimp only [a]
    rw [NativeRoles.table_read]
    change actual.stage.radii.label 1=1
    rw [ForcedCrossingEndToEnd.radius long scale bridge 1]
    rfl
  have radiusB : b.radius=1 := by
    dsimp only [b]
    rw [NativeRoles.table_read]
    change actual.stage.radii.label 2=1
    rw [ForcedCrossingEndToEnd.radius long scale bridge 2]
    rfl
  have hardSite {v : Vertex} (h : actual.stage.hard.get v=true) : v=0 ∨ v=3 :=
    (ForcedCrossingEndToEnd.marked long scale bridge v).mp (by
      rw [IsHard,NativeRoles.table_read]
      exact h)
  obtain ⟨hardA,armA⟩ := NativeRoles.host_sound actual 1
  obtain ⟨hardB,armB⟩ := NativeRoles.host_sound actual 2
  change actual.stage.hard.get a.host=true at hardA
  change actual.stage.hard.get b.host=true at hardB
  change OriginalOutput.OriginalWalk (graph (numbered W)) a.host 1 a.radius at armA
  change OriginalOutput.OriginalWalk (graph (numbered W)) b.host 2 b.radius at armB
  have aRoot : a.host=0 := by
    rcases hardSite hardA with same | wrong
    · exact same
    exfalso
    have walk := ZeroContraction.reverse_walk armA
    rw [wrong,radiusA] at walk
    have bound := (ForcedCrossingJobs.metric (W := W) 3).2 _
      ((ForcedCrossingJobs.metric (W := W) 1).1.append walk)
    have impossible : (1+W+1 : ℝ≥0)≤1+1 := bound
    have inequality : (1+(W:ℝ)+1)≤1+1 := by exact_mod_cast impossible
    have positive : 0<(W:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ≥0)<1) long)
    linarith
  have bRoot : b.host=3 := by
    rcases hardSite hardB with wrong | same
    · exfalso
      rw [wrong,radiusB] at armB
      have bound := (ForcedCrossingJobs.metric (W := W) 2).2 _ armB
      have impossible : (1+W : ℝ≥0)≤1 := bound
      have inequality : 1+(W:ℝ)≤1 := by exact_mod_cast impossible
      have positive : 0<(W:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ≥0)<1) long)
      linarith
    · exact same
  rw [aRoot,bRoot,radiusA,radiusB]
  change (0:ℝ)≤(1:ℝ)+(1:ℝ≥0)/64 ∧
    ((1+W : ℝ≥0):ℝ)+(1:ℝ≥0)/64<((1+W+1 : ℝ≥0):ℝ)
  norm_num [NNReal.coe_add]

end UndirectedSSSP.ForcedCrossingEarly
