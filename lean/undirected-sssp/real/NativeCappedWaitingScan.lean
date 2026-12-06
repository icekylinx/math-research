import NativeCappedWaitingBirth

/-! The real recursive range scan pays for every newly retained region
from the incoming region or from the activated child. The numeric
balance follows the actual left remainder, child, and right remainder
with their successive stores. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeCappedWaitingScan

open scoped NNReal
open NativeColdIntervals (Range)
open NativeColdOrder (Acc Item Service hot length)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdPivot (Directory)
open NativeClockMachine (Frame)
open NativeGapRelease (Children bank)
open NativeClockGaps (Anchors)
open NativeCappedWaitingPotential (unit total atCap)
open NativeCappedEffects (Band)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I M : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {zone : Range h}
variable (bands : NativeColdBands.Children zone m) (c : Children G pts m) (f : Frame w)

structure Drop (s t : State A T full h) : Prop where
  keys : ∀a,t.store.machine.key a≤s.store.machine.key a
  reached : t.store.machine.reached=s.store.machine.reached

theorem Drop.id (s : State A T full h) : Drop s s := ⟨fun _ => le_rfl,rfl⟩
theorem Drop.then {s t u : State A T full h} (a : Drop s t) (b : Drop t u) : Drop s u :=
  ⟨fun x => (b.keys x).trans (a.keys x),b.reached.trans a.reached⟩

theorem Drop.capped {s t : State A T full h} (d : Drop s t) (f : Frame w) (a : A) : atCap f t a≤atCap f s a :=
  min_le_min (d.keys a) le_rfl

def balance (s : Acc A T full h m M) := total bands c (atCap f s.state) w f.nominal s.reverse + bank c w s.opened

structure Move (scope : Fin (m+1) → Prop) (credit : ℝ) (s t : Acc A T full h m M) : Prop where
  drop : Drop s.state t.state
  outside : ∀x,¬scope x → t.opened.get x=s.opened.get x
  paid : balance bands c f t≤balance bands c f s+credit

theorem stay (scope : Fin (m+1) → Prop) (credit : ℝ) (nn : 0≤credit) (s : Acc A T full h m M) :
    Move bands c f scope credit s s := ⟨Drop.id _,fun _ _ => rfl,le_add_of_nonneg_right nn⟩

variable (serve : Service A T full h m M) (visits : ∀i memo state,Drop state (serve.visit i memo state).1)
include visits in
theorem child (i : Fin (m+1)) (memo : M) (s : Acc A T full h m M) :
    Move bands c f (fun _ => False) 0 s (hot serve i memo s) := by
  have drop := visits i memo s.state
  refine ⟨drop,fun _ _ => rfl,?_⟩
  have previous := NativeCappedWaitingPotential.mono bands c (drop.capped f) (le_refl f.nominal) (w:=w) s.reverse
  unfold balance hot
  cases taken : (serve.visit i memo s.state).2 with
  | none => simpa only [taken,add_zero] using add_le_add_left previous (bank c w s.opened)
  | some a => simpa only [taken,total,List.map_cons,List.sum_cons,NativeCappedWaitingPotential.value,zero_add,add_zero] using add_le_add_left previous (bank c w s.opened)

variable [DecidableEq A] (slots : Handles A h) (leaders : Array (Index h)) (d : Directory h m)
variable (indexed : ∀i,d.bounds.get i=bands.row i)
include indexed visits in
theorem scan (fuel : Nat) (i j : Fin (m+1)) (ord : i.val≤j.val) (a : Acc A T full h m M)
    (cold : ∀x,Band i j x → a.opened.get x=false) (enough : length (bands.span i j ord)≤fuel)
    (started : ∀x,a.state.store.machine.reached (c.anchor.get x)≤f.nominal+w) :
    Move bands c f (Band i j) (unit c (atCap f a.state) w f.nominal i j) a
      (NativeCappedSweep.scan (NativeColdForce.step slots leaders c d f) d serve fuel (bands.span i j ord) a) := by
  induction fuel generalizing i j a with
  | zero => unfold length at enough;omega
  | succ fuel ih =>
    let r := bands.span i j ord
    let step_ := NativeColdForce.step (T:=T) (g:=full) slots leaders c d f
    let out := step_ r a.opened a.state
    change length r≤fuel+1 at enough
    change Move bands c f (Band i j) _ a (NativeCappedSweep.scan step_ d serve (fuel+1) r a)
    have flags : NativeCappedMarks.Flags a.opened out := (NativeCappedMarks.actual slots c d f leaders r a.opened a.state).2
    have drops := NativeCappedKeyDrops.step slots c d f leaders r a.opened a.state
    have drop : Drop a.state out.physical := ⟨drops.keys,drops.reached⟩
    have previous := NativeCappedWaitingPotential.mono bands c (drop.capped f) (le_refl f.nominal) (w:=w) a.reverse
    cases picked : out.pivot with
    | none =>
      simp only [NativeCappedMarks.Flags,picked] at flags
      simp only [NativeCappedSweep.scan,show (step_ r a.opened a.state).pivot=none from picked]
      refine ⟨drop,fun x _ => congrArg (·.get x) flags,?_⟩
      have smaller := max_le_max (le_refl (0:ℝ)) (sub_le_sub_right (add_le_add
        (min_le_min (drop.capped f (c.anchor.get i)) (drop.capped f (c.anchor.get j))) (le_refl w)) f.nominal)
      change unit c (atCap f out.physical) w f.nominal i j≤unit c (atCap f a.state) w f.nominal i j at smaller
      change total bands c (atCap f out.physical) w f.nominal (.cold (bands.span i j ord)::a.reverse)+bank c w out.opened≤_
      rw [flags];simp only [total,List.map_cons,List.sum_cons,NativeCappedWaitingPotential.span,balance] at previous ⊢
      linarith
    | some p =>
      simp only [NativeCappedMarks.Flags,picked] at flags
      let k := p.index
      let sub := d.bounds.get k
      have eqSub : sub=bands.row k := indexed k
      have within_ := NativeColdForce.position slots leaders c d f r a.opened a.state picked
      obtain ⟨ik,kj⟩ := (NativeCappedBands.members bands i j k ord).mp (eqSub ▸ within_)
      let start : Acc A T full h m M := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      have same (x : Fin (m+1)) (ne : x≠k) : start.opened.get x=a.opened.get x := by
        change out.opened.get x=_;rw [flags.2,NativeCappedMarks.get,ite_eq_right ne]
      let left := if yes : r.first.val<sub.first.val then NativeCappedSweep.scan step_ d serve fuel (NativeColdIntervals.left r sub yes) start else start
      have short := NativeColdOrder.excludes r sub within_
      have left_ : Move bands c f (fun x => i.val≤x.val ∧ x.val<k.val) (NativeCappedWaitingBirth.left c w k) start left := by
        dsimp only [left];split
        · rename_i yes
          obtain ⟨u,iu,adj,e⟩ := NativeCappedBands.left bands i k j ik kj (eqSub ▸ yes)
          have eq : NativeColdIntervals.left r sub yes=bands.span i u iu := by simpa only [sub,indexed] using e
          have strict (x : Fin (m+1)) (h : Band i u x) : x.val<k.val := by have h_:=h.2;omega
          have prior (x : Fin (m+1)) (h : Band i u x) : start.opened.get x=false :=
            (same x (fun a => (strict x h).ne (congrArg Fin.val a))).trans (cold x ⟨h.1,(strict x h).le.trans kj⟩)
          have end_ : Band i j u := ⟨iu,(strict u ⟨iu,le_rfl⟩).le.trans kj⟩
          have payment := NativeCappedWaitingBirth.preceding c slots leaders d f r a.opened a.state picked started i u adj (cold u end_)
          have shorter := short.1 yes;rw [eq] at shorter ⊢
          have move := ih i u iu start prior (by omega) (fun x => (congrFun drop.reached _).le.trans (started x))
          exact ⟨move.drop,fun x miss => move.outside x (fun h => miss ⟨h.1,strict x h⟩),move.paid.trans (add_le_add_right ((NativeCappedWaitingPotential.cheaper c _ _ w f.nominal i u (fun _ => min_le_left ..)).trans payment) _)⟩
        · exact stay bands c f _ _ (NativeCappedWaitingBirth.left_nonneg c f.positive.le k) start
      let mid := hot serve k (serve.first p) left
      have served := child bands c f serve visits k (serve.first p) left
      have first := drop.then (left_.drop.then served.drop)
      let right := if yes : sub.last.val<r.last.val then NativeCappedSweep.scan step_ d serve fuel (NativeColdIntervals.right r sub yes) mid else mid
      have right_ : Move bands c f (fun x => k.val<x.val ∧ x.val≤j.val) (NativeCappedWaitingBirth.right c w k) mid right := by
        dsimp only [right];split
        · rename_i yes
          obtain ⟨u,uj,adj,e⟩ := NativeCappedBands.right bands i k j ik kj (eqSub ▸ yes)
          have eq : NativeColdIntervals.right r sub yes=bands.span u j uj := by simpa only [sub,indexed] using e
          have strict (x : Fin (m+1)) (h : Band u j x) : k.val<x.val := by have h_:=h.1;omega
          have prior (x : Fin (m+1)) (h : Band u j x) : mid.opened.get x=false := by
            change left.opened.get x=false
            rw [left_.outside x (fun b => (strict x h).asymm b.2),same x (fun e => (strict x h).ne (congrArg Fin.val e.symm))]
            exact cold x ⟨ik.trans (strict x h).le,h.2⟩
          have end_ : Band i j u := ⟨ik.trans (strict u ⟨le_rfl,uj⟩).le,uj⟩
          have payment := NativeCappedWaitingBirth.following c slots leaders d f r a.opened a.state picked started u j adj.symm (cold u end_)
          have later := left_.drop.then served.drop
          have cheaper : unit c (atCap f mid.state) w f.nominal u j≤unit c (atCap f out.physical) w f.nominal u j :=
            max_le_max le_rfl (sub_le_sub_right (add_le_add (min_le_min (later.capped f _) (later.capped f _)) (le_refl w)) _)
          have shorter := short.2 yes;rw [eq] at shorter ⊢
          have move := ih u j uj mid prior (by omega) (fun x => (congrFun first.reached _).le.trans (started x))
          exact ⟨move.drop,fun x miss => move.outside x (fun h => miss ⟨strict x h,h.2⟩),move.paid.trans (add_le_add_right (cheaper.trans ((NativeCappedWaitingPotential.cheaper c _ _ w f.nominal u j (fun _ => min_le_left ..)).trans payment)) _)⟩
        · exact stay bands c f _ _ (NativeCappedWaitingBirth.right_nonneg c f.positive.le k) mid
      simp only [NativeCappedSweep.scan,show (step_ r a.opened a.state).pivot=some p from picked]
      change Move bands c f (Band i j) _ a right
      refine ⟨first.then right_.drop,?_,?_⟩
      · intro x outside
        rw [right_.outside x (fun h => outside ⟨ik.trans h.1.le,h.2⟩)]
        change left.opened.get x=_
        rw [left_.outside x (fun h => outside ⟨h.1,h.2.le.trans kj⟩)]
        exact same x (fun eq => outside (eq ▸ ⟨ik,kj⟩))
      · have money := NativeCappedWaitingBirth.cash c w a.opened k flags.1
        have atStart : balance bands c f start+NativeCappedWaitingBirth.left c w k+NativeCappedWaitingBirth.right c w k≤balance bands c f a := by
          change _+bank c w out.opened+_+_≤_+_
          rw [flags.2];linarith
        have l := left_.paid
        have b : balance bands c f mid≤balance bands c f left+0 := served.paid
        have r_ := right_.paid
        linarith [NativeCappedWaitingPotential.unit_nonneg c (atCap f a.state) w f.nominal i j]

end UndirectedSSSP.NativeCappedWaitingScan
