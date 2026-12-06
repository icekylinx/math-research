import NativeLocalQuotientParent

/-! Construct all physical local owners and arm bottlenecks without a
multi-source frontier rescan. The marked quotient is solved by two
handled passes. Undoing the identification traverses the original row
numbers from the separate pivot seeds and writes one dense record per
vertex. The complete numerical table agrees with the reference owner
and radius used in the ordinary shortest-word proof. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalFastOwners

open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected Walk Dart tail head)
open ReferenceFineMetrics (Entry Trail)
open LocalArms (Uses Datum Arm)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)

abbrev marked := (NativeLocalPivots.bits es conn s).get
abbrev quotient := ReferenceMarkedForest.firstGraph es (marked es conn s) s
abbrev connected := ReferenceMarkedForest.first_connected es (marked es conn s) s conn

def ids := (NativeTwoPass.run (quotient es conn s) (connected es conn s)).kept

theorem retained (i : Fin m) : i∈ids es conn s ↔ i∈NativeLocalQuotientParent.selected es conn s :=
  (NativeTwoPass.correct _ _ i).trans (HandledPrimMST.exact_forest _ _ i).symm

theorem reaches (x : Fin n) : ∃ r,marked es conn s r=true ∧ Walk (OriginalLocal.tagged es) (ids es conn s) x r :=
  ReferenceMarkedForest.stops_at_mark es (marked es conn s) s (NativeLocalPivots.pivot_source es conn s)
    (NativeTwoPass.spanning (quotient es conn s) (connected es conn s)
      (ReferenceMarkedForest.initialNumber (marked es conn s) s x) (ReferenceMarkedForest.initialNumber (marked es conn s) s s)) rfl x rfl

def records : Vector (Entry n m) n :=
  let slots := ReferenceFineMetrics.table es (ids es conn s) (marked es conn s)
  let fallback : Entry n m := ReferenceFineMetrics.seed ⟨⟨s,none,0⟩,s⟩
  slots.map (fun p => p.getD fallback)

theorem recorded (x : Fin n) :
    let row := (records es conn s).get x
    row.item.record.site=x ∧ ∃ vs edges,Trail es (ids es conn s) (marked es conn s) row vs edges ∧ vs.Nodup := by
  obtain ⟨r,hit⟩ := ReferenceFineMetrics.table_complete es (ids es conn s) (marked es conn s) (reaches es conn s) x
  have named : (records es conn s).get x=r := by
    unfold records
    rw [show ((ReferenceFineMetrics.table es (ids es conn s) (marked es conn s)).map
        (fun p => p.getD (ReferenceFineMetrics.seed (⟨⟨s,none,0⟩,s⟩ : HardHosts.Item n m)))).get x=_ from Vector.getElem_map _ x.isLt]
    rw [show (ReferenceFineMetrics.table es (ids es conn s) (marked es conn s))[x.val]=some r from hit]
    rfl
  dsimp only
  rw [named]
  exact (ReferenceFineMetrics.table_read hit).2

private theorem use_dart {x y : Fin n} {i : Fin m} (inc : Uses es x i y) :
    ∃d : Dart m,d.1=i ∧ tail (OriginalLocal.tagged es) d=x ∧ head (OriginalLocal.tagged es) d=y := by
  obtain ⟨r,read,_,ways⟩ := inc
  obtain rfl := Option.some.inj read
  rcases ways with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨(i,false),rfl,a,b⟩
  · exact ⟨(i,true),rfl,b,a⟩

private theorem reverse {keep : List (Fin m)} {x y : Fin n} (p : Walk (OriginalLocal.tagged es) keep x y) :
    Walk (OriginalLocal.tagged es) keep y x := by
  apply Kruskal.reverse_path _ p
  rintro u v ⟨⟨i,b⟩,mem,a,c⟩
  exact ⟨(i,!b),mem,by cases b <;> exact c,by cases b <;> exact a⟩

private theorem slow_walk {x : Fin n} {d : Datum n} (arm : Arm (NativeLocalArmBounds.forest es conn s) x d) :
    Walk (OriginalLocal.tagged es) (NativeLocalQuotientParent.selected es conn s) x d.owner := by
  induction arm with
  | stop => exact .nil _
  | @step x y i v parent _ ih =>
    obtain ⟨u,id,src,dst⟩ := use_dart es ((NativeLocalArmBounds.forest es conn s).incidence parent)
    exact .cons ⟨u,id.symm ▸ NativeLocalQuotientParent.parent es conn s parent,src,dst⟩ ih

private theorem to_reference {r vs ds} (t : Trail es (ids es conn s) (marked es conn s) r vs ds) :
    Trail es (NativeLocalQuotientParent.selected es conn s) (marked es conn s) r vs ds := by
  induction t with
  | root x h => exact .root x h
  | step _ inc kept away ih => exact .step ih inc ((retained es conn s _).mp kept) away

private theorem fast_walk {r vs ds} (t : Trail es (NativeLocalQuotientParent.selected es conn s) (marked es conn s) r vs ds) :
    Walk (OriginalLocal.tagged es) (NativeLocalQuotientParent.selected es conn s) r.item.host r.item.record.site := by
  induction t with
  | root => exact .nil _
  | @step p vs ds x i _ row kept _ ih =>
    obtain ⟨u,id,a,b⟩ := use_dart es row
    exact ih.append (.cons ⟨u,id.symm ▸ kept,a,b⟩ (.nil _))

private theorem cheap_walk {r vs ds} (t : Trail es (ids es conn s) (marked es conn s) r vs ds) :
    Path (Bottleneck.Below (LocalArms.physical es) (r.radius:ℝ)) r.item.record.site r.item.host := by
  induction t with
  | root => exact .nil _
  | @step p vs ds x i _ row kept _ ih =>
    have lower : (p.radius:ℝ)≤((ReferenceFineMetrics.child es p x i).radius:ℝ) :=
      by exact_mod_cast le_max_left p.radius (es.get i).weight
    have step : ((es.get i).weight:ℝ)≤((ReferenceFineMetrics.child es p x i).radius:ℝ) :=
      by exact_mod_cast le_max_right p.radius (es.get i).weight
    exact .cons ⟨_,⟨i,row.reverse,rfl⟩,step⟩ (ih.mono (fun ⟨w,arc,h⟩ => ⟨w,arc,h.trans lower⟩))

theorem owner (x : Fin n) : ((records es conn s).get x).item.host=NativeLocalArmBounds.owner es conn s x := by
  let fast := (records es conn s).get x
  obtain ⟨site,vs,edges,trail,_⟩ := recorded es conn s x
  have route := fast_walk es conn s (to_reference es conn s trail)
  rw [site] at route
  exact ReferenceFineMinimax.marked_walk_unique (connected es conn s) trail.marked
    (NativeLocalArmBounds.marked_owner es conn s x) (route.append (slow_walk es conn s (LocalArms.computed _ x)))

theorem radius (x : Fin n) :
    ((records es conn s).get x).radius=LocalAdmission.radii es (NativeLocalArmBounds.forest es conn s) x := by
  let f := NativeLocalArmBounds.forest es conn s
  let row := (records es conn s).get x
  obtain ⟨site,vs,ds,trail,unique⟩ := recorded es conn s x
  let r := LocalAdmission.radii es f x
  have slow := LocalAdmission.arm_below (LocalArms.computed f x)
  change Path (Bottleneck.Below _ (r:ℝ)) x _ at slow
  have fastLe := ReferenceFineMinimax.route_radius_le (connected es conn s) (to_reference es conn s trail) unique
    (bound:=r) (NativeLocalArmBounds.marked_owner es conn s x) (by
      rw [site]
      apply slow.mono
      rintro u v ⟨_,⟨i,inc,rfl⟩,cheap⟩
      exact ⟨i,by exact_mod_cast cheap,inc⟩)
  have prim := OwnerForest.minimal (OriginalLocal.covered es) (marked es conn s)
  have minimized : LocalAdmission.RootMinimal es f := by
    change LocalAdmission.RootMinimal es (NativeLocalEntrance.ownerTree es conn s)
    rw [NativeLocalEntrance.owner_exact]
    exact prim
  have fast := cheap_walk es conn s trail
  rw [site] at fast
  have slowLe := minimized x row.item.host row.radius
    ((NativeLocalArmBounds.rooted es conn s _).mpr trail.marked) row.radius.property fast
  exact le_antisymm fastLe (by exact_mod_cast slowLe)

theorem work : NativeTwoPass.work (quotient es conn s) (connected es conn s)≤
    500*(m+(n+2)*Accounting.bits (NativeTwoPass.budget n)) := by
  let q := (ReferenceMarkedForest.dense (ReferenceMarkedForest.initialName (marked es conn s) s)).size
  have nq : q≤n := (ReferenceMarkedForest.dense _).size_le
  have monotone {u v : Nat} (le : u≤v) : Accounting.bits u≤Accounting.bits v := by
    apply Nat.succ_le_succ
    by_cases zero : u=0
    · simp [zero]
    · apply (Nat.le_log2 (by omega : v≠0)).mpr
      exact (Nat.log2_self_le zero).trans le
  have log := monotone (monotone (show q+2≤n+2 by omega))
  apply (NativeTwoPass.charged _ _).trans
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul (by omega : q+2≤n+2) log) _)

end UndirectedSSSP.NativeLocalFastOwners
