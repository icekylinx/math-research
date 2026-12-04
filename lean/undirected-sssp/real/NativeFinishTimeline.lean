import NativeCertificateGaps
import NativeGapRelease
import Mathlib.Data.Fin.Rev

/-! A physical walk marks precisely the child finishes. The cumulative
walk values at two successive finishes give the price of their actual
graph leg. The child clock reads these same legs in reverse order. -/

noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeFinishTimeline
open scoped NNReal BigOperators
open OriginalOutput (Graph)
open NativeClockGaps (Leg Anchors)
open NativeCertificateTrace (Trace)
open NativeCertificateGaps
open NativeGapRelease (Children)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {points : Anchors A V} {a b : A} {m : Nat}

def stamps : {a b : A} → Trace G points a b → ℝ → List ℝ
  | _,_,.finish _,_ => []
  | _,_,.visit leg rest,time => (time+leg.cost)::stamps rest (time+leg.cost)

theorem stamps_length (p : Trace G points a b) (time : ℝ) : (stamps p time).length=p.visits.length := by
  induction p generalizing time with
  | finish => rfl
  | visit leg rest ih => simp only [stamps,Trace.visits,List.length_cons,ih]

private theorem following_length (p : Trace G points a b) : (Walk.following p).length=p.visits.length := by
  induction p with
  | finish => rfl
  | visit leg rest ih => simp only [Walk.following,Trace.visits,List.length_cons,ih]

theorem internal_length (p : Trace G points a b) : (Walk.internal p).length=p.visits.length-1 := by
  cases p with
  | finish => rfl
  | visit leg rest => exact following_length rest

private theorem following_time (p : Trace G points a b) (time : ℝ) (i : Nat) (ok : i<(Walk.following p).length) :
    ((Walk.following p)[i]).leg.cost=(stamps p time)[i]'(by rwa [stamps_length,←following_length])-
      (time::stamps p time)[i]'(by rw [List.length_cons,stamps_length,←following_length];omega) := by
  induction p generalizing time i with
  | finish => contradiction
  | visit leg rest ih =>
    cases i with
    | zero => change leg.cost=(time+leg.cost)-time;ring
    | succ i =>
      have enough : i<(Walk.following rest).length := Nat.lt_of_succ_lt_succ ok
      exact ih (time+leg.cost) i enough

theorem difference (p : Trace G points a b) (time : ℝ) (i : Nat) (ok : i<(Walk.internal p).length) :
    ((Walk.internal p)[i]).leg.cost=(stamps p time)[i+1]'(by rw [stamps_length];rw [internal_length] at ok;omega)-
      (stamps p time)[i]'(by rw [stamps_length];rw [internal_length] at ok;omega) := by
  cases p with
  | finish => contradiction
  | visit leg rest => exact following_time rest (time+leg.cost) i ok

def array (xs : List B) {k : Nat} (h : xs.length=k) : Vector B k := ⟨xs.toArray,by simpa using h⟩

theorem array_get (xs : List B) {k : Nat} (h : xs.length=k) (i : Fin k) :
    (array xs h).get i=xs[i.val]'(h ▸ i.isLt) := List.getElem_toArray _

private theorem length_gaps (p : Trace G points a b) (hm : p.visits.length=m+1) : (Walk.internal p).length=m := by
  rw [internal_length,hm];omega

private def slot (p : Trace G points a b) (hm : p.visits.length=m+1) (e : Fin m) :=
  (array (Walk.internal p) (length_gaps p hm)).get e

theorem ends (p : Trace G points a b) (hm : p.visits.length=m+1) (e : Fin m) :
    let sites := array p.visits hm
    (slot p hm e).ends=(sites.get e.castSucc,sites.get e.succ) := by
  have h := Walk.ends p
  have left : e.val<((Walk.internal p).map Gap.ends).length := by rw [List.length_map,length_gaps p hm];exact e.isLt
  have right := left
  rw [h] at right
  have eq : ((Walk.internal p).map Gap.ends)[e.val]=(p.visits.zip p.visits.tail)[e.val] := by simp only [h]
  simpa only [slot,array_get,List.getElem_map,List.getElem_zip,List.getElem_tail,Fin.val_castSucc,Fin.val_succ] using eq

def transport {x y u v : A} (leg : Leg G points x y) (hx : x=u) (hy : y=v) : Leg G points u v := hx ▸ hy ▸ leg

theorem transport_cost {x y u v : A} (leg : Leg G points x y) (hx : x=u) (hy : y=v) :
    (transport leg hx hy).cost=leg.cost := by subst u v; rfl

def forward (p : Trace G points a b) (hm : p.visits.length=m+1)
    (reserve : Vector ℝ (m+1)) (nonnegative : ∀i,0≤reserve.get i) : Children G points m :=
  ⟨array p.visits hm,reserve,nonnegative,fun e =>
    let step := slot p hm e
    transport step.leg (congrArg Prod.fst (ends p hm e)) (congrArg Prod.snd (ends p hm e))⟩

private theorem forward_cost (p : Trace G points a b) (hm : p.visits.length=m+1)
    (reserve : Vector ℝ (m+1)) (nonnegative : ∀i,0≤reserve.get i) (e : Fin m) :
    ((forward p hm reserve nonnegative).between e).cost=(slot p hm e).leg.cost := transport_cost ..

theorem flip_get (xs : Vector B k) (i : Fin k) : xs.reverse.get i=xs.get i.rev := by
  change xs.reverse[i.val]=xs[i.rev.val]
  rw [Vector.getElem_reverse]
  congr 1
  change k-1-i.val=k-(i.val+1)
  omega

def reverse (c : Children G points m) : Children G points m :=
  ⟨c.anchor.reverse,c.reserve.reverse,fun i => by rw [flip_get];exact c.nonnegative _,fun e =>
    transport (c.between e.rev).back
      (by rw [flip_get,Fin.rev_castSucc]) (by rw [flip_get,Fin.rev_succ])⟩

theorem reverse_cost (c : Children G points m) (e : Fin m) : ((reverse c).between e).cost=(c.between e.rev).cost :=
  transport_cost ..

/-- A single dense reverse of the finishing representatives. Array
entries carry bidirectional numbered paths. -/
def children (p : Trace G points a b) (hm : p.visits.length=m+1) (reserve : Vector ℝ (m+1)) (hn : ∀i,0≤reserve.get i) :=
  reverse (forward p hm reserve hn)

theorem names (p : Trace G points a b) (hm : p.visits.length=m+1) (reserve : Vector ℝ (m+1)) (hn : ∀i,0≤reserve.get i) :
    (children p hm reserve hn).anchor.toList=p.visits.reverse := by simp [children,reverse,forward,array]

def clock (p : Trace G points a b) (hm : p.visits.length=m+1) (time : ℝ) :=
  (array (stamps p time) ((stamps_length p time).trans hm)).reverse

theorem quoted (p : Trace G points a b) (hm : p.visits.length=m+1) (reserve : Vector ℝ (m+1)) (hn : ∀i,0≤reserve.get i)
    (time : ℝ) (e : Fin m) :
    ((children p hm reserve hn).between e).cost=(clock p hm time).get e.castSucc-(clock p hm time).get e.succ := by
  rw [children,reverse_cost,forward_cost,slot,array_get,clock,flip_get,flip_get,Fin.rev_castSucc,Fin.rev_succ,array_get,array_get]
  exact difference p time e.rev.val _

theorem sum_array (xs : List B) {k : Nat} (size : xs.length=k) (fee : B→ℝ) :
    (∑ i : Fin k,fee ((array xs size).get i))=(xs.map fee).sum := by
  subst k
  have convert (f : Fin xs.length→ℝ) : (List.ofFn f).sum=∑i,f i := by
    rw [List.ofFn_eq_map,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rw [←convert]
  congr 1
  conv_rhs => rw [←List.ofFn_get xs,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact congrArg fee (array_get _ _ _)

theorem budget (p : Trace G points a b) (hm : p.visits.length=m+1) (reserve : Vector ℝ (m+1)) (hn : ∀i,0≤reserve.get i) :
    (∑e : Fin m,((children p hm reserve hn).between e).cost)≤p.cost := by
  simp only [children,reverse_cost,forward_cost,slot]
  rw [show (∑e : Fin m,((array (Walk.internal p) (length_gaps p hm)).get e.rev).leg.cost)=
      ∑e : Fin m,((array (Walk.internal p) (length_gaps p hm)).get e).leg.cost from
    Equiv.sum_comp Fin.revPerm (fun e => ((array (Walk.internal p) (length_gaps p hm)).get e).leg.cost)]
  exact (sum_array _ _ (fun g : Gap G points => g.leg.cost)).le.trans (Walk.cost p)

end UndirectedSSSP.NativeFinishTimeline
