import NativeFinishRoster
import Mathlib.Logic.Equiv.Fin.Basic
import NativeAssignedWeightedSlots

/-! Split an exterior transition into its two endpoint reserves and
the actual DFS gaps between their child indices. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedOuterGaps
open scoped NNReal
open NativeFinishResult (Result)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
variable {n : Nat}

def cuts (lo : Fin (n+1)) : Fin (n+1)→List (Fin n) := Fin.induction []
  (fun i xs => if lo≤i.castSucc then i::xs else xs)

theorem empty (lo hi : Fin (n+1)) (before : hi≤lo) : cuts lo hi=[] := by
  induction hi using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have low : j.castSucc<lo := Fin.castSucc_lt_succ.trans_le before
    simp only [cuts,Fin.induction_succ,ite_eq_right (not_le.mpr low)]
    exact ih low.le

theorem elapsed (time : Fin (n+1)→ℝ) (lo hi : Fin (n+1)) (before : lo≤hi) :
    ((cuts lo hi).map (fun i => time i.castSucc-time i.succ)).sum=time lo-time hi := by
  induction hi using Fin.induction with
  | zero => obtain rfl : lo=0 := Fin.ext (Nat.eq_zero_of_le_zero before);simp [cuts]
  | succ j ih =>
    rcases eq_or_lt_of_le before with rfl|lt
    · simp [empty _ _ le_rfl]
    · have prior : lo≤j.castSucc := Nat.lt_succ_iff.mp lt
      change ((if lo≤j.castSucc then j::cuts lo j.castSucc else cuts lo j.castSucc).map _).sum=_
      rw [ite_eq_left prior,List.map_cons,List.sum_cons,ih prior]
      ring

variable {N d : Nat} {V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors (Fin N) V}
  {within : Fin d→Fin N→Prop} {arc : Fin d→Fin d→Prop} {mass cutoff : ℝ} {reserve : Fin d→ℝ}
  (f : Result G pts d within arc mass cutoff reserve)
local notation "n0" => d-1
local notation "domain" => Fin ((n0+1)+n0)
local notation "a" => (Fin.castAdd n0)
local notation "b" => (Fin.natAdd (n0+1))

def fees : domain→ℝ := Fin.addCases f.clock.reserve.get (fun i => (f.clock.between i).cost)
def issued (lo hi : Fin (d-1+1)) : List domain :=
  a lo :: a hi :: (cuts lo hi).map b

theorem positive (x : domain) : 0≤fees f x := by
  induction x using Fin.addCases with
  | left i => simpa only [fees,Fin.addCases_left] using f.clock.nonnegative i
  | right i => simpa only [fees,Fin.addCases_right] using NativeCertificateTrace.nonneg (f.clock.between i)

theorem priced (lo hi : Fin (d-1+1)) (order : lo≤hi) :
    ((issued lo hi).map (fees f)).sum=f.clock.reserve.get lo+(f.stamps.get lo-f.stamps.get hi)+f.clock.reserve.get hi := by
  unfold issued fees
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,Fin.addCases_left,Fin.addCases_right,f.quoted]
  rw [elapsed f.stamps.get lo hi order]
  ring

theorem once (nonneg : ∀i,0≤reserve i) (fund : (∑i,reserve i)≤mass) :
    (∑i : domain,fees f i)≤7*mass+2*cutoff*d := by
  let pick (i : Fin (d-1+1)) := (f.order.get i).1
  have inj : Function.Injective pick := NativeFinishRoster.injective f
  have arms : (∑i : Fin (d-1+1),f.clock.reserve.get i)≤mass := by
    have eq : (∑i : Fin (d-1+1),f.clock.reserve.get i)=∑i : Fin (d-1+1),reserve (pick i) :=
      Finset.sum_congr rfl (fun i _ => f.charged i)
    rw [eq]
    apply le_trans _ fund
    exact Finset.sum_le_sum_of_injOn pick inj.injOn (Finset.subset_univ _) (fun _ _ => le_rfl) (fun j _ _ => nonneg j)
  have splitting {u v : Nat} (w : Fin (u+v)→ℝ) : (∑i,w i)=(∑i,w (Fin.castAdd v i))+(∑i,w (Fin.natAdd u i)) := by
    rw [Fintype.sum_equiv finSumFinEquiv.symm w fun i => w (finSumFinEquiv.toFun i)]
    · apply Fintype.sum_sum_type
    · intro x
      simp
  rw [splitting (u:=d-1+1) (v:=d-1) (fees f)]
  simp only [fees,Fin.addCases_left,Fin.addCases_right]
  linarith only [arms,f.budget]

end UndirectedSSSP.NativeAssignedOuterGaps
