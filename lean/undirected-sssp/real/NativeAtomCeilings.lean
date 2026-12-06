import NativeAtomClock

/-! A finite cap for an infinite-gate atom is computed from its own
natural operations and defining links. All its internal operations are
short, and every active shoulder is paid by a genuine short incidence. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomCeilings
open scoped NNReal
open NativeLocalCenters (Occurrence Defining Link shoulder)
open NativeAtomPorts (Atom)
open NativeRoles (Address)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}

private theorem term {A : Type*} (f : A→ℝ≥0) (xs : List A) (x : A) (present : x∈xs) :
    f x≤(xs.map f).sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp present with rfl|next
    · exact le_add_of_nonneg_right zero_le
    · exact (ih next).trans (le_add_of_nonneg_left zero_le)

def rowMass (ε : ℝ≥0) (a : Atom g ports K factor) :=
  (a.rows.map (fun e => NativeDemandWords.support g ε factor e.demand)).sum

def stubMass (a : Atom g ports K factor) := (a.stubs.map Defining.cost).sum

def ceiling (ε : ℝ≥0) (a : Atom g ports K factor) : ℝ≥0 :=
  1+(ε/5)*(rowMass ε a+stubMass a)

theorem positive (ε : ℝ≥0) (a : Atom g ports K factor) : 0<ceiling ε a := by
  unfold ceiling
  positivity

theorem row (ε : ℝ≥0) (a : Atom g ports K factor) (e : Occurrence g ports factor) (present : e∈a.rows) :
    (ε/5)*NativeDemandWords.support g ε factor e.demand<ceiling ε a := by
  have h := term (fun e : Occurrence g ports factor => NativeDemandWords.support g ε factor e.demand) a.rows e present
  have larger : rowMass ε a≤rowMass ε a+stubMass a := le_add_of_nonneg_right zero_le
  have paid := mul_le_mul_of_nonneg_left (h.trans larger) (show (0:ℝ≥0)≤ε/5 from zero_le)
  exact paid.trans_lt (lt_add_of_pos_left _ (by norm_num : (0:ℝ≥0)<1))

theorem stub (ε : ℝ≥0) (a : Atom g ports K factor) (e : Defining g ports K) (present : e∈a.stubs) :
    (ε/5)*e.cost<ceiling ε a := by
  have h := term Defining.cost a.stubs e present
  have larger : stubMass a≤rowMass ε a+stubMass a := le_add_of_nonneg_left zero_le
  have paid := mul_le_mul_of_nonneg_left (h.trans larger) (show (0:ℝ≥0)≤ε/5 from zero_le)
  exact paid.trans_lt (lt_add_of_pos_left _ (by norm_num : (0:ℝ≥0)<1))

theorem all_short (ε : ℝ≥0) (a : Atom g ports K factor) : a.shortRows ε (ceiling ε a)=a.rows := by
  unfold Atom.shortRows NativeCenterWords.short
  apply List.filter_eq_self.mpr
  intro e present
  exact decide_eq_true (row ε a e present)

theorem shoulder_paid (one : 1≤K) (ε cap : ℝ≥0) (a : Atom g ports K factor)
    (i : Fin q) (active : i∈NativeCenterWords.active (a.shortRows ε cap)) :
    (ε/5)*(shoulder one i : Link g ports K).cost<cap := by
  obtain ⟨e,short,side⟩ := (NativeCenterWords.active_exact _ i).mp active
  have small := ((NativeCenterWords.short_exact ..).mp short).2
  rcases side with rfl|rfl
  · exact (mul_le_mul_of_nonneg_left (Occurrence.link one (ε:ℝ) e).leftPaid (show (0:ℝ≥0)≤ε/5 from zero_le)).trans_lt small
  · exact (mul_le_mul_of_nonneg_left (Occurrence.link one (ε:ℝ) e).rightPaid (show (0:ℝ≥0)≤ε/5 from zero_le)).trans_lt small

theorem plan (one : 1≤K) (ε cap D : ℝ≥0) (a : Atom g ports K factor) (oneD : 1≤D)
    (stubs : ∀e∈a.stubs,(ε/5)*e.cost≤D*cap) (e : Link g ports K) (present : e∈a.plan one ε cap) :
    (ε/5)*e.cost≤D*cap := by
  have cap_le : cap≤D*cap := le_mul_of_one_le_left' oneD
  rcases List.mem_append.mp present with old|stub
  · rcases List.mem_append.mp old with row|shoulder
    · obtain ⟨f,short,rfl⟩ := List.mem_map.mp row
      exact (((NativeCenterWords.short_exact ..).mp short).2.le).trans cap_le
    · obtain ⟨i,active,rfl⟩ := List.mem_map.mp shoulder
      exact (shoulder_paid one ε cap a i active).le.trans cap_le
  · obtain ⟨f,saved,rfl⟩ := List.mem_map.mp stub
    exact stubs f saved

end UndirectedSSSP.NativeAtomCeilings
