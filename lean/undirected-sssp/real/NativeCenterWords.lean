import NativeLocalCenters

/-! Number the short physical occurrences of an atom before its private
shoulders and inherited stub links. A selected contiguous itinerary
automatically satisfies the local distortion hypothesis. -/

noncomputable section

namespace UndirectedSSSP.NativeCenterWords

open scoped NNReal
open NativeLocalCenters
open NativeRoles (Address)
open NativeSelectedPaths (graph)
open OriginalOutput (IsDistance)
open LocalArms (Uses Price physical)

variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q → Address n} {K factor : ℝ≥0}

def short (ε : ℝ) (rate cap : ℝ≥0) (rows : List (Occurrence g ports factor)) :=
  rows.filter fun e => decide (rate * NativeDemandWords.support g ε factor e.demand < cap)

theorem short_exact (ε : ℝ) (rate cap : ℝ≥0) (rows : List (Occurrence g ports factor))
    (e : Occurrence g ports factor) :
    e ∈ short ε rate cap rows ↔ e ∈ rows ∧ rate * NativeDemandWords.support g ε factor e.demand < cap := by
  simp [short]

private def mark (xs : Vector Bool q) (e : Occurrence g ports factor) :=
  (xs.set e.fromPort.val true e.fromPort.isLt).set e.toPort.val true e.toPort.isLt

private theorem mark_get (xs : Vector Bool q) (e : Occurrence g ports factor) (i : Fin q) :
    (mark xs e).get i = true ↔ i=e.fromPort ∨ i=e.toPort ∨ xs.get i=true := by
  change ((xs.set e.fromPort.val true e.fromPort.isLt).set e.toPort.val true e.toPort.isLt)[i.val] = true ↔ _
  simp only [Vector.getElem_set,Fin.val_inj]
  by_cases a : e.fromPort = i
  · subst i
    simp
  · by_cases b : e.toPort = i
    · subst i
      simp
    · simp [a,b,Ne.symm a,Ne.symm b]
      rfl

private theorem marks_get (rows : List (Occurrence g ports factor)) (xs : Vector Bool q) (i : Fin q) :
    (rows.foldl mark xs).get i = true ↔ xs.get i=true ∨ ∃ e ∈ rows, i=e.fromPort ∨ i=e.toPort := by
  induction rows generalizing xs with
  | nil => simp
  | cons e rest ih =>
    rw [List.foldl_cons,ih,mark_get]
    simp only [List.mem_cons]
    aesop

def activeMask (rows : List (Occurrence g ports factor)) : Vector Bool q :=
  rows.foldl mark (Vector.replicate q false)

theorem activeMask_exact (rows : List (Occurrence g ports factor)) (i : Fin q) :
    (activeMask rows).get i = true ↔ ∃ e ∈ rows, i=e.fromPort ∨ i=e.toPort := by
  rw [activeMask,marks_get]
  have read : (Vector.replicate q false).get i = false := Vector.getElem_replicate i.isLt
  simp [read]

def active (rows : List (Occurrence g ports factor)) : List (Fin q) :=
  (List.finRange q).filter fun i => (activeMask rows).get i

theorem active_exact (rows : List (Occurrence g ports factor)) (i : Fin q) :
    i ∈ active rows ↔ ∃ e ∈ rows, i=e.fromPort ∨ i=e.toPort := by
  simp [active,activeMask_exact]

def plan (one : 1 ≤ K) (ε : ℝ) (selectedShort : List (Occurrence g ports factor))
    (stubs : List (Defining g ports K)) : List (Link g ports K) :=
  selectedShort.map (Occurrence.link one ε) ++ (active selectedShort).map (shoulder one) ++
    stubs.map Defining.link

theorem plan_size (one : 1 ≤ K) (ε : ℝ) (rate cap : ℝ≥0) (rows : List (Occurrence g ports factor))
    (stubs : List (Defining g ports K)) :
    (plan one ε (short ε rate cap rows) stubs).length ≤ rows.length + q + stubs.length := by
  have sb : (short ε rate cap rows).length ≤ rows.length := List.length_filter_le ..
  have ab : (active (short ε rate cap rows)).length ≤ q :=
    (List.length_filter_le ..).trans_eq List.length_finRange
  simp only [plan,List.length_append,List.length_map]
  omega

def rowId (one : 1 ≤ K) (ε : ℝ) (rows : List (Occurrence g ports factor))
    (stubs : List (Defining g ports K)) (i : Fin rows.length) : Fin (plan one ε rows stubs).length :=
  ⟨i.val, by simp only [plan,List.length_append,List.length_map]; omega⟩

theorem get_row (one : 1 ≤ K) (ε : ℝ) (rate : ℝ≥0) (rows : List (Occurrence g ports factor))
    (stubs : List (Defining g ports K)) (i : Fin rows.length) :
    (edges rate (plan one ε rows stubs)).get (rowId one ε rows stubs i) =
      ⟨number (center rows[i].fromPort),number (center rows[i].toPort),
        rate*NativeDemandWords.support g ε factor rows[i].demand⟩ := by
  rw [edges_get]
  change (((rows.map (Occurrence.link one ε) ++ _) ++ _)[i.val]).edge rate = _
  rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simp),List.getElem_map]
  rfl

theorem numbered_incidence (one : 1 ≤ K) (ε : ℝ) (rate : ℝ≥0) (rows : List (Occurrence g ports factor))
    (stubs : List (Defining g ports K)) (i : Fin rows.length) :
    Uses (edges rate (plan one ε rows stubs)) (number (center rows[i].fromPort)) (rowId one ε rows stubs i)
      (number (center rows[i].toPort)) := by
  refine ⟨_,rfl,rfl,Or.inl ⟨?_,?_⟩⟩ <;> rw [get_row]

private theorem segment (one : 1≤K) (ε : ℝ) (factor rate : ℝ≥0)
    (rows : List (Occurrence g ports factor)) (stubs : List (Defining g ports K))
    (dist : Fin n → ℝ≥0) (v : Nat → Fin q) (ids : Nat → Fin rows.length) (N : Nat)
    (occurs : ∀ i < N, (rows[ids i]).fromPort = v i ∧ (rows[ids i]).toPort = v (i+1) ∧
      NativeDemandWords.Selected g dist factor (rows[ids i]).demand)
    (start len : Nat) (within : start+len≤N) :
    ∃ w a, Nonempty (NativeDemandWords.Trace g dist ε factor (ports (v start)) (ports (v (start+len))) w a) ∧
      RadialPaths.total (fun i => Price (edges rate (plan one ε rows stubs)) (rowId one ε rows stubs (ids i))) start len = (rate:ℝ)*a := by
  induction len with
  | zero =>
    exact ⟨0,0,⟨.nil _⟩,by simp [RadialPaths.total]⟩
  | succ len ih =>
    obtain ⟨w,a,⟨prior⟩,total⟩ := ih (by omega)
    let r : Occurrence g ports factor := rows.get (ids (start+len))
    obtain ⟨fromPort,toPort,selected⟩ := occurs (start+len) (by omega)
    have tail : r.demand.tail = ports (v (start+len)) := r.fromRole.symm.trans (congrArg ports fromPort)
    have head : r.demand.head = ports (v (start+(len+1))) := r.toRole.symm.trans (congrArg ports toPort)
    refine ⟨_,_,⟨head ▸ NativeDemandWords.Trace.snoc r.demand selected prior tail⟩,?_⟩
    rw [RadialPaths.total,total,Price,get_row]
    simp [NNReal.coe_add,NNReal.coe_mul,mul_add,r]

section Geometry

variable (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost)
    (hk : 0 < k) (d : Nat) (hd : 0 < d) (G A M : ℝ≥0) (H : ℝ) (scale : ℝ≥0 → ℝ≥0)
local notation "geom" => HardeningPipeline.geometry p pos hk d hd G A M scale

/-- The ordinary inward/outward compiler lifts a selected sequence from
its actual native inlet, preserves every local row ordinal, and treats
parallel occurrences independently. Its MST forest is built from the
numbered atom. -/
theorem emitted (one : 1≤K) (ε : ℝ) (factor rate : ℝ≥0)
    (rows : List (Occurrence geom ports factor)) (stubs : List (Defining geom ports K))
    (dist : Fin n → ℝ≥0) (large : 1≤H) (ratio : ∀ w, (scale w : ℝ) = (w : ℝ)/(2*H))
    (parameters : (NativeGrouping.hardeningInput (HardeningPipeline.edges es)
      (geom).stage.old.label k d hd G A M H).Constants)
    (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (marked : Fin (q+q) → Bool) (atLeastTwo : 2 ≤ q+q)
    (size : 4*distortion d K*(((q+q)-1:Nat):ℝ) ≤ ((q+q:Nat):ℝ)^3)
    (exponent : Nat) (positive : 0<exponent)
    (wide : 8*distortion d K*(LocalArms.height (edges rate (plan one ε rows stubs)) (OriginalLocal.forest (edges rate (plan one ε rows stubs)) marked):ℝ) ≤ (2:ℝ)^exponent)
    (v : Nat → Fin q) (ids : Nat → Fin rows.length) (N : Nat)
    (occurs : ∀ i < N, (rows[ids i]).fromPort = v i ∧ (rows[ids i]).toPort = v (i+1) ∧
      NativeDemandWords.Selected geom dist factor (rows[ids i]).demand) :
    let f := OriginalLocal.forest (edges rate (plan one ε rows stubs)) marked
    let mac := LocalAdmission.macroRow (edges rate (plan one ε rows stubs)) f
    LocalWords.Emits (edges rate (plan one ε rows stubs)) (NativeGrid.mesh (edges rate (plan one ε rows stubs)) (LocalAdmission.radii (edges rate (plan one ε rows stubs)) f) mac exponent positive) mac
      (fun i => number (center (v i))) (fun i => rowId one ε rows stubs (ids i)) 0 N := by
  apply LocalWords.protected_word (OwnerForest.minimal (OriginalLocal.covered (edges rate (plan one ε rows stubs))) marked)
    atLeastTwo exponent positive (C := distortion d K) (by unfold distortion; positivity) size wide
  · intro i within
    obtain ⟨tail,head,_⟩ := occurs i within
    simpa only [tail,head] using numbered_incidence one ε rate rows stubs (ids i)
  · intro start len within cost path
    obtain ⟨_,_,⟨trace⟩,total⟩ := segment one ε factor rate rows stubs dist v ids N occurs
      start len within
    rw [total]
    exact quasigeodesic p pos hk d hd G A M H scale large ratio parameters dist metric ε factor rate
      (plan one ε rows stubs) trace path

end Geometry
end UndirectedSSSP.NativeCenterWords
