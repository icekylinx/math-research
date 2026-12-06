import SSSP.MultiBox
import RealWeights

/-! A deadline opens a list of handled vertex receipts. Only the distinct
atoms of these receipts get heap visits. A single visit exhausts its atom at
the deadline. The proofs count actual wakes and actual original adjacency
scans and connect sparse visitation to the same global metric. -/
namespace UndirectedSSSP.SparseActivation
open UndirectedSSSP.MultiBox
open UndirectedSSSP.ThresholdCalendar
open UndirectedSSSP.Geometry (cheapest cheapest_spec)
open scoped NNReal
abbrev W := NNReal
variable {V B : Type*} [DecidableEq V] [DecidableEq B]
noncomputable section

def frame (b : B) (cut : W) : Frame B W := ⟨b,cut,true⟩

def serve (adj : V → List (V × W)) (owner : V → B) (cut : W) :
    List B → State V W → State V W
  | [],s => s
  | b::bs,s => serve adj owner cut bs (visit adj owner (frame b cut) s.pending.length s)

def waking (owner : V → B) (released : List V) : List B := (released.map owner).dedup

def slot (adj : V → List (V × W)) (owner : V → B) (cut : W) (released : List V) :=
  serve adj owner cut (waking owner released)

/-- The bank need only return each eligible vertex in a box and only eligible
pending vertices. Its order and the order of its atom handles are arbitrary. -/
def Released (s : State V W) (owner : V → B) (enabled : B → Prop) (cut : W) (rs : List V) :=
  ∀ v, v ∈ rs ↔ v ∈ s.pending ∧ enabled (owner v) ∧ s.label v≤cut

def Needed (adj : V → List (V × W)) (owner : V → B) (d : V → W)
    (s : State V W) (enabled : B → Prop) (cut : W) :=
  ∀ b, enabled b → CrossInput adj owner d (frame b cut) s

private theorem served {adj : V → List (V × W)} {owner : V → B} {seed d : V → W}
    (m : Metric adj seed d) (cut : W) (bs : List B) (s : State V W) (good : CorrectState adj seed d s)
    (valid : ∀ b ∈ bs, CrossInput adj owner d (frame b cut) s) :
    let out := serve adj owner cut bs s
    CorrectState adj seed d out ∧ out.pending ⊆ s.pending ∧
      ∀ x, owner x ∈ bs → d x≤cut → x ∉ out.pending := by
  induction bs generalizing s with
  | nil => exact ⟨good,fun _ h => h,by simp⟩
  | cons b bs ih =>
    let middle := visit adj owner (frame b cut) s.pending.length s
    obtain ⟨proper,sub,due⟩ := visit_correct owner (frame b cut) m _ s good (valid b List.mem_cons_self) le_rfl
    have rest : ∀ b'∈bs, CrossInput adj owner d (frame b' cut) middle := by
      intro b' mem u v w edge tight target diff pending
      exact valid b' (List.mem_cons_of_mem _ mem) edge tight target diff (sub pending)
    obtain ⟨finalGood,more,covers⟩ := ih middle proper rest
    refine ⟨finalGood,fun _ hm => sub (more hm),?_⟩
    intro x active within
    rcases List.mem_cons.mp active with eq | inRest
    · exact fun openX => due x ⟨eq,decide_eq_true within⟩ (more openX)
    · exact covers x inRest within

/-- Every genuinely due vertex in every enabled atom is settled, even when
most atoms have no receipts. A tight suffix can have any number of internal
edges. Crossings were relaxed before the barrier. -/
theorem slot_correct {adj : V → List (V × W)} {owner : V → B} {seed d : V → W}
    (m : Metric adj seed d) (s : State V W) (good : CorrectState adj seed d s)
    (enabled : B → Prop) (cut : W) (rs : List V) (bank : Released s owner enabled cut rs)
    (cross : Needed adj owner d s enabled cut) :
    let out := slot adj owner cut rs s
    CorrectState adj seed d out ∧ out.pending⊆s.pending ∧
      ∀ x, enabled (owner x) → d x≤cut → x ∉ out.pending := by
  have proper (b) (mem : b ∈ waking owner rs) : CrossInput adj owner d (frame b cut) s := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp mem)
    exact cross _ ((bank v).mp hv).2.1
  obtain ⟨goodOut,sub,covers⟩ := served m cut (waking owner rs) s good proper
  refine ⟨goodOut,sub,?_⟩
  intro x admitted payable pending
  have inside : Fits owner d (frame (owner x) cut) x := ⟨rfl,decide_eq_true payable⟩
  obtain ⟨v,pv,same,price⟩ := frontier good (cross _ admitted) (m.attained x) inside (sub pending)
  have delivered := (bank v).mpr ⟨pv,same ▸ admitted,price.trans payable⟩
  exact covers x (List.mem_dedup.mpr (List.mem_map.mpr ⟨v,delivered,same⟩)) payable pending

/-- The extraction trace records precisely the original adjacency lists
scanned by the local heap visits. -/
def visitLog (adj : V → List (V × W)) (owner : V → B) (f : Frame B W) :
    Nat → State V W → List V
  | 0,_ => []
  | n+1,s =>
    match cheapest (fun v => decide (owner v=f.atom)) s.label s.pending with
    | none => []
    | some x => if within f.right f.inclusive (s.label x) then x :: visitLog adj owner f n (finish adj s x) else []

theorem trace_partition (adj : V → List (V × W)) (owner : V → B) (f : Frame B W)
    (n : Nat) (s : State V W) :
    ((visitLog adj owner f n s) ++ (visit adj owner f n s).pending).Perm s.pending := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases pick : cheapest (fun v => decide (owner v=f.atom)) s.label s.pending with
    | none => simp [visitLog,visit,pick]
    | some x =>
      by_cases yes : within f.right f.inclusive (s.label x) = true
      · simp only [visitLog,visit,pick,if_pos yes,List.cons_append]
        have mem := ((cheapest_spec _ _ _).1 x pick).1
        exact ((ih (finish adj s x)).cons x).trans (List.perm_cons_erase mem).symm
      · simp [visitLog,visit,pick,yes]

theorem preserved_elsewhere (adj : V → List (V × W)) (owner : V → B) (f : Frame B W)
    (n : Nat) (s : State V W) (v : V) (different : owner v ≠ f.atom) :
    (v ∈ s.pending → v ∈ (visit adj owner f n s).pending) ∧ (visit adj owner f n s).label v ≤ s.label v := by
  induction n generalizing s with
  | zero => exact ⟨id,le_rfl⟩
  | succ n ih =>
    cases pick : cheapest (fun i => decide (owner i=f.atom)) s.label s.pending with
    | none => simp [visit,pick]
    | some x =>
      by_cases yes : within f.right f.inclusive (s.label x) = true
      · simp only [visit,pick,if_pos yes]
        have eq : owner x = f.atom := of_decide_eq_true ((cheapest_spec _ _ _).1 x pick).2
        have distinct : v≠x := fun h => different (h ▸ eq)
        obtain ⟨stay,smaller⟩ := ih (finish adj s x)
        exact ⟨fun mem => stay ((List.mem_erase_of_ne distinct).mpr mem),smaller.trans (relax_old _ _ _ _)⟩
      · simp [visit,pick,yes]

private theorem nonempty_visit (adj : V → List (V × W)) (owner : V → B) (b : B) (cut : W)
    (s : State V W) (v : V) (mem : v ∈ s.pending) (same : owner v=b) (cheap : s.label v ≤ cut) :
    0 < (visitLog adj owner (frame b cut) s.pending.length s).length := by
  obtain ⟨x,pick,least⟩ := (cheapest_spec (fun y => decide (owner y = (frame b cut).atom))
    s.label s.pending).2 v mem (decide_eq_true same)
  have due : within (frame b cut).right (frame b cut).inclusive (s.label x) = true :=
    decide_eq_true (least.trans cheap)
  cases len : s.pending.length with
  | zero => have ex := List.length_pos_of_mem mem; omega
  | succ n => simp [visitLog, pick, due]

/-- Charge a wake to a real newly removed vertex. The initial snapshot of
receipts remains sufficient throughout its slot because each represented
atom occurs exactly once and other atoms only decrease its prices. -/
theorem wake_cost (adj : V → List (V × W)) (owner : V → B) (cut : W) (bs : List B)
    (s : State V W) (ids : bs.Nodup) (witness : ∀ b∈bs, ∃ v∈s.pending, owner v=b ∧ s.label v≤cut) :
    bs.length + (serve adj owner cut bs s).pending.length ≤ s.pending.length := by
  induction bs generalizing s with
  | nil => simp [serve]
  | cons b bs ih =>
    let mid := visit adj owner (frame b cut) s.pending.length s
    obtain ⟨v,mem,atB,eligible⟩ := witness b List.mem_cons_self
    have paid := nonempty_visit adj owner b cut s v mem atB eligible
    have eq := (trace_partition adj owner (frame b cut) s.pending.length s).length_eq
    rw [List.length_append] at eq
    have small : mid.pending.length < s.pending.length := by dsimp [mid]; omega
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ids
    have later : ∀ c∈bs, ∃ v∈mid.pending, owner v=c ∧ mid.label v≤cut := by
      intro c hc
      obtain ⟨w,pw,wc,bound⟩ := witness c (List.mem_cons_of_mem _ hc)
      have diff : owner w≠b := fun e => fresh ((wc.symm.trans e) ▸ hc)
      obtain ⟨stay,lower⟩ := preserved_elsewhere adj owner (frame b cut) s.pending.length s w diff
      exact ⟨w,stay pw,wc,lower.trans bound⟩
    have rest := ih mid tail later
    change bs.length+1+(serve adj owner cut bs mid).pending.length ≤ s.pending.length
    omega

theorem slot_wakes {adj : V → List (V × W)} {owner : V → B} (cut : W) (s : State V W)
    (enabled : B → Prop) (rs : List V) (bank : Released s owner enabled cut rs) :
    (waking owner rs).length + (slot adj owner cut rs s).pending.length ≤ s.pending.length := by
  apply wake_cost _ _ _ _ _ (List.nodup_dedup _)
  intro b hb
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hb)
  exact ⟨w,((bank w).mp hw).1,rfl,((bank w).mp hw).2.2⟩

/-- The whole sparse traversal concatenates exactly these per-visit scans.
This list and the still-pending list partition the original input vertices. -/
def servedLog (adj : V → List (V × W)) (owner : V → B) (cut : W) : List B → State V W → List V
  | [],_ => []
  | b::bs,s => visitLog adj owner (frame b cut) s.pending.length s ++
      servedLog adj owner cut bs (visit adj owner (frame b cut) s.pending.length s)

theorem served_partition (adj : V → List (V × W)) (owner : V → B) (cut : W) (bs : List B) (s : State V W) :
    (servedLog adj owner cut bs s ++ (serve adj owner cut bs s).pending).Perm s.pending := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    unfold servedLog serve
    rw [List.append_assoc]
    exact ((ih _).append_left _).trans (trace_partition _ _ _ _ _)

/-- Only the reached original adjacency targets need a new mailbox-price
check. Updates can be batched after the slot: its initial ready atoms already
cover every true distance due at that slot. -/
private theorem relax_away (base : W) (old : V → W) (es : List (V × W)) (v : V)
    (absent : ∀ w, (v,w) ∉ es) : relax base old es v = old v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ne : v≠e.1 := by
      rintro eq; exact absent e.2 (by cases e; simp_all)
    simpa only [relax,if_neg ne] using ih (fun w h => absent w (List.mem_cons_of_mem _ h))

theorem visit_unchanged (adj : V → List (V × W)) (owner : V → B) (f : Frame B W)
    (n : Nat) (s : State V W) (v : V) (outside : ∀ w, (v,w)∉(visitLog adj owner f n s).flatMap adj) :
    (visit adj owner f n s).label v = s.label v := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases pick : cheapest (fun x => decide (owner x=f.atom)) s.label s.pending with
    | none => simp [visit,pick]
    | some x =>
      by_cases yes : within f.right f.inclusive (s.label x)=true
      · simp only [visitLog,pick,if_pos yes,List.flatMap_cons] at outside
        simp only [visit,pick,if_pos yes]
        rw [ih (finish adj s x) (fun w h => outside w (List.mem_append_right _ h))]
        exact relax_away _ _ _ _ (fun w h => outside w (List.mem_append_left _ h))
      · simp [visit,pick,yes]

theorem slot_unchanged (adj : V → List (V × W)) (owner : V → B) (cut : W) (bs : List B)
    (s : State V W) (v : V) (outside : ∀ w, (v,w)∉(servedLog adj owner cut bs s).flatMap adj) :
    (serve adj owner cut bs s).label v = s.label v := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [servedLog,List.flatMap_append] at outside
    unfold serve
    rw [ih _ (fun w h => outside w (List.mem_append_right _ h))]
    apply visit_unchanged _ _ _ _ _ _
    exact fun w h => outside w (List.mem_append_left _ h)

structure ReceiptSlot (V : Type*) where
  cut : W
  ready : List V

def runSlots (adj : V → List (V × W)) (owner : V → B) : List (ReceiptSlot V) → State V W → State V W
  | [],s => s
  | f::rest,s => runSlots adj owner rest (slot adj owner f.cut f.ready s)

def allWakes (owner : V → B) (work : List (ReceiptSlot V)) := (work.map (fun f => (waking owner f.ready).length)).sum

def allScans (adj : V → List (V × W)) (owner : V → B) : List (ReceiptSlot V) → State V W → List V
  | [],_ => []
  | f::rest,s => servedLog adj owner f.cut (waking owner f.ready) s ++ allScans adj owner rest (slot adj owner f.cut f.ready s)

def EligibleReceipts (adj : V → List (V × W)) (owner : V → B) : List (ReceiptSlot V) → State V W → Prop
  | [],_ => True
  | f::rest,s => (∀ v∈f.ready, v∈s.pending ∧ s.label v≤f.cut) ∧
      EligibleReceipts adj owner rest (slot adj owner f.cut f.ready s)

/-- For the entire real sequence, every atom wake and every input adjacency
scan is charged directly to the original input vertex collection. -/
theorem total_work (adj : V → List (V × W)) (owner : V → B) (events : List (ReceiptSlot V)) (s : State V W)
    (receipts : EligibleReceipts adj owner events s) :
    let out := runSlots adj owner events s
    allWakes owner events+out.pending.length≤s.pending.length ∧
      ((allScans adj owner events s).flatMap adj ++ out.pending.flatMap adj).Perm (s.pending.flatMap adj) := by
  have source : (allScans adj owner events s ++ (runSlots adj owner events s).pending).Perm s.pending := by
    clear receipts
    induction events generalizing s with
    | nil => rfl
    | cons f rest ih =>
      unfold allScans runSlots
      rw [List.append_assoc]
      exact ((ih _).append_left _).trans (served_partition _ _ _ _ _)
  refine ⟨?_,by simpa using (List.Perm.flatMap_right adj source)⟩
  clear source
  induction events generalizing s with
  | nil => simp [allWakes,runSlots]
  | cons f rest ih =>
    have wit : ∀ b∈waking owner f.ready, ∃ x∈s.pending, owner x=b ∧ s.label x≤f.cut := by
      intro b hb
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hb)
      exact ⟨v,(receipts.1 v hv).1,rfl,(receipts.1 v hv).2⟩
    have paid := wake_cost adj owner f.cut (waking owner f.ready) s (List.nodup_dedup _) wit
    have after := ih _ receipts.2
    simp only [allWakes,List.map_cons,List.sum_cons,runSlots]
    change (waking owner f.ready).length + allWakes owner rest +
      (runSlots adj owner rest (slot adj owner f.cut f.ready s)).pending.length ≤ s.pending.length
    change (waking owner f.ready).length + (slot adj owner f.cut f.ready s).pending.length ≤ s.pending.length at paid
    omega

end
end UndirectedSSSP.SparseActivation
