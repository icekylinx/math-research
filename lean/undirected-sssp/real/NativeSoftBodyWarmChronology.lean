import NativeSoftBodyFusedMaster
import NativeQuotedRootCalendar
import NativeQuotedForestEntries

/-! The retained physical calendar separates earlier and later selected
keys in both directions. At a shallower exit the same measured cut applies
to every deeper address in a compressed heavy path. This obtains the warm
three-observation bracket directly from the true sample sequence. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyWarmChronology
open NativeClockLCA (offset)
open NativeCutPatches (Path index)
open NativeCuts (Cut)
open NativeVirtualTree (View)
open NativeWarmPaths (Spine)
open NativeSchedule (Reading Positioned lowerCut)
open NativePhysicalCalendar (Sample)
open NativeSoftBodyRestrictedObservation (Tracks)
open NativeCappedCutSpans (Span Window Separated)
open ProxyCalendar.ObservedForest (Cursor)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def path : {g : MarkTree.Tree ℝ} → {lo hi : Cut ℝ} → Cursor k g lo hi → Path g
  | _,_,hi,.leaf m _ => .leaf m hi
  | _,_,_,.left cell _ sub _ _ => .left cell (index _).width (index _).width (path sub)
  | _,_,_,.right cell _ sub _ _ => .right cell (index _).width (index _).width (path sub)

theorem cursor (c : Cursor key tree lo hi) : (path c).site=c.site ∧ ∀t,(path c).cuts t=c.cut t := by
  induction c with
  | leaf => exact ⟨rfl,fun t => by cases t; rfl⟩
  | left j _ _ _ _ ih =>
    exact ⟨congrArg Site.left ih.1,fun t => by cases t <;> first | rfl | exact ih.2 _⟩
  | right j _ _ _ _ ih =>
    exact ⟨congrArg Site.right ih.1,fun t => by cases t <;> first | rfl | exact ih.2 _⟩

theorem restrict (v : View g) (native : Path g) (x : Site v.tree) (seen : v.site x=native.site) :
    ∃local_,Tracks v native local_ := by
  induction v with
  | leaf => cases native; exact ⟨_,.leaf ..⟩
  | left v ih =>
    cases native with
    | left cell lw rw sub =>
      obtain ⟨local_,run⟩ := ih sub x (Site.left.inj seen)
      exact ⟨_,.unaryLeft run⟩
    | right => contradiction
  | right v ih =>
    cases native with
    | right cell lw rw sub =>
      obtain ⟨local_,run⟩ := ih sub x (Site.right.inj seen)
      exact ⟨_,.unaryRight run⟩
    | left => contradiction
  | fork l r il ir =>
    cases native with
    | left cell lw rw sub =>
      cases x with
      | right => contradiction
      | left x =>
        obtain ⟨local_,run⟩ := il sub x (Site.left.inj seen)
        exact ⟨_,.forkLeft run⟩
    | right cell lw rw sub =>
      cases x with
      | left => contradiction
      | right x =>
        obtain ⟨local_,run⟩ := ir sub x (Site.right.inj seen)
        exact ⟨_,.forkRight run⟩

def cut (v : View g) (p : Spine v.tree) (x : Site v.tree) (r : Reading g) :=
  (NativeSoftBodyFusedMaster.coordinate (NativeWarmProjection.region p x) r.event.key
    (r.cut (v.site (NativeSoftBodyFusedMaster.center p)))).cut

theorem deeper (v : View g) (p : Spine v.tree) (r : Reading g) (placed : Positioned lo hi r)
    (x y : Site v.tree) (seen : v.site x=r.address) (below : p.position x<p.position y) :
    cut v p x r=r.cut (v.site y) := by
  obtain ⟨_,_,_,c,_,_,lookup,_,here⟩ := placed
  let native := path c
  have full := cursor c
  obtain ⟨local_,tracks⟩ := restrict v native x (seen.trans (full.1.trans here).symm)
  have at_ := v.injective (tracks.actual.1.trans (full.1.trans (here.trans seen.symm)))
  have word (u : Site v.tree) : r.cut (v.site u)=local_.cuts u :=
    (lookup _).trans ((full.2 _).symm.trans (tracks.actual.2 u).symm)
  rw [cut,word,←at_,NativeSoftBodyFusedMaster.coordinate_exact,word]
  have deeper_ := NativeWarmPaths.deeper_cut p local_ y (at_.symm ▸ below)
  have known := (NativeWarmProjection.project_cut p local_ r.event.key).trans deeper_
  unfold NativeWarmProjection.Position.exitCut at known
  split at known <;> first | contradiction | exact Option.some.inj known

/-- The sample log is newest first. The early and late witnesses and the
middle observer may share numerical keys at tagged endpoints. -/
theorem bracket (v : View g) (p : Spine v.tree) {xs : List (Sample A T g)} {lo : ℝ} {hi : Cut ℝ}
    (history : Span (Window ⟨id,id⟩ lo hi) [] xs) (early middle late : Sample A T g)
    (order : [late,middle,early].Sublist xs)
    (a b c : Site v.tree) (old : v.site a=early.reading.address) (at_ : v.site b=middle.reading.address)
    (next : v.site c=late.reading.address) (before : p.position b<p.position a) (after : p.position b<p.position c) :
    (cut v p b middle.reading).Admits early.reading.event.key ∧
      ¬(cut v p b middle.reading).Admits late.reading.event.key := by
  obtain ⟨ds,eq,each,within⟩ := history.pieces
  rw [List.append_nil] at eq
  subst xs
  have three := within.sublist order
  have older := (List.pairwise_cons.mp (List.pairwise_cons.mp three).2).1 early List.mem_cons_self
  have later := (List.pairwise_cons.mp three).1 middle List.mem_cons_self
  have mem : middle∈ds := order.subset (by simp)
  obtain ⟨r,placed,same⟩ := each middle mem
  have positioned : Positioned lo hi middle.reading := by rw [same];exact placed
  exact ⟨by rw [deeper v p _ positioned b a at_ before,old];exact older.past,
    by rw [deeper v p _ positioned b c at_ after,next];exact later.future⟩

theorem grid (v : View g) (p : Spine v.tree) {xs : List (Sample A T g)} {lo : ℝ} {hi : Cut ℝ}
    (history : Span (Window ⟨id,id⟩ lo hi) [] xs) (early middle late : Sample A T g)
    (order : [late,middle,early].Sublist xs)
    (a b c : Site v.tree) (old : v.site a=early.reading.address) (at_ : v.site b=middle.reading.address)
    (next : v.site c=late.reading.address) (before : p.position b<p.position a) (after : p.position b<p.position c)
    {z parentOrigin parentWidth dst w : ℝ} (ordinary : cut v p b middle.reading=lowerCut z)
    (aligned : NativeAlignment.OnGrid parentOrigin parentWidth z)
    (clocks : NativeSoftBodyWarmOpenings.Chain early.reading.event.key late.reading.event.key parentOrigin parentWidth dst w) :
    NativeAlignment.OnGrid dst w z := by
  obtain ⟨low,high⟩ := bracket v p history early middle late order a b c old at_ next before after
  rw [ordinary] at low high
  exact clocks.transport aligned (lt_of_not_ge low) (le_of_not_gt fun lt => high (not_le.mpr lt))

def normalized (fit : NativeRetimePayment.Fits t u) (x : Sample A T t) : Sample A T u :=
  ⟨x.handle,⟨x.reading.event,NativeRetimePayment.forward fit x.reading.address,
    x.reading.cut ∘ NativeRetimePayment.backward fit⟩,x.before,x.snapshot⟩

theorem undo (fit : NativeRetimePayment.Fits t u) (x : Sample A T u) :
    normalized fit (NativeRetimeProjection.sample fit x)=x := by
  obtain ⟨handle,⟨event,address,read⟩,before,snap⟩ := x
  simp [normalized,NativeRetimeProjection.sample,NativeRetimeProjection.reading,NativeRetimePayment.onto,
    Function.comp_def]

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest capacity Handle)
open NativeQuotedForestEntries (Entry)
variable {n m : Nat} {source : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es source}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
variable {routing : NativeQuotedRouting.Family q p D δ ε slot}
local notation "E" => Entry q p D δ ε slot routing

def readings (e : E) :=
  let fit := NativeQuotedMemoryService.payment q p D δ ε slot (routing e.job e.listed) e.job e.listed
  e.samples.map (normalized fit)

theorem recorded (e : E) :
    let task := NativeQuotedRootCalendar.job q p D δ ε slot (routing e.job e.listed) e.job e.listed
    Span (Window ⟨id,id⟩ (task.opening e.before) (task.cap e.before)) [] (readings e) := by
  let fit := NativeQuotedMemoryService.payment q p D δ ε slot (routing e.job e.listed) e.job e.listed
  let state := (NativeQuotedMemoryService.execute q p D δ ε slot (routing e.job e.listed) e.job e.listed e.before).1
  have same : readings e=state.samples := by
    unfold readings Entry.samples
    rw [e.executed]
    change (state.samples.map (NativeRetimeProjection.sample fit)).map (normalized fit)=state.samples
    simp [List.map_map,Function.comp_def,undo]
  rw [same]
  exact NativeQuotedRootCalendar.cuts q p D δ ε slot (routing e.job e.listed) e.job e.listed e.before

end UndirectedSSSP.NativeSoftBodyWarmChronology
