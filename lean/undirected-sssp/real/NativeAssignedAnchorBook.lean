import NativeAssignedFirstFixedRoots

/-! A pair of direct physical coordinates for each real copied handle.
The same compiled bank provides the before-placement source and the
moved first-pass address. Both fixed-rank fields are prepared once,
outside the roster traversal. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeAssignedAnchorBook
open OrderedCuts (Location rank original)
open NativeAssignedAnchorCoordinates (advance field shift along embed)
open NativeLaneAnchors (code)
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster enabled)
open NativeFiberJobs (Family handle)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count) (dp : 0≤δ) (large : 1≤p.guard)
  (η ν : ℝ) (np : 0<ν)
local notation "T" => NativeRoles.table (geometry q p)
local notation "first" => NativeAssignedRegularExecution.family q p D δ seed inside dp large (fun _ => 0) (fun _ => 0)
local notation "start" => NativeAssignedPromotedJobs.start q p D δ seed inside dp large
local notation "wish" => NativeAssignedPromotedJobs.targets q p D δ seed inside dp large η
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp large η ν
local notation "Y" => NativeAssignedPromotedJobs.family q p D δ seed inside dp large η ν np
local notation "names" => (roster q p D).filter (fun a => a.role.role.real)
local notation "moved" => NativeAssignedPromotedJobs.clock q p D δ seed inside dp large η ν
local notation "tag" => handle Y T


local notation "G" => geometry q p
local notation "missing" => NativeFiberJobs.source q seed
local notation "L" => NativeAssignedRegularForest.frame D missing G δ p.guard inside dp large
local notation "B" => NativeAssignedRegularBank.withOrigins D missing G δ p.guard inside dp large
local notation "key" => fun a : Handle q D=>NativeAssignedRegularRegistration.key (count:=D.count) D.names (NativeMemoryCopies.drop a)
local notation "mid" => NativeAssignedFirstFixedRoots.middle q p D δ seed inside dp large
local notation "source" => fun a : Handle q D=>NativeMarkedFiberJobs.location D.count D.names D.fallback (NativeMemoryCopies.drop a)
local notation "inter" => fun a : Handle q D=>embed frame (along ν (start a) (code a))
local notation "native" => NativeAssignedFirstFixedRoots.native q p D δ seed inside dp large η ν
local notation "F" => NativeAssignedAnchorCoordinates.prepare ν D.count D.trees (first).trees (NativeExtremeAnchors.trees' frame)

def positions : Handle q D→(Nat×Nat)×(Nat×Nat) :=
  let registers:=B
  let oldTrees:=NativeAssignedRegularLocations.trees registers.bank.roots (NativeExtremeAnchors.trees' L)
  let slots:=NativeAssignedAnchorCoordinates.prepare ν D.count D.trees oldTrees (NativeExtremeAnchors.trees' frame)
  fun a=>
    let k:=key a
    (slots.intermediate (registers.bank.addresses.get k) (code a),slots.original (registers.source k) (code a))

theorem measured (a : Handle q D) (on : enabled q p D a=true) :
    positions q p D δ seed inside dp large η ν a=(original (inter a),original (native a)) := by
  have live:=(Bool.and_eq_true_iff.mp on).1
  have home := (NativeMarkedFiberJobs.actual_mark D.names D.count D.fallback (NativeMemoryCopies.drop a) live).1
  have bound : (start a).tree<D.count := NativeAssignedPromotedJobs.root_valid q p D δ seed inside dp large a on
  have old : (B).source (key a)=original (source a) :=
    NativeAssignedRegularBank.source_key D missing G δ p.guard inside dp large _ live
  have addressRead : (B).bank.addresses.get (key a)=original (start a) := by
    unfold NativeAssignedPromotedJobs.start
    rw [NativeAssignedRegularExecution.installed]
    exact (NativeAssignedRegularBank.cached D missing G δ p.guard inside dp large _).trans
      (NativeAssignedRegularBank.exact_coordinate D missing G δ p.guard inside dp large _ live)
  have firstRead : advance (field D.trees (first).trees D.count) (original (source a))=original (mid a) := by
    rw [NativeAssignedFirstFixedRoots.middle,NativeAssignedFirstFixedRoots.cast_key,NativeAssignedFirstFixedRoots.physical_eq]
    exact NativeAssignedAnchorCoordinates.direct L D.count _ home
  have before : (mid a).tree=(source a).tree := congrArg Prod.fst (NativeAssignedFirstFixedRoots.cast_key
    (NativeAssignedFirstFixedRoots.physical_eq q p D δ seed inside dp large).symm (embed L (source a)))
  apply Prod.ext
  · change advance (F).second (shift ((B).bank.addresses.get (key a)) (code a))=_
    rw [addressRead,NativeAssignedAnchorCoordinates.lane]
    exact NativeAssignedAnchorCoordinates.direct frame D.count _ bound
  · change advance (F).second (shift (advance (F).first ((B).source (key a))) (code a))=_
    rw [old,show advance (F).first (original (source a))=original (mid a) from firstRead,NativeAssignedAnchorCoordinates.lane]
    exact NativeAssignedAnchorCoordinates.direct frame D.count _ (before.symm ▸ home)

def entries : List (Handle q D×(Nat×Nat)) :=
  let xy:=positions q p D δ seed inside dp large η ν
  (names).flatMap fun a=>let saved:=xy a;[(a,saved.1),(a,saved.2)]

theorem listed (a : Handle q D) (xy : Nat×Nat) :
    (a,xy)∈entries q p D δ seed inside dp large η ν ↔
      a∈names ∧ (xy=original (inter a) ∨ xy=original (native a)) := by
  constructor
  · intro registered
    obtain ⟨b,real,posted⟩:=List.mem_flatMap.mp registered
    have enabled_:=((NativeMemoryJobs.roster_exact q p D b).mp (List.mem_filter.mp real).1).2
    change (a,xy)∈[(b,(positions q p D δ seed inside dp large η ν b).1),(b,(positions q p D δ seed inside dp large η ν b).2)] at posted
    rw [measured q p D δ seed inside dp large η ν b enabled_] at posted
    rcases List.mem_cons.mp posted with one|two
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj one
      exact ⟨real,.inl rfl⟩
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj (List.mem_singleton.mp two)
      exact ⟨real,.inr rfl⟩
  · rintro ⟨real,one|two⟩
    all_goals
      apply List.mem_flatMap.mpr
      refine ⟨a,real,?_⟩
      have enabled_:=((NativeMemoryJobs.roster_exact q p D a).mp (List.mem_filter.mp real).1).2
      change (a,xy)∈[(a,(positions q p D δ seed inside dp large η ν a).1),(a,(positions q p D δ seed inside dp large η ν a).2)]
      rw [measured q p D δ seed inside dp large η ν a enabled_]
    · simp [one]
    · simp [two]

theorem issued_count :
    (entries q p D δ seed inside dp large η ν).length=2*(names).length := by
  unfold entries
  let xs:=names
  change (xs.flatMap _).length=2*xs.length
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *;omega

end UndirectedSSSP.NativeAssignedAnchorBook
