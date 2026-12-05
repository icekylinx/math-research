import NativeAssignedPromotedPacketAccounts

/-! Partition the entire concrete packet bill, by positive owner, in a
compiled assigned/promoted root. A nonzero packet belongs to exactly one
old physical container. Both extremes of that container have already been
paid together by a single native source subtree. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeAssignedOwnedProgram
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (Handle capacity)
open NativeCertificateRestrictions (Node)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeGraftInnerSources (Shape old)
open NativeGraftPacketHosts (host)
open NativeRegularExtremes (Frame)
open NativeCappedForest (ClockTree)
open NativeSoftBodyPacketSites (Packet tick)
open NativeMixedFrameBoundaries (packets packetCost bridges)
open AffordablePlacement (Container)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees)
  (eps : 0<ε) (C : Nat) (cp : 0<C) (δ : ℝ≥0) (η : ℝ) (i : Fin f.roots.size)
local notation "bank" => NativeGraftPhysicalRouter.canonical q limit ε
local notation "D" => out.forest eps
local notation "fresh" => NativePreplacementGraft.build C cp out eps
local notation "clocks" => NativePreplacementGraft.trees out C cp
local notation "fit" => NativePreplacementGraft.fits C cp out eps
local notation "copy" => NativePreplacementRoster.copy q D clocks fit (fresh).shapes (fresh).positive
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "src" => (0 : Fin (capacity q fresh))
local notation "valid" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "first" => NativeAssignedRegularExecution.family q P fresh δ src valid δ.coe_nonneg large (fun _ => 0) (fun _ => 0)
local notation "lanes" => NativeLaneAnchors.tree micro ((first).trees i.val)
local notation "frame" => NativeAssignedPromotedJobs.frames q P fresh δ src valid δ.coe_nonneg large η micro
local notation "Y" => NativeAssignedPromotedJobs.family q P fresh δ src valid δ.coe_nonneg large η micro np
local notation "tag" => NativeFiberJobs.handle Y T
local notation "own" => NativeAssignedPromotedOwners.Owns q P fresh δ src valid δ.coe_nonneg large η
local notation "phases" => NativeAssignedPromotedOwners.ticks q P fresh δ src valid δ.coe_nonneg large η micro
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "state" => NativeGraftCombinedRoster.state bank
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
local notation "rows" => fun pkt : Packet lanes =>
  NativeAssignedPromotedSourceBills.selected out eps C cp δ src valid δ.coe_nonneg large η micro i.val (tick pkt)

def nodes : (t : ClockTree) → List (Container t)
  | .vertex _ => [.here]
  | .join l _ r => .here :: ((nodes l).map Container.left ++ (nodes r).map Container.right)

theorem listed {t : ClockTree} (c : Container t) : c∈nodes t := by
  induction c with
  | @here t => cases t <;> exact List.mem_cons_self
  | left c ih => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem ih))
  | right c ih => exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ih))

def owners (t : ClockTree) : Finset (Container t) := by
  classical
  exact ((nodes t).filter fun c => 0<c.height).toFinset

theorem in_owners {t : ClockTree} (c : Container t) : c∈owners t ↔ 0<c.height := by
  classical
  simp only [owners,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,listed,true_and]

private theorem lift_inj {t : ClockTree} (f : Frame t) :
    Function.Injective (NativePlateauFrameHosts.lift f) := by
  induction f with
  | leaf => intro c d _; cases c; cases d; rfl
  | @fork l r w front rear L R il ir =>
    let f := Frame.fork w front rear L R
    have top : NativePlateauFrameHosts.lift f .here=Container.here := rfl
    have lhs (x : Container l) : NativePlateauFrameHosts.lift f (.left x)=
        .right (.left (.left (NativePlateauFrameHosts.lift L x))) := rfl
    have rhs (x : Container r) : NativePlateauFrameHosts.lift f (.right x)=
        .right (.left (.right (NativePlateauFrameHosts.lift R x))) := rfl
    intro c d eq
    change NativePlateauFrameHosts.lift f c=NativePlateauFrameHosts.lift f d at eq
    cases c <;> cases d <;> simp only [top,lhs,rhs] at eq <;> first
      | rfl
      | contradiction
      | exact congrArg Container.left (il (Container.left.inj (Container.left.inj (Container.right.inj eq))))
      | exact congrArg Container.right (ir (Container.right.inj (Container.left.inj (Container.right.inj eq))))
      | have bad := Container.left.inj (Container.right.inj eq); contradiction

private theorem rise_inj {t u : ClockTree} (f : Frame t) (eq : u=f.tree) :
    Function.Injective (NativeAssignedPromotedOwners.rise f eq) := by cases eq; exact lift_inj f

private theorem stable {t : ClockTree} (c : Container t) :
    NativePlateauHosts.promote (NativePlateauHosts.promote c)=NativePlateauHosts.promote c := by
  induction c with
  | here => rfl
  | @left l w r c ih =>
    by_cases same : w=c.height
    · simp only [NativePlateauHosts.promote,ite_eq_left same]
    · simp only [NativePlateauHosts.promote,ite_eq_right same,NativePlateauHosts.retained,ih]
  | @right l w r c ih =>
    by_cases same : w=c.height
    · simp only [NativePlateauHosts.promote,ite_eq_left same]
    · simp only [NativePlateauHosts.promote,ite_eq_right same,NativePlateauHosts.retained,ih]

private theorem cast_stable {trees : Nat→ClockTree} {j k : Nat} (h : j=k) (c : Container (trees j)) :
    NativePlateauHosts.promote (h ▸ NativePlateauHosts.promote c : Container (trees k))=h ▸ NativePlateauHosts.promote c := by
  cases h
  exact stable c

private theorem rise_stable {t u : ClockTree} (f : Frame t) (h : u=f.tree) (c : Container t) :
    NativeAssignedPromotedOwners.rise f h (NativePlateauHosts.promote c)=
      NativePlateauHosts.promote (NativeAssignedPromotedOwners.rise f h c) := by
  cases h
  exact (NativePlateauFrameHosts.promoted f c).symm

theorem normalized {c : Container ((fresh).trees i.val)} {a : Handle q fresh} (on : own i.val c a) :
    NativePlateauHosts.promote c=c := by
  obtain ⟨_,root,atC⟩:=on
  have frameEq := NativeAssignedPromotedOwners.fitted q P fresh δ src valid δ.coe_nonneg large i.val
  apply rise_inj _ frameEq
  calc
    _ = NativePlateauHosts.promote (NativeAssignedPromotedOwners.host q P fresh δ src valid δ.coe_nonneg large i.val c) :=
      rise_stable _ _ _
    _ = _ := by rw [←atC];exact cast_stable root _

private theorem unique {c d : Container ((fresh).trees i.val)} {a : Handle q fresh}
    (one : own i.val c a) (two : own i.val d a) : c=d := by
  obtain ⟨_,e1,h1⟩ := one
  obtain ⟨_,e2,h2⟩ := two
  exact rise_inj _ _ (h1.symm.trans h2)

local notation "group" => NativeAssignedPromotedPacketAccounts.entries out eps C cp δ η i
local notation "allOwners" => owners ((fresh).trees i.val)
variable (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical))
  (NativeCappedMemory.anchors q (NativeRadialCompiler.parameters q.addresses.size) (NativePreplacementGraft.build C cp out eps))))
local notation "fare" => fun x y => (adjacent base (buckets offers) x y).amount
local notation "cost" => packetCost fare (frame i.val) (tag i)

private theorem isolated {A : Type*} [DecidableEq A] (xs : Finset A)
    (test : A → Prop) [DecidablePred test] (v : ℝ) (w : A)
    (hw : w∈xs) (yes : test w) (only : ∀x∈xs, test x → x=w) :
    v = ∑x∈xs, if test x then v else 0 := by
  rw [Finset.sum_eq_single w]
  · simp [yes]
  · intro x hx neq
    exact ite_eq_right (fun hh => neq (only x hx hh))
  · intro hh
    exact False.elim (hh hw)

theorem partitionWith (feeAt : Packet lanes→ℝ) (vanishes : ∀p, cost p=0 → feeAt p=0) :
    ((packets lanes).map feeAt).sum=∑ c∈allOwners, ((group c).map feeAt).sum := by
  classical
  let xs := (packets lanes).toFinset
  have row (p : Packet lanes) (listedP : p∈xs) :
      feeAt p = ∑ c∈allOwners, if p∈group c then feeAt p else 0 := by
    by_cases free : feeAt p=0
    · simp [free]
    have billed : cost p≠0 := fun z=>free (vanishes p z)
    have occupied : ∃a, a∈rows p := by
      by_contra! empty
      exact billed (NativeAssignedPromotedHostDebits.zero_price out eps C cp δ η i p offers
        (fun a h => False.elim (empty a h)))
    obtain ⟨c,fee,_,all,_⟩ := (NativeAssignedPromotedHostDebits.settled out eps C cp δ η i p offers).resolve_left billed
    have pos : 0<c.height := fee ▸ NativeMixedPacketCharges.host_pos p
      (NativeLaneAnchors.positive _ np ((first).widths i))
    have holds : p∈group c := by
      obtain ⟨a,on⟩ := occupied
      exact List.mem_filter.mpr ⟨List.mem_toFinset.mp listedP,decide_eq_true ⟨a,on,all a on⟩⟩
    exact isolated allOwners (fun d => p∈group d) (feeAt p) c ((in_owners c).mpr pos) holds
      (fun d _ h => by
        obtain ⟨a,on,owns⟩ := of_decide_eq_true (List.mem_filter.mp h).2
        exact unique out eps C cp δ η i owns (all a on))
  have localSum (c : Container ((fresh).trees i.val)) :
      (∑ p∈xs,if p∈group c then feeAt p else 0)=((group c).map feeAt).sum := by
    rw [←Finset.sum_filter]
    have eq : xs.filter (·∈group c)=(group c).toFinset := by
      ext p
      simp only [Finset.mem_filter,List.mem_toFinset]
      exact ⟨And.right,fun h => ⟨List.mem_toFinset.mpr (List.mem_filter.mp h).1,h⟩⟩
    rw [eq,List.sum_toFinset _ (NativeAssignedPromotedPacketAccounts.unique out eps C cp δ η i c)]
  calc
    _ = ∑ p∈xs, feeAt p := (List.sum_toFinset _ (NativeAssignedPromotedPacketAccounts.listed_once lanes)).symm
    _ = ∑ p∈xs, ∑ c∈allOwners, if p∈group c then feeAt p else 0 := Finset.sum_congr rfl row
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun c _ => localSum c)

theorem partition :
    ((packets lanes).map cost).sum=∑ c∈allOwners, ((group c).map cost).sum :=
  partitionWith out eps C cp δ η i offers cost (fun _ h => h)

theorem program :
    let code := NativeAssignedMixedProgram.compile out eps C cp δ η offers i
    NativeCappedRecursiveCredit.budget code.depth code.program ≤
      70*(OrderedCuts.rank.lpack ((Y).trees i.val):ℝ)+
        48*(bridges fare (frame i.val) (tag i)+∑ c∈allOwners, ((group c).map cost).sum) := by
  have spent := NativeAssignedMixedProgram.credit out eps C cp δ η offers i
  have measured := NativeAssignedMixedProgram.measured out eps C cp δ η offers i
  have eq := partition out eps C cp δ η i offers
  dsimp only
  linarith only [spent,measured,eq]

end UndirectedSSSP.NativeAssignedOwnedProgram
