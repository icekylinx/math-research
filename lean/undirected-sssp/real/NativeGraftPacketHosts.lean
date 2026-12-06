import NativeMemoryPacketBills
import NativeRegularOrderedFrames

/-! Recover the original unplaced clock container of a physical packet.
The lane gadget projects to its old leaf. Every first-pass physical group
projects to the original fork that issued it. The projection applies even
when a body's virtual placement suppresses some original ancestors. -/
noncomputable section
namespace UndirectedSSSP.NativeGraftPacketHosts
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame Side)
open NativePhysicalExtremes (Position)
open NativeScopedPlacements (anchor)
open NativeSoftBodyPacketSites (Packet tick bound)
open AffordablePlacement (Container span)
open MarkTree (Site)

def host : {t : ClockTree}→Packet t→Container t
  | _,.first | _,.last => .here
  | _,.left p => .left (host p)
  | _,.right p => .right (host p)

theorem issued {t : ClockTree} (p : Packet t) (x : Position t) (match_ : x.tick=tick p) :
    (host p).Holds (anchor x) := by
  induction p with
  | first | last => trivial
  | @left l r w p ih =>
    cases x with
    | first => change 0=tick p+1 at match_;omega
    | last => change span l+span r+3=tick p+1 at match_;have := bound p;omega
    | left x => exact ih x (Nat.add_right_cancel match_)
    | right x => change x.tick+span l+2=tick p+1 at match_;have := bound p;omega
  | @right l r w p ih =>
    cases x with
    | first => change 0=tick p+span l+2 at match_;omega
    | last => change span l+span r+3=tick p+span l+2 at match_;have := bound p;omega
    | left x => change x.tick+1=tick p+span l+2 at match_;have := x.fits;omega
    | right x => exact ih x (Nat.add_right_cancel (Nat.add_right_cancel match_))

def unlane (ν : ℝ) : (t : ClockTree)→Container (NativeLaneAnchors.tree ν t)→Container t
  | .vertex _,_ => .here
  | .join _ _ _,.here => .here
  | .join l w _,.left c => .left (unlane (min ν w) l c)
  | .join _ w r,.right c => .right (unlane (min ν w) r c)

theorem lane {t : ClockTree} (ν : ℝ) (c : Container (NativeLaneAnchors.tree ν t)) (x : Site t)
    (k : Fin 16) (held : c.Holds (NativeLaneAnchors.point ν x k)) : (unlane ν t c).Holds x := by
  induction t generalizing ν with
  | vertex => trivial
  | join l w r il ir =>
    cases c with
    | here => trivial
    | left c =>
      cases x with
      | left x => exact il _ _ _ held
      | right => exact held
    | right c =>
      cases x with
      | left => exact held
      | right x => exact ir _ _ _ held

def unframe {t : ClockTree} (f : Frame t) : Container f.tree→Container t := by
  induction f with
  | leaf => exact fun _ => .here
  | @fork l r w first last L R il ir =>
    intro c
    change Container (.join first.tree w (.join (.join L.tree w R.tree) w last.tree)) at c
    exact match c with
      | .right (.left (.left v)) => .left (il v)
      | .right (.left (.right v)) => .right (ir v)
      | _ => .here

theorem regular {t : ClockTree} (f : Frame t) (c : Container f.tree) (dir : Side) (amount : ℝ)
    (x : Site t) (held : c.Holds (f.place dir amount x)) : (unframe f c).Holds x := by
  induction f with
  | leaf => trivial
  | fork w first last L R il ir =>
    cases c with
    | here | left => trivial
    | right c =>
      cases c with
      | here | right => trivial
      | left c =>
        cases c with
        | here => trivial
        | left c =>
          unfold Frame.place at held
          cases stop_ : NativeRegularExtremes.stop w amount dir <;> rw [stop_] at held
          all_goals cases x <;> first | contradiction | exact il c _ held | exact held
        | right c =>
          unfold Frame.place at held
          cases stop_ : NativeRegularExtremes.stop w amount dir <;> rw [stop_] at held
          all_goals cases x <;> first | contradiction | exact ir c _ held | exact held

open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMemoryJobs (Handle Forest)
open NativeGroupedSolve (Parameters)
open OrderedCuts (Location)
open NativeMemoryCopies (drop)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ η ν : ℝ)
local notation "req" => NativeMemoryJobs.request q p D δ η ν
local notation "first" => NativeMemoryJobs.first q p D δ
local notation "whereAt" => NativeMemoryJobs.start q p D δ
local notation "old" => NativeMemoryJobs.oldTrees q p D δ
local notation "loc" => NativeMarkedFiberJobs.location D.count D.names D.fallback

def original (i : Nat) (packet : Packet (NativeLaneAnchors.tree ν ((old) i))) : Container (D.trees i) :=
  unframe ((first) i) (unlane ν ((old) i) (host packet))

theorem actual (i : Nat) (packet : Packet (NativeLaneAnchors.tree ν ((old) i)))
    (a : Handle q D) (on : NativeMemoryJobs.enabled q p D a=true)
    (selected : NativeSoftBodyPacketRoster.selected q p D δ η ν i (tick packet) a=true) :
    ∃ h : (loc (drop a)).tree=i,(original q p D δ ν i packet).Holds (h ▸ (loc (drop a)).site) := by
  have at_ : (req a).root=i ∧ (req a).position.tick=tick packet := of_decide_eq_true selected
  have same : (loc (drop a)).tree=i := at_.1
  subst i
  refine ⟨rfl,?_⟩
  have inHost := issued packet (req a).position at_.2
  change (host packet).Holds (anchor (NativeLaneAnchors.lift ν (NativeMemoryJobs.targets q p D δ η a).position
    (NativeLaneAnchors.code a))) at inHost
  have restored := (NativeLaneAnchors.lift_anchor ν (NativeMemoryJobs.targets q p D δ η a).position
    (NativeLaneAnchors.code a)).trans (congrArg (fun x => NativeLaneAnchors.point ν x (NativeLaneAnchors.code a))
      (NativeMemoryJobs.targets q p D δ η a).source)
  have back := (congrArg (host packet).Holds restored).mp inHost
  have firstSite := lane ν (host packet) (whereAt a).site _ back
  let x := loc (drop a)
  let cfg := NativeRegularFiberExecution.config (NativeRoles.table (NativeGroupedSolve.geometry q p)) δ D.names x.tree x.site
  exact regular ((first) x.tree) _ cfg.side cfg.allowance x.site firstSite

end UndirectedSSSP.NativeGraftPacketHosts
