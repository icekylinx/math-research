import NativeOrdinaryHandoff
import NativeOrdinaryPostedSweep

/-! Source paths and numbered exterior proposals enter a direct-address
mailbox at the original head's atom. A receiver drains exactly its queue,
converts each original head to the native inward copy and consumes each
deposit once, including parallel numbered rows at a common endpoint. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryMailbox
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchDispatch (atom Atom flags)
open OriginalOutput (OriginalWalk)
set_option quotPrecheck false
set_option maxHeartbeats 250000
variable {n m h : Nat} (P : Input n m h)
local notation "G" => OriginalSSSP.Graph P.edges

structure Deposit where
  head : Fin n
  price : ℝ≥0
  via : Option (Fin m)
  walk : OriginalWalk G P.source head price

abbrev Bank := Vector (List (Deposit P)) (NativeBareComponents.partition P.edges (flags P)).1

def Routed (s : Bank P) := ∀a : Atom P,∀d∈s.get a,atom P d.head=a

def empty : Bank P := Vector.replicate _ []

theorem initially : Routed P (empty P) := by
  intro a d mem
  change d∈(Vector.replicate (NativeBareComponents.partition P.edges (flags P)).1 ([] : List (Deposit P)))[a.val] at mem
  rw [Vector.getElem_replicate] at mem
  cases mem

def put : Deposit P→Bank P→Bank P :=
  let owner := (NativeBareComponents.partition P.edges (flags P)).2.owner
  fun d st =>
    let a := owner.get d.head
    st.set a (d::st.get a)

theorem placed (d : Deposit P) (s : Bank P) (law : Routed P s) : Routed P (put P d s) := by
  intro a e found
  change e∈(s.set (atom P d.head) (d::s.get (atom P d.head)))[a.val] at found
  rw [Vector.getElem_set] at found
  split at found
  next eq =>
    have same : atom P d.head=a := Fin.ext eq
    rcases List.mem_cons.mp found with rfl|old
    · exact same
    · exact (law _ _ old).trans same
  next => exact law _ _ found

def scatter : List (Deposit P)→Bank P→Bank P :=
  let push := put P
  fun ds s => ds.foldl (fun b d => push d b) s

theorem scattered (ds : List (Deposit P)) (s : Bank P) (law : Routed P s) : Routed P (scatter P ds s) := by
  induction ds generalizing s with
  | nil => exact law
  | cons d ds ih => exact ih _ (placed P d s law)

def clear (a : Atom P) (s : Bank P) : Bank P := s.set a []

theorem cleared (a : Atom P) (s : Bank P) (law : Routed P s) : Routed P (clear P a s) := by
  intro k d seen
  change d∈(s.set a [])[k.val] at seen
  rw [Vector.getElem_set] at seen
  split at seen
  · cases seen
  · exact law _ _ seen

theorem consumed (a : Atom P) (s : Bank P) : (clear P a s).get a=[] := by
  change (s.set a [])[a.val]=_
  simp

theorem preserved (a b : Atom P) (s : Bank P) (ne : a≠b) : (clear P a s).get b=s.get b := by
  have neq : a.val≠b.val := fun e => ne (Fin.ext e)
  change (s.set a [])[b.val]=s[b.val]
  simp [neq]

def seeds : List (Deposit P) :=
  let table := NativeSmallBranchMetrics.table P
  (List.finRange n).map (fun x => ⟨x,(table.get x).length,none,by
    obtain ⟨loc,src,_,_,trace,_⟩ := NativeSmallBranchMetrics.traced P x
    have path := trace.walk
    rw [src,loc] at path
    exact path⟩)

theorem seed_count : (seeds P).length=n := by simp [seeds]

def start : Bank P := scatter P (seeds P) (empty P)

theorem started : Routed P (start P) := scattered P _ _ (initially P)

variable (r : Packet P) (saved : r∈rows P) (i : Fin (r.2.tail.length+1))
local notation "a" => atom P ((NativeBranchPieceChildren.anchors P r).get i)
local notation "Session" => NativeOrdinaryOnlineService.Resident P r saved i
local notation "Rec" => NativeOrdinaryOnlineService.Incoming P r i
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved

def receive (s : Bank P) (law : Routed P s) (floor : ℝ) : List Rec :=
  (s.get a).attach.map (fun d => NativeOrdinaryPacketService.receipt P r i (law a d.val d.property) d.val.walk floor)

theorem received (s : Bank P) (law : Routed P s) (floor : ℝ) :
    (receive P r i s law floor).length=(s.get a).length := by simp [receive]

theorem prices (s : Bank P) (law : Routed P s) (floor : ℝ) :
    (receive P r i s law floor).map (fun d => d.price)=(s.get a).map (fun d => d.price) := by
  rw [receive,List.map_map]
  change (s.get a).attach.map (fun d => d.val.price)=_
  simp

local notation "outgoing" => NativeOrdinaryHandoff.prepare P r saved i
local notation "Proposal" => NativeOrdinaryHandoff.Proposal n m

def exportRows (zs : List Proposal) (safe : ∀z∈zs,OriginalWalk G P.source z.head z.price) : List (Deposit P) :=
  zs.attach.map (fun z => ⟨z.val.head,z.val.price,some z.val.original,safe _ z.property⟩)

theorem exported (zs : List Proposal) (safe : ∀z∈zs,OriginalWalk G P.source z.head z.price) :
    (exportRows P zs safe).map (fun d => (d.head,d.price,d.via))=zs.map (fun z => (z.head,z.price,some z.original)) := by
  simp [exportRows,List.map_map,Function.comp_def]

end UndirectedSSSP.NativeOrdinaryMailbox
