import NativeSoftBodyGrowingDirectory
import NativeVirtualTree

/-! Construct each body's compressed spine from the actual named callbacks
and its registered passive roles of this physical root. Other ticket numbers
use the central site whose hanging-group membership is empty. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyGrowingSupport
open MarkTree (Site)
open NativeVirtualTree (View)
open NativeSoftBodyGrowingDirectory (Template)
open NativeColdOffers (Handles)
open IndexedPassiveRetirement (Addressing)
open NativeDonorBank (set read_set)

variable {A T : Type} {g : MarkTree.Tree ℝ}
variable (loc : NativePhysicalCalendar.Addressing A T g) (addr : Addressing T n)
variable (owner : Fin n→Option (Fin b)) (body : Site g→Option (Fin b))

def callback (a : A) : Option (Fin b × Site g) := (body (loc.address a)).map (fun j => (j,loc.address a))

def passive (t : T) : Option (Fin b × Site g) :=
  if loc.ports.ticketRoot t=loc.ports.root then
    (owner (addr.slot t)).map (fun j => (j,loc.address (loc.ports.ticket t)))
  else none

def catalogue (slots : Handles A h) (tickets : List T) :=
  (slots.names.toList.filterMap id).filterMap (callback loc body) ++ tickets.filterMap (passive loc addr owner)

def buckets (xs : List (Fin b × Site g)) := BusinessIndex.bucketed (fun e : Fin b × Site g => some e.1) xs

theorem recorded (xs : List (Fin b × Site g)) (j : Fin b) (x : Site g) :
    x∈((buckets xs).get j).map Prod.snd ↔ (j,x)∈xs := by
  rw [buckets,BusinessIndex.bucketed_at]
  constructor
  · intro seen
    obtain ⟨⟨k,y⟩,present,eq⟩ := List.mem_map.mp seen
    obtain ⟨input,key⟩ := List.mem_filter.mp present
    have same : k=j := by simpa using key
    subst k
    change y=x at eq
    subst y
    exact input
  · intro seen
    exact List.mem_map.mpr ⟨(j,x),List.mem_filter.mpr ⟨seen,by simp⟩,rfl⟩

def enrolled (xs : List (Fin n)) (bank : Vector Bool n) := xs.foldl (fun tab i => set tab i true) bank

theorem enrolled_at (xs : List (Fin n)) (bank : Vector Bool n) (i : Fin n) :
    (enrolled xs bank).get i=true ↔ i∈xs ∨ bank.get i=true := by
  induction xs generalizing bank with
  | nil => simp [enrolled]
  | cons x xs ih =>
    change (enrolled xs (set bank x true)).get i=true ↔ _
    rw [ih,read_set]
    by_cases eq : i=x <;> simp [eq,or_left_comm,or_comm,or_assoc]

def fallback : (g : MarkTree.Tree ℝ)→View g
  | .vertex b => .leaf b
  | .join l _ _ => .left (fallback l)

def view (xs : List (Site g)) := (NativeVirtualTree.build g xs).getD (fallback g)

theorem contained (xs : List (Site g)) (x : Site g) (listed : x∈xs) :
    ∃y,(view xs).site y=x := by
  have yes := (NativeVirtualTree.build_exact g xs x).mpr listed
  cases made : NativeVirtualTree.build g xs with
  | none => simp [made,NativeVirtualTree.Contains] at yes
  | some v =>
    change (NativeVirtualTree.build g xs).elim False (fun v => ∃y,v.site y=x) at yes
    have selected : view xs=v := by simp only [view,made,Option.getD_some]
    rw [selected]
    simpa only [made,Option.elim_some] using yes

def ticket (j : Fin b) (v : View g) (p : NativeWarmPaths.Spine v.tree) (enabled : Vector Bool n) (i : Fin n) :=
  let central := NativeSoftBodyFusedMaster.center p
  let t := addr.decode i
  if enabled.get i=true ∧ owner i=some j ∧ loc.ports.ticketRoot t=loc.ports.root then
    (v.project (loc.address (loc.ports.ticket t))).getD central
  else central

def make (j : Fin b) (xs : List (Site g)) (enabled : Vector Bool n) : Template n g :=
  let v := view xs
  let p := NativeWarmPaths.spine (NativeCutPatches.index v.tree)
  ⟨v,p,Vector.ofFn (ticket loc addr owner j v p enabled),0⟩

theorem atIndex (j : Fin b) (xs : List (Site g)) (enabled : Vector Bool n) (i : Fin n) :
    let row := make loc addr owner j xs enabled
    row.tickets.get i=ticket loc addr owner j row.view row.spine enabled i :=
  Vector.getElem_ofFn i.isLt

def templates (slots : Handles A h) (tickets : List T) :=
  let all := catalogue loc addr owner body slots tickets
  let index := buckets all
  let valid := enrolled (tickets.map addr.slot) (Vector.replicate n false)
  Vector.ofFn (fun j => make loc addr owner j ((index.get j).map Prod.snd) valid)

variable (slots : Handles A h) (tickets : List T)

private theorem template (j : Fin b) :
    (templates loc addr owner body slots tickets).get j=make loc addr owner j
      (((buckets (catalogue loc addr owner body slots tickets)).get j).map Prod.snd)
      (enrolled (tickets.map addr.slot) (Vector.replicate n false)) := Vector.getElem_ofFn j.isLt

theorem named (a : A) (i : Fin (2^h)) (present : slots.names.get i=some a) (j : Fin b)
    (assigned : body (loc.address a)=some j) :
    ∃x,((templates loc addr owner body slots tickets).get j).view.site x=loc.address a := by
  rw [template]
  apply contained
  apply (recorded _ _ _).mpr
  apply List.mem_append_left
  apply List.mem_filterMap.mpr
  refine ⟨a,List.mem_filterMap.mpr ⟨some a,?_,rfl⟩,?_⟩
  · have room : i.val<slots.names.toList.length := by simpa only [Vector.length_toList] using i.isLt
    have found := List.getElem_mem (l:=slots.names.toList) (n:=i.val) room
    have read : slots.names.toList[i.val]=some a := present
    rw [read] at found
    exact found
  · simp [callback,assigned]

theorem located (t : T) (j : Fin b) (registered : t∈tickets)
    (assigned : owner (addr.slot t)=some j) (sameRoot : loc.ports.ticketRoot t=loc.ports.root) :
    let plan := (templates loc addr owner body slots tickets).get j
    plan.view.site (plan.tickets.get (addr.slot t))=loc.address (loc.ports.ticket t) := by
  let all := catalogue loc addr owner body slots tickets
  let support := ((buckets all).get j).map Prod.snd
  let chosen := view support
  let mask := enrolled (tickets.map addr.slot) (Vector.replicate n false)
  have mem : loc.address (loc.ports.ticket t)∈support := by
    apply (recorded _ _ _).mpr
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨t,registered,by simp [passive,sameRoot,assigned]⟩)
  obtain ⟨y,read⟩ := contained support _ mem
  have yes : mask.get (addr.slot t)=true := (enrolled_at _ _ _).mpr (.inl (List.mem_map_of_mem registered))
  have found : chosen.project (loc.address (loc.ports.ticket t))=some y := (chosen.project_exact _ _).mpr read
  rw [template]
  change chosen.site ((make loc addr owner j support mask).tickets.get (addr.slot t))=_
  rw [atIndex]
  change chosen.site (ticket loc addr owner j chosen _ mask (addr.slot t))=_
  simp only [ticket,addr.decode_slot,yes,assigned,sameRoot,true_and,if_true,found,Option.getD_some]
  exact read

theorem excluded (j : Fin b) (xs : List (Site g)) (enabled : Vector Bool n) (i : Fin n)
    (outside : ¬(enabled.get i=true ∧ owner i=some j ∧ loc.ports.ticketRoot (addr.decode i)=loc.ports.root)) :
    let t := make loc addr owner j xs enabled
    (NativeSoftBodyGrowingDirectory.compile t).directory.membership.get i=none := by
  let t := make loc addr owner j xs enabled
  have site : t.tickets.get i=NativeSoftBodyFusedMaster.center t.spine := by
    rw [show t.tickets.get i=ticket loc addr owner j t.view t.spine enabled i from atIndex loc addr owner j xs enabled i]
    exact if_neg outside
  have cell : (NativeSoftBodyGrowingDirectory.compile t).directory.membership.get i=
      NativeSoftBodyFusedRoster.locate t.spine (t.tickets.get i) := Vector.getElem_map ..
  exact cell.trans ((NativeSoftBodyFusedRoster.centered t.spine _).mpr site)

end UndirectedSSSP.NativeSoftBodyGrowingSupport
