import NativeAssignedPairMinimum
import NativePhysicalAtomOffers

/-! Batch currency for both directions of every actual atom road. Its two
sort directories use the physical source vertex range. The output range
is the number of requested occurrences, even for parallel requests. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1700000
namespace UndirectedSSSP.NativeAssignedAtomMinimum
open scoped NNReal
open NativeCertificateRouter (Quote)
open NativeRetimeMixedService (Offer)
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {prep : Prepared q (seed q limit) (back q limit)}
  {cap : NativeAtomCapIndex.Compiled q limit} {bank : Bank q limit prep cap ε}
  {f : Forest bank} {d : Directory bank f} {fees : Fees q ε}
  (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => NativeMemoryJobs.Handle q D
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "ss" => NativePlanningLegs.points q
local notation "pts" => NativeCappedMemory.anchors q P D
local notation "origin" => NativeMemoryCertificateOrigins.origin out eps
local notation "on" => NativeMemoryJobs.enabled q P D
local notation "N" => NativeGraftSourceProgram.oldCount q

def reverse {A V I : Type*} {graph : OriginalOutput.Graph V ℝ≥0 I} {anchors : NativeClockGaps.Anchors A V}
    (e : Offer graph anchors) : Offer graph anchors :=
  ⟨e.dst,e.src,⟨e.road.amount,⟨e.road.leg.back,e.road.priced⟩⟩⟩

def ports (bank : Bank q limit prep cap ε) :=
  (bank.rows.toList.filterMap id).flatMap (NativePhysicalAtomOffers.ports eps)
def stock (bank : Bank q limit prep cap ε) :=
  let issued := ports eps bank
  issued++issued.map reverse

def key (e : Offer G ss) : Fin N×Fin N := (e.src,e.dst)
def price (e : Offer G ss) := e.road.amount

variable {k : Nat}
def queries (pairs : Vector (NativeMemoryJobs.Handle q (out.forest eps) × NativeMemoryJobs.Handle q (out.forest eps)) k) :
    Vector (Fin (NativeGraftSourceProgram.oldCount q) × Fin (NativeGraftSourceProgram.oldCount q)) k :=
  pairs.map fun p => (NativeMemoryCertificateOrigins.origin out eps p.1,NativeMemoryCertificateOrigins.origin out eps p.2)
local notation "offers" => stock eps bank
def cache (pairs : Vector (NativeMemoryJobs.Handle q (out.forest eps) × NativeMemoryJobs.Handle q (out.forest eps)) k) :
    Vector (Option (Offer G ss)) k :=
  NativeAssignedPairMinimum.build (key (q:=q)) (price (q:=q)) (queries out eps pairs) (stock eps bank)

theorem underlying (x y : H) (r : Offer G pts)
    (offered : r∈NativePhysicalAtomOffers.pair out eps (NativePhysicalAtomOffers.directory eps bank) x y) :
    ∃a∈ports eps bank,a.src=origin x ∧ a.dst=origin y ∧ a.road.amount=r.road.amount ∧
      on x=true ∧ on y=true := by
  unfold NativePhysicalAtomOffers.pair at offered
  split at offered
  next hx =>
    split at offered
    next hy =>
      obtain ⟨a,inBucket,selected⟩ := List.mem_filterMap.mp offered
      split at selected
      next src =>
        split at selected
        next dst =>
          obtain rfl := Option.some.inj selected
          rw [NativePhysicalAtomOffers.directory,BusinessIndex.bucketed_at] at inBucket
          exact ⟨a,(List.mem_filter.mp inBucket).1,src,dst,rfl,hx,hy⟩
        next => contradiction
      next => contradiction
    next => contradiction
  next => contradiction

theorem input_volume : (offers).length=2*(ports eps bank).length := by
  simp [stock,two_mul]

theorem work (pairs : Vector (NativeMemoryJobs.Handle q (out.forest eps) × NativeMemoryJobs.Handle q (out.forest eps)) k) :
    NativeAssignedPairMinimum.work (key (q:=q)) (price (q:=q)) (queries out eps pairs) offers≤
      N+N+k+9*(2*(ports eps bank).length+k) := by
  rw [←input_volume (bank:=bank) eps]
  exact NativeAssignedPairMinimum.bound (key (q:=q)) (price (q:=q)) (queries out eps pairs) (stock eps bank)

private theorem receipt (pairs : Vector (NativeMemoryJobs.Handle q (out.forest eps) × NativeMemoryJobs.Handle q (out.forest eps)) k) (i : Fin k) (bid : Offer G ss) (hit : (cache out eps pairs).get i=some bid) :
    bid∈offers ∧ key bid=(queries out eps pairs).get i := by
  by_cases yes : ∃b∈offers,key b=(queries out eps pairs).get i
  · obtain ⟨b,inStock,atKey⟩ := yes
    obtain ⟨c,member,same,old,_⟩ := NativeAssignedPairMinimum.purchase (key (q:=q)) (price (q:=q))
      (queries out eps pairs) offers i b inStock atKey
    have eq : c=bid := Option.some.inj (old.symm.trans hit)
    subst bid
    exact ⟨member,same⟩
  · have empty := NativeAssignedPairMinimum.absent (key (q:=q)) (price (q:=q)) (queries out eps pairs) offers i
      (fun a h eq => yes ⟨a,h,eq⟩)
    change (cache out eps pairs).get i=none at empty
    rw [empty] at hit
    contradiction

private def liftSaved (value : Option X) (route : ∀a,value=some a→Y) : Option Y := by
  cases value with
  | none => exact none
  | some a => exact some (route a rfl)

private theorem liftSaved_map (value : Option X) (route : ∀a,value=some a→Y) (measure : Y→Z) (quote : X→Z)
    (same : ∀a (yes : value=some a),measure (route a yes)=quote a) :
    (liftSaved value route).map measure=value.map quote := by
  cases value with
  | none => rfl
  | some a => exact congrArg some (same a rfl)

def read (pairs : Vector (NativeMemoryJobs.Handle q (out.forest eps) × NativeMemoryJobs.Handle q (out.forest eps)) k) : (i : Fin k)→Option (Quote G pts (pairs.get i).1 (pairs.get i).2) :=
  let table := cache out eps pairs
  fun i =>
    let p : NativeMemoryJobs.Handle q (out.forest eps) × NativeMemoryJobs.Handle q (out.forest eps) := pairs.get i
    if hx : on p.1=true then if hy : on p.2=true then
      liftSaved (table.get i) fun r saved => by
        have here : (queries out eps pairs).get i=(origin p.1,origin p.2) := Vector.getElem_map ..
        have eq := (receipt out eps pairs i r saved).2.trans here
        exact (NativePhysicalAtomOffers.lift out eps p.1 p.2 hx hy r (congrArg Prod.fst eq) (congrArg Prod.snd eq)).road
    else none else none

theorem read_price (pairs : Vector (NativeMemoryJobs.Handle q (out.forest eps) × NativeMemoryJobs.Handle q (out.forest eps)) k) (i : Fin k) (left : on (pairs.get i).1=true) (right : on (pairs.get i).2=true) :
    ((read out eps pairs i).map (fun q => q.amount))=((cache out eps pairs).get i).map price := by
  simp only [read,dite_eq_left left,dite_eq_left right]
  apply liftSaved_map
  intro r saved
  rfl

theorem bid (pairs : Vector (NativeMemoryJobs.Handle q (out.forest eps) × NativeMemoryJobs.Handle q (out.forest eps)) k) (i : Fin k) (left : on (pairs.get i).1=true) (right : on (pairs.get i).2=true)
    (a : Offer G ss) (listed : a∈offers) (atA : key a=(queries out eps pairs).get i) :
    ∃q,read out eps pairs i=some q ∧ q.amount≤a.road.amount := by
  obtain ⟨best,_,_,chosen,least⟩ := NativeAssignedPairMinimum.purchase (key (q:=q)) (price (q:=q))
    (queries out eps pairs) offers i a listed atA
  have equal := read_price out eps pairs i left right
  change (cache out eps pairs).get i=some best at chosen
  rw [chosen,Option.map_some] at equal
  obtain ⟨got,hit,num⟩ := Option.map_eq_some_iff.mp equal
  exact ⟨got,hit,num.le.trans (least a listed atA)⟩

theorem repeated (pairs : Vector (NativeMemoryJobs.Handle q (out.forest eps) × NativeMemoryJobs.Handle q (out.forest eps)) k) {l : Nat} (others : Vector (H×H) l) (i : Fin k) (j : Fin l)
    (same : pairs.get i=others.get j) :
    ((read out eps pairs i).map (fun q => q.amount))=((read out eps others j).map (fun q => q.amount)) := by
  by_cases left : on (pairs.get i).1=true
  · by_cases right : on (pairs.get i).2=true
    · rw [read_price out eps pairs i left right,read_price out eps others j (same ▸ left) (same ▸ right)]
      apply NativeAssignedPairMinimum.amounts
      let name := fun p : H×H => (origin p.1,origin p.2)
      calc
        _=name (pairs.get i) := Vector.getElem_map ..
        _=name (others.get j) := congrArg name same
        _=_ := (show (queries out eps others).get j=name (others.get j) from Vector.getElem_map ..).symm
    · have noRight : ¬on (others.get j).2=true := same ▸ right
      simp only [read,dite_eq_left left,dite_eq_left (same ▸ left),dite_eq_right right,dite_eq_right noRight,Option.map_none]
  · have noLeft : ¬on (others.get j).1=true := same ▸ left
    simp only [read,dite_eq_right left,dite_eq_right noLeft,Option.map_none]

end UndirectedSSSP.NativeAssignedAtomMinimum
