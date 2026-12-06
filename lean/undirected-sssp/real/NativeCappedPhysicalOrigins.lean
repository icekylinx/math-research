import NativeCappedShape
import NativeCappedAuxRoster
import NativeCappedSentinels

/-! Recover each packed child's original leaf coordinate and its exact
named portion of the padded tape. The same rank belongs to the child's
auxiliary tree and the original site visited by its route. -/

namespace UndirectedSSSP.NativeCappedPhysicalOrigins

open NativeColdFrontier (Head Child emit children)
open NativeColdGeometry (View Tree Fits)
open NativeColdRegistration (Valid)
open NativeCappedAuxRoster (cell)
open NativeCappedSentinels (Tagged)
open NativeColdTerminal (Route)
open NativeClockBlueprint (size)
open OrderedCuts (rank)
open MarkTree (Site)
variable {read : Nat → Option A} {reserve : Nat → ℝ} {id lo : Nat}

def offset : Route w t u → Nat
  | .here _ => 0
  | .left p => offset p
  | @Route.right _ l _ _ p => offset p+rank.lpack l

theorem position (r : Route w t u) (x : Site u) : rank (NativeCappedShape.embed r x)=offset r+rank x := by
  induction r with
  | here => simp [offset,NativeCappedShape.embed]
  | left p ih => exact ih (.left x)
  | right p ih => simpa only [offset,NativeCappedShape.embed,rank,Nat.add_assoc] using ih (.right x)

theorem band (q : Head A t) (valid : Valid read reserve id lo (q.view (p:=p))) :
    Fits read lo (lo+rank.lpack t) (some q.segment) := by
  have ok := NativeColdRegistration.bounds valid
  cases q <;> exact ok

theorem id_eq (q : Head A t) (valid : Valid read reserve id lo (q.view (p:=p))) : q.id=id := by
  cases q <;> exact valid.1

theorem located (v : View A p t) (good : Valid read reserve id lo v) (i : Nat)
    (lower : lo≤i) (upper : i<lo+rank.lpack t) (exists_ : (read i).isSome) : Tagged (.real i) v := by
  induction v generalizing id lo with
  | quiet =>
    have no := good i lower upper
    rw [no] at exists_;contradiction
  | real b j r a =>
    simp only [rank.lpack] at upper
    have eq : lo=i := by omega
    exact congrArg NativeColdAuxiliary.Key.real (good.2.1.trans eq)
  | @share l r w j b left right il ir =>
    by_cases first : i<lo+rank.lpack l
    · exact .inl (il good.2.2.1 lower first)
    · exact .inr (ir good.2.2.2 (le_of_not_gt first) (by simpa [rank.lpack,Nat.add_assoc] using upper))
  | @clock p l r w pos rad j b left right il ir =>
    by_cases first : i<lo+rank.lpack l
    · exact .inr (.inl (il good.2.2.2.2.1 lower first))
    · exact .inr (.inr (ir good.2.2.2.2.2 (le_of_not_gt first) (by simpa [rank.lpack,Nat.add_assoc] using upper)))

theorem rankSite (q : Head A t) (v : Valid read reserve id lo (q.view (p:=p))) (i : Nat)
    (in_ : q.segment.first≤i ∧ i≤q.segment.last) (active : (read i).isSome) :
    ∃x : Site (NativeColdDirectory.erase (cell q).tree),(cell q).key x=.real i := by
  have fits := band q v
  have top : Valid read reserve id lo (q.view (p:=none)) := by
    cases q with
    | real => exact v
    | clock => exact ⟨v.1,v.2.1,by simp,v.2.2.2⟩
  have seen := NativeCappedSentinels.rooted _ (q.view (p:=none))
    (located _ top i (fits.1.trans in_.1) (in_.2.trans_lt fits.2.2.1) active)
  have found := (NativeCappedSentinels.site _ _).mp seen
  cases q <;> exact found

def Origin (base endId : Nat) (c : Child A w t) :=
  ∃id,Valid read reserve id (base+offset c.route) (c.head.view (p:=some w)) ∧ id+size c.tree≤endId

theorem emitted (v : View A (some w) t) (r : Route w home t) (start base : Nat)
    (good : Valid read reserve start (base+offset r) v) (c : Child A w home) (mem : c∈emit v r []) :
    Origin (read:=read) (reserve:=reserve) base (start+size t) c := by
  induction t generalizing start with
  | vertex b =>
    cases v with
    | quiet => simp [emit] at mem
    | real => rw [emit] at mem;obtain rfl := List.mem_singleton.mp mem;exact ⟨start,good,le_rfl⟩
  | join l w' r' il ir =>
    cases v with
    | quiet => simp [emit] at mem
    | clock => rw [emit] at mem;obtain rfl := List.mem_singleton.mp mem;exact ⟨start,good,le_rfl⟩
    | share w j b left right =>
      rw [emit,←List.nil_append (emit right (.right r) []),NativeColdFrontier.suffix] at mem
      rcases List.mem_append.mp mem with left_|right_
      · obtain ⟨i,ok,cap⟩ := il left (.left r) _ good.2.2.1 left_
        exact ⟨i,ok,by simp only [size];omega⟩
      · have rule : Valid read reserve (start+1+size l) (base+offset (.right (r:=r') r)) right := by
          simpa [offset,Nat.add_assoc] using good.2.2.2
        obtain ⟨i,ok,cap⟩ := ir right (.right r) _ rule right_
        exact ⟨i,ok,by simp only [size];omega⟩

theorem direct {l r : Tree} (left : View A (some w) l) (right : View A (some w) r)
    (before : Valid read reserve (id+1) lo left) (after_ : Valid read reserve (id+1+size l) (lo+rank.lpack l) right)
    (c : Child A w (.join l w r)) (present : c∈children left right) :
    Origin (read:=read) (reserve:=reserve) lo (id+size (.join l w r)) c := by
  let head := Route.here (w:=w) (.join l w r)
  change c∈emit left (.left head) (emit right (.right head) []) at present
  rw [←List.nil_append (emit right (.right head) []),NativeColdFrontier.suffix] at present
  rcases List.mem_append.mp present with a|b
  · obtain ⟨i,ok,bound⟩ := emitted left (.left head) (id+1) lo (by simpa [head,offset] using before) c a
    exact ⟨i,ok,by simp only [size];omega⟩
  · obtain ⟨i,ok,bound⟩ := emitted right (.right head) (id+1+size l) lo (by simpa [head,offset] using after_) c b
    exact ⟨i,ok,by simp only [size];omega⟩

end UndirectedSSSP.NativeCappedPhysicalOrigins
