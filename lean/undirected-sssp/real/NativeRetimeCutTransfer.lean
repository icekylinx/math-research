import NativeRetimeProjection
/-! An actual normalized cutoff is evaluated at the forward image
of each old address. Every paid old barrier therefore remains a
sufficient payment in the normalized chronology. -/
noncomputable section
namespace UndirectedSSSP.NativeRetimeCutTransfer
open scoped NNReal
open NativeRetimePayment (Fits forward backward)
open NativeRetimeProjection (sample state member location)
open NativeSchedule (Positioned)
open NativePhysicalCalendar (Sample Addressing)
open ProxyCalendar.ObservedForest (barrier Nonnegative)
open NativeCappedScalarOrder (Order)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {t u : MarkTree.Tree ℝ} {A T : Type} (fit : Fits t u)
  (s : NativeColdPhysical.State A T u k) (lo : ℝ) (hi : NativeCuts.Cut ℝ)
  (placed : ∀x∈s.samples,Positioned lo hi x.reading) (sorted : Order s.samples)

include sorted placed in
theorem earlier {a b : Sample A T t} (sent : a∈(state fit s).samples) (seen : b∈(state fit s).samples)
    (v : Site t) (apart : a.reading.address≠v) (price : ℝ) (paid : a.reading.event.key+barrier a.reading.address v≤price)
    (due : (b.reading.cut v).Admits price) : a.reading.event.serial<b.reading.event.serial := by
  obtain ⟨x,hx,rfl⟩ := (member fit s a).mp sent
  obtain ⟨y,hy,rfl⟩ := (member fit s b).mp seen
  have diff : x.reading.address≠forward fit v := by
    intro eq;apply apart
    exact (congrArg (backward fit) eq).trans (NativeRetimePayment.inverse fit v)
  exact NativeCappedScalarOrder.writer_before _ sorted lo hi placed hx hy (forward fit v) diff price
    ((add_le_add_right (NativeRetimeProjection.oldBarrier fit x v) _).trans paid) due

include placed in
theorem gate [DecidableEq T] (loc : Addressing A T t) {x : Sample A T t} (seen : x∈(state fit s).samples)
    (i : T) (price : ℝ≥0) (due : loc.ports.ticketRoot i<loc.ports.root ∨
      loc.ports.ticketRoot i=loc.ports.root ∧ loc.ports.adjust i price+barrier (loc.address (loc.ports.ticket i)) x.reading.address≤x.reading.event.key) :
    NativePassiveReceipts.admits loc x i price := by
  obtain ⟨x,hx,rfl⟩ := (member fit s x).mp seen
  apply NativePhysicalCalendar.gate_deadline (location fit loc) (placed x hx)
  apply due.imp_right
  rintro ⟨home,paid⟩
  refine ⟨home,?_⟩
  have bound := NativeRetimeProjection.barrier_le fit (loc.address (loc.ports.ticket i)) (backward fit x.reading.address)
  rw [NativeRetimePayment.onto] at bound
  exact (add_le_add_right bound _).trans paid

include placed sorted in
theorem deadline (nn : Nonnegative u) {a b y : Sample A T t}
    (sent : a∈(state fit s).samples) (used : b∈(state fit s).samples) (seen : y∈(state fit s).samples)
    (prior : a.reading.event.serial≤b.reading.event.serial) (apart : b.reading.address≠y.reading.address)
    (target : ProxyCalendar.Fire) (price limit : ℝ) (value : price≤limit)
    (paid : b.reading.event.key+barrier b.reading.address y.reading.address≤limit)
    (received : let offer := ProxyCalendar.emit a.reading.event target price (fun _ => a.reading.cut y.reading.address)
      offer.sentAt<y.reading.event.serial → y.reading.event.key≤max lo offer.scalar) : y.reading.event.key≤limit := by
  obtain ⟨x,hx,rfl⟩ := (member fit s a).mp sent
  obtain ⟨v,hv,rfl⟩ := (member fit s b).mp used
  obtain ⟨w,hw,rfl⟩ := (member fit s y).mp seen
  have different : v.reading.address≠w.reading.address := fun e => apart (congrArg (backward fit) e)
  have bound := NativeRetimeProjection.oldBarrier fit v (backward fit w.reading.address)
  rw [NativeRetimePayment.onto] at bound
  apply NativeCappedScalarOrder.deadline _ sorted lo hi placed nn hx hv hw prior different target price limit value ((add_le_add_right bound _).trans paid)
  change (let offer := ProxyCalendar.emit x.reading.event target price (fun _ => x.reading.cut (forward fit (backward fit w.reading.address)))
          offer.sentAt<w.reading.event.serial → w.reading.event.key≤max lo offer.scalar) at received
  rwa [NativeRetimePayment.onto] at received

end UndirectedSSSP.NativeRetimeCutTransfer
