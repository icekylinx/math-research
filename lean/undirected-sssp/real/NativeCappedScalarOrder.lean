import NativeChronology
import NativePassiveReceipts

/-! A capped execution needs only a monotone sequence of archived tagged
cuts and the raw scalar bound at a real receiver. Together with the existing
physical cursor positions these give paid proxy delivery in either order,
and a strict serial comparison for every admitted exterior entry. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedScalarOrder
open NativeSchedule (Reading Positioned)
open NativeCuts (Cut)
open NativePhysicalCalendar (Sample)
open MarkTree (Site)
open ProxyCalendar.ObservedForest (barrier Nonnegative)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def Order (ss : List (Sample A T g)) := ∀x∈ss,∀y∈ss,x.reading.event.serial≤y.reading.event.serial →
  ∀u,(x.reading.cut u).Included (y.reading.cut u)

theorem admitted {cut : Cut ℝ} {d : ℝ} (enters : cut.Admits d) : d≤cut.endpoint := by
  cases flag : cut.closed <;> simp [Cut.Admits,flag] at enters <;> linarith

theorem own {lo : ℝ} {hi : Cut ℝ} (r : Reading g) (at_ : Positioned lo hi r) :
    (r.cut r.address).Admits r.event.key := by
  obtain ⟨_,_,_,cur,_,_,map,allow,site⟩ := at_
  rw [map,←site];exact allow

theorem bound {lo : ℝ} {hi : Cut ℝ} (r : Reading g) (at_ : Positioned lo hi r)
    (b : Site g) (different : r.address≠b) : (r.cut b).endpoint≤r.event.key+barrier r.address b := by
  obtain ⟨_,_,_,cur,_,_,map,_,site⟩ := at_
  rw [map,←site]
  exact NativeSchedule.encounter_floor cur b (site.symm ▸ different)

theorem earlier (ss : List (Sample A T g)) (sorted : Order ss) (lo : ℝ) (hi : Cut ℝ)
    (positioned : ∀x∈ss,Positioned lo hi x.reading) {ideal y : Sample A T g} (seen : y∈ss) (used : ideal∈ss)
    (prior : y.reading.event.serial≤ideal.reading.event.serial) (distinct : ideal.reading.address≠y.reading.address) :
    y.reading.event.key≤ideal.reading.event.key+barrier ideal.reading.address y.reading.address :=
  (admitted ((sorted y seen ideal used prior y.reading.address) (own y.reading (positioned y seen)))).trans
    (bound ideal.reading (positioned ideal used) y.reading.address distinct)

theorem writer_before (ss : List (Sample A T g)) (sorted : Order ss) (lo : ℝ) (hi : Cut ℝ)
    (positioned : ∀x∈ss,Positioned lo hi x.reading) {sender receiver : Sample A T g}
    (sent : sender∈ss) (seen : receiver∈ss) (dest : Site g) (different : sender.reading.address≠dest)
    (price : ℝ) (paid : sender.reading.event.key+barrier sender.reading.address dest≤price)
    (due : (receiver.reading.cut dest).Admits price) : sender.reading.event.serial<receiver.reading.event.serial := by
  by_contra! reversed
  have excluded := NativePhysicalCalendar.reading_writer_excluded (positioned sender sent) dest different
  exact excluded ((sender.reading.cut dest).downward paid (sorted receiver seen sender sent reversed dest due))

theorem deadline (ss : List (Sample A T g)) (sorted : Order ss) (lo : ℝ) (hi : Cut ℝ)
    (where_ : ∀x∈ss,Positioned lo hi x.reading) (nn : Nonnegative g)
    {past ideal y : Sample A T g} (sent : past∈ss) (used : ideal∈ss) (receiver : y∈ss)
    (order : past.reading.event.serial≤ideal.reading.event.serial) (different : ideal.reading.address≠y.reading.address)
    (target : ProxyCalendar.Fire) (price limit : ℝ) (value : price≤limit)
    (paid : ideal.reading.event.key+barrier ideal.reading.address y.reading.address≤limit)
    (received : let offer := ProxyCalendar.emit past.reading.event target price (fun _ => past.reading.cut y.reading.address)
      offer.sentAt<y.reading.event.serial → y.reading.event.key≤max lo offer.scalar) :
    y.reading.event.key≤limit := by
  by_cases prior : y.reading.event.serial≤ideal.reading.event.serial
  · exact (earlier ss sorted lo hi where_ receiver used prior different).trans paid
  · have boundary := (ProxyCalendar.endpoint_mono (sorted past sent ideal used order y.reading.address)).trans
      (bound ideal.reading (where_ ideal used) y.reading.address different)
    have opening := (where_ ideal used).1.1.trans
      ((le_add_of_nonneg_right (ProxyCalendar.ObservedForest.barrier_nonneg nn ideal.reading.address y.reading.address)).trans paid)
    have raw := received (order.trans_lt (lt_of_not_ge prior))
    apply raw.trans (max_le opening ?_)
    change (if past.reading.event.root=target.root then max price (past.reading.cut y.reading.address).endpoint else price)≤limit
    split
    · exact max_le value (boundary.trans paid)
    · exact value

end UndirectedSSSP.NativeCappedScalarOrder
