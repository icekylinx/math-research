import NativeSubatomStageFacts

/-! The emitting event selects an invariant part of the graph. Earlier
events cannot cross its boundary. Within this part rounded prices are
monotone up to the event, and an earlier strictly lower class has true
price strictly below the new level. This last implication is needed
for the strict-light child quotient. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomReplayFence
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomStageFacts (smallName blockName home Proper)
open NativeSubatomGateFence (Active Awake limit)
open NativeSubatomReplayStages (Item Stage Before)
open NativeSubatomMergeEdges (Point)
open ReferenceGateWindows (Windows GlobalPred)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "I" => Item es conn s j

def area (q : I) (x : Point n) : Prop := match q.1 with
  | .tiny c => smallName es conn s j x=some c
  | .privateBlock c => blockName es conn s j x=some c
  | .shared => Active es conn s j q.2.2 x

def Safe (p q : I) :=
  (area es conn s j q p.2.1.tail ↔ area es conn s j q p.2.1.head) ∧
  (area es conn s j q p.2.1.tail → p.2.2≤q.2.2 ∧ (p.2.2<q.2.2 → p.2.1.height<q.2.2))

theorem reflected {k : Nat} (t : Windows k) {i j : Nat} {p q : ℝ≥0} (a : GlobalPred t i p) (b : GlobalPred t j q)
    (less : t.value i<t.value j) : p<t.value j := by
  by_contra! no
  have inside : j<t.values.size := by have bound := b.1;omega
  have low := a.2.2.2 ⟨j,inside⟩ no
  have high : i<t.values.size := by have bound := a.1;omega
  exact less.not_ge (NativeSubatomStagePrices.ascending t low high)

theorem starts (q : I) (valid : Proper es conn s j q) : area es conn s j q q.2.1.tail := by
  obtain ⟨kind,r⟩ := q
  cases kind <;> exact valid.1

theorem safe (p q : I) (goodP : Proper es conn s j p) (goodQ : Proper es conn s j q) (order : Before es conn s j p q) :
    Safe es conn s j p q := by
  obtain ⟨kp,p⟩ := p
  obtain ⟨kq,q⟩ := q
  cases kp with
  | tiny a =>
    obtain ⟨lt_,rt,lb,rb,fee,cheap,cap⟩ := goodP
    cases kq with
    | tiny b =>
      change (smallName es conn s j p.1.tail=some b ↔ smallName es conn s j p.1.head=some b) ∧ _
      rw [lt_,rt]
      refine ⟨Iff.rfl,fun member => ⟨order (Option.some.inj (lt_.symm.trans member)),fun h => fee ▸ h⟩⟩
    | privateBlock b =>
      obtain ⟨_,_,_,_,lo,_⟩ := goodQ
      change (blockName es conn s j p.1.tail=some b ↔ blockName es conn s j p.1.head=some b) ∧ _
      rw [lb,rb]
      refine ⟨Iff.rfl,?_⟩
      intro present
      have eq := Option.some.inj (lb.symm.trans present)
      have below := cheap.trans_le (eq.symm ▸ lo)
      exact ⟨fee.trans_le below.le,fun _ => below⟩
    | shared =>
      have atL := NativeSubatomStageFacts.active es conn s j _ _ lb q.2
      have atR := NativeSubatomStageFacts.active es conn s j _ _ rb q.2
      exact ⟨atL.trans atR.symm,fun yes =>
        ⟨fee.trans_le (cap.trans (NativeSubatomStageFacts.upper es conn s j _ _ (atL.mp yes))),fun h => fee ▸ h⟩⟩
  | privateBlock a =>
    obtain ⟨lb,rb,isolated,cap,_,i,cutI,priceI⟩ := goodP
    cases kq with
    | tiny _ => exact False.elim order
    | privateBlock b =>
      obtain ⟨_,_,_,_,_,k,cutK,priceK⟩ := goodQ
      change (blockName es conn s j p.1.tail=some b ↔ blockName es conn s j p.1.head=some b) ∧ _
      rw [lb,rb]
      refine ⟨Iff.rfl,?_⟩
      intro mem
      obtain rfl := Option.some.inj (lb.symm.trans mem)
      exact ⟨order rfl,fun h => (reflected _ cutI cutK (priceI.trans_lt (h.trans_eq priceK.symm))).trans_eq priceK⟩
    | shared =>
      have atL := NativeSubatomStageFacts.active es conn s j _ _ lb q.2
      have atR := NativeSubatomStageFacts.active es conn s j _ _ rb q.2
      refine ⟨atL.trans atR.symm,?_⟩
      intro yes
      have active := atL.mp yes
      simp only [Awake,isolated] at active
      have below := cap.trans_lt active
      exact ⟨priceI.symm.trans_le (cutI.2.1.trans below.le),fun _ => below⟩
  | shared =>
    obtain ⟨l,r,src⟩ := goodP
    cases kq with
    | tiny _ | privateBlock _ => exact False.elim order
    | shared =>
      obtain ⟨_,_,dest⟩ := goodQ
      have left := NativeSubatomGateFence.active_mono es conn s j order _ l
      have right := NativeSubatomGateFence.active_mono es conn s j order _ r
      refine ⟨⟨fun _ => right,fun _ => left⟩,fun _ => ⟨order,?_⟩⟩
      intro lt_
      rcases src with ⟨z,f⟩|⟨i,pi,vi⟩
      · exact z.trans_lt (f ▸ lt_)
      · rcases dest with ⟨_,zero⟩|⟨k,pk,vk⟩
        · exact False.elim (zero_le.not_gt (lt_.trans_eq zero))
        · exact (reflected _ pi pk (vi.trans_lt (lt_.trans_eq vk.symm))).trans_eq vk

theorem reflexive (q : I) (valid : Proper es conn s j q) : Safe es conn s j q q := by
  apply safe es conn s j q q valid valid
  obtain ⟨kind,r⟩ := q
  cases kind <;> first | exact fun _ => le_rfl | exact le_rfl

end UndirectedSSSP.NativeSubatomReplayFence
