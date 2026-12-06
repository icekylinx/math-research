import NativeBroadRows
import NativeOctaveBounds

/-! The common wide-grid arrays for the actual physical rows. Every
retained label supplies two exact local ranks and the numerical near
inequalities needed to align the origins. -/
noncomputable section
namespace UndirectedSSSP.NativeBroadTables
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeBroadSites (Class codes packed ranks base span)
open NativeBroadRows (Row Cross crossings links)
open NativeRoundedWide (W)
open NativeRadialEnvelope (Directed)
variable {n m h : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
variable (bank : Vector (Row q.addresses.size) h)
set_option quotPrecheck false
set_option maxHeartbeats 900000
local notation "N" => q.addresses.size
local notation "J" => 2*NativeRoundedWide.exponent N
local notation "I" => NativeShortMesh.mesh q

def input : NativeClassSpans.Input (packed q).size h :=
  let names := (packed q).roots
  let roots := NativeShellDiscovery.roots (I)
  let prices := (I).radius
  let groups := NativeNearComponents.groups (I)
  let step := (I).exponent
  ⟨links q bank,Vector.ofFn (fun c => NativeNearTables.positiveBase (prices.get (roots.get (names.get c)))),
    Vector.ofFn (fun c => (2*(groups.get (names.get c)).length)*step),J⟩
local notation "G" => input q bank
theorem base_at (a : Class q) : (G).base.get a=base q a := by
  have read : (G).base.get a=NativeNearTables.positiveBase ((I).radius.get ((NativeShellDiscovery.roots (I)).get (NativeBroadSites.short q a))) := Vector.getElem_ofFn a.isLt
  rw [read,NativeShellDiscovery.root_read]; rfl

theorem span_at (a : Class q) : (G).span.get a=span q a := Vector.getElem_ofFn a.isLt

abbrev block (a : Class q) := NativeClassSpans.block (G) a
abbrev bottom (a : Class q) := NativeClassSpans.bottom (G) (block q bank a)

def first (e : Fin h × Bool) := let a := bank.get e.1; if e.2 then a.head else a.tail
def last (e : Fin h × Bool) := let a := bank.get e.1; if e.2 then a.tail else a.head

def Used (a b : Class q) (t : Fin h × Bool) : Prop := ∃e∈crossings q bank,e.row=t.1 ∧
  (if t.2 then e.head=a ∧ e.tail=b else e.tail=a ∧ e.head=b)

theorem witness {a b : Class q} {t : Fin h × Bool} (used : Used q bank a b t) :
    let x := first q bank t
    let y := last q bank t
    (codes q).get x=some a ∧ (codes q).get y=some b ∧
    0<W q x ∧ 0<W q y ∧ W q x≤2^(J)*W q y ∧ W q y≤2^(J)*W q x := by
  obtain ⟨e,mem,row,way⟩ := used
  obtain ⟨_,near,start,stop⟩ := (NativeBroadRows.selected q bank e).mp mem
  have f : (2:ℝ≥0)^(J)=((2:ℝ≥0)^NativeRoundedWide.exponent N)^2 := by rw [Nat.mul_comm,pow_mul]
  obtain ⟨j,rev⟩ := t
  dsimp only at row
  subst j
  cases rev with
  | false =>
    obtain ⟨rfl,rfl⟩ := way
    exact ⟨start,stop,near.1,near.2.1,f ▸ near.2.2.1,f ▸ near.2.2.2⟩
  | true =>
    obtain ⟨rfl,rfl⟩ := way
    exact ⟨stop,start,near.2.1,near.1,f ▸ near.2.2.2,f ▸ near.2.2.1⟩

theorem directed (a b : Class q) : Directed (links q bank) a b ↔ ∃t,Used q bank a b t := by
  rw [NativeBroadRows.directed]
  constructor
  · rintro ⟨e,mem,hw|hw⟩
    · exact ⟨(e.row,false),e,mem,rfl,hw⟩
    · exact ⟨(e.row,true),e,mem,rfl,hw.2,hw.1⟩
  · rintro ⟨⟨i,rev⟩,e,mem,_,way⟩
    cases rev with
    | false => exact ⟨e,mem,.inl way⟩
    | true => exact ⟨e,mem,.inr ⟨way.2,way.1⟩⟩

theorem step {a b : Class q} (edge : Directed (G).edges a b) :
    (G).base.get b≤(G).base.get a*2^NativeClassSpans.allowance (G) a := by
  obtain ⟨t,pin⟩ := (directed q bank a b).mp edge
  let x := first q bank t
  let y := last q bank t
  obtain ⟨src,dst,px,py,_,hi⟩ := witness q bank pin
  obtain ⟨fit,source⟩ := NativeBroadSites.rooted q px src
  have target := (NativeBroadSites.rooted q py dst).2
  have read := base_at q bank
  have len := span_at q bank a
  rw [read,read,NativeClassSpans.allowance,len]
  calc
    base q b ≤ base q b*2^(ranks q).get y := le_mul_of_one_le_right' (one_le_pow₀ (by norm_num))
    _ = W q y := target.symm
    _ ≤ 2^(J)*W q x := hi
    _ = base q a*2^((ranks q).get x+(J)) := by rw [source,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right fit _)) zero_le

theorem ceiling (a : Class q) : base q a*2^span q a≤bottom q bank a*2^(NativeClassSpans.height (G)).get (block q bank a) := by
  have cap := NativeClassSpans.ceiling (G) (NativeBroadRows.mirror q bank) (step q bank) a
  have rb := base_at q bank a
  have rs := span_at q bank a
  rw [rb,rs] at cap; exact cap

theorem additions : (∑c : NativeClassSpans.Block (G),((NativeClassSpans.height (G)).get c+1))≤
    2*NativeShortCodes.size q*(I).exponent+(packed q).size*(J+1) := by
  rw [NativeClassSpans.additions,show (∑x : Class q,(G).span.get x)=(∑x : Class q,span q x) from Finset.sum_congr rfl (fun x _ => span_at q bank x)]
  have value := NativeBroadSites.volume q
  have count := NativeClassSpans.blocks_le (G)
  change _+(packed q).size*(J)+(NativeClassSpans.parts (G)).1≤_
  rw [Nat.mul_succ (packed q).size (J),←Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add_right value _) count

def ideal (a : Class q) := NativeOctaveBounds.index (G) a

theorem positive (a : Class q) : 0<(G).base.get a := by
  rw [base_at q bank a]
  exact NativeNearTables.base_pos (I) (NativeBroadSites.short q a)

theorem fits (a : Class q) : NativeOctaveOffsets.Fits (bottom q bank a) (base q a) (ideal q bank a) := by
  have f := NativeOctaveBounds.fits (G) (positive q bank) a
  rw [base_at q bank a] at f
  exact f

theorem horizon (a : Class q) : ideal q bank a+span q a≤(NativeClassSpans.height (G)).get (block q bank a) := by
  have bound := NativeOctaveBounds.horizon (G) (positive q bank) (NativeBroadRows.mirror q bank) (step q bank) a
  rw [span_at q bank a] at bound
  exact bound

end UndirectedSSSP.NativeBroadTables
