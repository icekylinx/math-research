import NativeBranchGapCharges

/-! Sum the registered representative gaps, divided by the physical width of
their own tree piece. A separating cut has its edge in that piece and its
price below twice the scaled calendar width. The geometric tail is paid only
by the distinct retained MST rows. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchGapBills
open scoped NNReal
open NativeSmallBranchInput (Input rooted Step)
open NativeBranchPieces (Piece piece)
open NativeNamedPreorderCuts (Cut cuts)
open NativeBranchGapDistances (cross quote)
open NativeBranchGapCharges (pairs)
open LocalArms (Uses)
open Bottleneck (Path)
set_option quotPrecheck false
variable {n m h : Nat} (P : Input n m h)
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "rad" => NativeSmallBranchMetrics.radius P
local notation "win" => (NativeBranchWindows.windows G).get
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "tree" => (rooted P).tree
abbrev Key := Piece P × Nat

def name (x : Fin n) : Key P := (piece P x,(win x).lowRank)
def roster (b : Key P) := (NativeBranchPieceBanks.reps P).filter (fun x => decide (name P x=b ∧ 0<rad x))
def active := (((NativeBranchPieceBanks.reps P).filter (fun x => decide (0<rad x))).map (name P)).toFinset

def base (a : Piece P) := NativeBranchTables.base G (comp (NativeBranchPieces.root P a))
def width (b : Key P) := base P b.1*2^b.2
def owner (c : Cut n m) := piece P (P.edges.get c.id).left
def weight (c : Cut n m) := (P.edges.get c.id).weight

private theorem reaches (x : Fin n) : Path (Step P.edges P.retained (·≤rad x)) P.source x := by
  obtain ⟨site,src,vs,ds,path,_⟩ := NativeSmallBranchMetrics.traced P x
  have route {r vs ds} (walk : ReferenceFineMetrics.Trail P.edges P.retained (NativeSmallBranchMetrics.mark P) r vs ds) :
      Path (Step P.edges P.retained (·≤r.radius)) r.item.host r.item.record.site := by
    induction walk with
    | root => exact .nil _
    | @step old _ _ z i _ edge kept _ ih =>
      exact (ih.mono (fun ⟨j,marked,inc,low⟩ => ⟨j,marked,inc,low.trans (le_max_left _ _)⟩)).append
        (.cons ⟨i,kept,edge,le_max_right _ _⟩ (.nil _))
  have got := route path
  rwa [src,site] at got

theorem charged_edge {c : Cut n m} (stored : c∈cuts tree) {x y : Fin n} {j : Fin m}
    (held : j∈P.retained) (edge : Uses P.edges x j y) (change : decide (x∈c.below)≠decide (y∈c.below)) : j=c.id := by
  let f := NativeNamedPreorderCuts.fundamental (rooted P).valid stored
  apply f.only j ((NativeSmallBranchTree.member P j).mp held)
  change decide ((P.edges.get j).left∈c.below)≠decide ((P.edges.get j).right∈c.below)
  obtain ⟨r,look,_,dir⟩ := edge
  obtain rfl := Option.some.inj look
  rcases dir with ⟨l,r⟩|⟨r,l⟩ <;> rw [l,r] <;> first | exact change | exact Ne.symm change

theorem witness {α : Type*} {R : α→α→Prop} {x y : α} (p : Path R x y) (side : α→Bool)
    (changes : side x≠side y) : ∃u v,Path R x u ∧ R u v ∧ side u≠side v := by
  induction p with
  | nil => contradiction
  | @cons x y z first _ ih =>
    by_cases eq : side x=side y
    · obtain ⟨a,b,path,one,moved⟩ := ih (eq ▸ changes)
      exact ⟨a,b,.cons first path,one,moved⟩
    · exact ⟨x,y,.nil _,first,eq⟩

private theorem paid {b : Key P} {x : Fin n} (inB : x∈roster P b) :
    piece P x=b.1 ∧ 0<base P b.1 ∧ rad x≤2*width P b := by
  obtain ⟨name_,pos⟩ := of_decide_eq_true (List.mem_filter.mp inB).2
  have pc := congrArg Prod.fst name_
  have k := congrArg Prod.snd name_
  change piece P x=b.1 at pc
  have id : comp x=comp (NativeBranchPieces.root P b.1) := NativeBranchPieces.compared P (pc.trans ((NativeRadialSCC.valid _).root b.1).symm)
  have posBase := NativeBranchTables.positive_base G x pos
  have bounds := (NativeBranchWindows.brackets G pos).2.1.le
  change (win x).lowRank=b.2 at k
  rw [NativeBranchWindows.numbered G pos] at bounds k
  change NativeBranchRanks.rIndex G x=b.2 at k
  change rad x≤2*(NativeBranchTables.base G (comp x)*2^(NativeBranchRanks.rIndex G x)) at bounds
  exact ⟨pc,by change 0<NativeBranchTables.base G _; rwa [←id],by simpa only [width,base,←id,←k] using bounds⟩

def supports (b : Key P) (c : Cut n m) := ∃x∈roster P b,∃y∈roster P b,decide (x∈c.below)≠decide (y∈c.below)

theorem support {b : Key P} {c : Cut n m} (known : c∈cuts tree) (varies : supports P b c) :
    b.1=owner P c ∧ 0<base P b.1 ∧ weight P c≤2*width P b := by
  obtain ⟨x,hx,y,hy,change⟩ := varies
  let side := fun x : Fin n => decide (x∈c.below)
  obtain ⟨px,pos,rx⟩ := paid P hx
  obtain ⟨py,_,ry⟩ := paid P hy
  have joined := (NativeBareComponents.connected P.edges (NativeBranchPieces.flags P) x y).mp (px.trans py.symm)
  obtain ⟨a,z,prefix_,⟨i,inc,selected⟩,different⟩ := witness joined side change
  have kept := ((NativeBranchPieces.flag P inc).mp selected).1
  have id := charged_edge P known kept inc different
  have left := (NativeBareComponents.connected P.edges (NativeBranchPieces.flags P) x a).mpr prefix_
  have right := (NativeBareComponents.connected P.edges (NativeBranchPieces.flags P) a z).mpr (.cons ⟨i,inc,selected⟩ (.nil _))
  have inPiece : piece P (P.edges.get i).left=b.1 := by
    obtain ⟨e,read,_,dir⟩ := inc
    obtain rfl := Option.some.inj read
    rcases dir with ⟨u,_⟩|⟨u,_⟩
    · rw [u];exact left.symm.trans px
    · rw [u];exact right.symm.trans (left.symm.trans px)
  refine ⟨by unfold owner; rw [←id]; exact inPiece.symm,pos,?_⟩
  have one {v : Fin n} (diff : side P.source≠side v) : weight P c≤rad v := by
    obtain ⟨u,z,_,⟨j,held,use_,limit⟩,different⟩ := witness (reaches P v) side diff
    have eq := charged_edge P known held use_ different
    unfold weight; rw [←eq]; exact limit
  by_cases eq : side P.source=side x
  · exact (one (eq ▸ change : side P.source≠side y)).trans ry
  · exact (one eq).trans rx

theorem chain {b : Key P} : (roster P b).Sublist (AutomaticMarkedMST.vertices tree) := by
  apply (List.filter_sublist (l:=NativeBranchPieceBanks.reps P)).trans
  change ((NativeBranchPieceBanks.treeOrder P).filter _).Sublist _
  have eq : NativeBranchPieceBanks.treeOrder P=AutomaticMarkedMST.vertices tree := NativeBranchPieceBanks.preorder P
  rw [eq];exact List.filter_sublist

private theorem absent {b : Key P} {c : Cut n m} (constant : ¬supports P b c) : pairs (cross P.edges c) (roster P b)=0 := by
  have inside (ls : List (Fin n)) (mem : ls⊆roster P b) : pairs (cross P.edges c) ls=0 := by
    induction ls using List.twoStepInduction with
    | nil => rfl
    | singleton => rfl
    | cons_cons x y ys _ ih =>
      have eq : decide (x∈c.below)=decide (y∈c.below) := by
        by_contra no
        exact constant ⟨x,mem List.mem_cons_self,y,mem (List.mem_cons_of_mem _ List.mem_cons_self),no⟩
      rw [pairs,cross,ite_eq_left eq,zero_add,ih y (fun _ h => mem (List.mem_cons_of_mem _ h))]
  exact inside _ (fun _ h => h)

/-- Numerical calendar endpoints store 32 times physical time. The sum
of undirected gap lengths divided by the actual cell width is at most 256
per original tree vertex. -/
theorem total : (∑b∈active P,pairs (quote P) (roster P b)/(width P b/32))≤256*(n:ℝ≥0) := by
  classical
  let cs := (cuts tree).toFinset
  let paidCuts (b : Key P) := cs.filter (supports P b)
  let charge (b : Key P) (c : Cut n m) := if c∈paidCuts b then weight P c/width P b else 0
  have nd : (cuts tree).Nodup := by
    apply List.Nodup.of_map Cut.id
    rw [NativeNamedPreorderCuts.ids_at]
    exact NativeSpanningIds.separate (rooted P).valid
  have one (b : Key P) (c : Cut n m) (hc : c∈cs) :
      pairs (cross P.edges c) (roster P b)/(width P b/32)≤64*charge b c := by
    have listed : c∈cuts tree := List.mem_toFinset.mp hc
    by_cases h : supports P b c
    · have exact_ := NativeBranchGapCharges.cut_budget P (chain P (b:=b)) listed
      have live : c∈paidCuts b := Finset.mem_filter.mpr ⟨hc,h⟩
      change _≤64*(if c∈paidCuts b then weight P c/width P b else 0)
      rw [ite_eq_left live]
      calc
        _ ≤ (2*weight P c)/(width P b/32) := div_le_div_of_nonneg_right exact_ zero_le
        _ = _ := by rw [div_div_eq_mul_div]; ring
    · rw [absent P h,zero_div];exact zero_le
  have tails (c : Cut n m) : (∑b∈active P,charge b c)≤4 := by
    apply BoxVolume.tail_budget (active P) paidCuts (owner P) (base P) (weight P) _ c
    intro b _ q mem
    have h := Finset.mem_filter.mp mem
    exact support P (List.mem_toFinset.mp h.1) h.2
  have each (b : Key P) : pairs (quote P) (roster P b)/(width P b/32)≤64*∑c∈cs,charge b c := by
    rw [NativeBranchGapCharges.all,←List.sum_toFinset _ nd,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum (fun c hc => one b c hc)
  have volume := NativeSpanningIds.cardinal (rooted P).valid
  rw [(rooted P).allSites,Finset.card_univ,Fintype.card_fin] at volume
  have count : cs.card≤n := by
    rw [show cs.card=(cuts tree).length from List.toFinset_card_of_nodup nd,←List.length_map (f:=Cut.id),NativeNamedPreorderCuts.ids_at]
    omega
  have paid := Finset.sum_le_sum (s:=active P) (fun b _ => each b)
  rw [←Finset.mul_sum,Finset.sum_comm] at paid
  apply paid.trans
  calc 64*(∑ c∈cs,∑ b∈active P,charge b c) ≤ 64*(∑ _c∈cs,(4:ℝ≥0)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ => tails c)) zero_le
       _ = 256*(cs.card:ℝ≥0) := by simp [nsmul_eq_mul];ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast count) zero_le

end UndirectedSSSP.NativeBranchGapBills
