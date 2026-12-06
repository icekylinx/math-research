import SSSP.LocalCosts
import MetricBalls
import BandContraction

/-! Every unflagged site retains its entire metric ball in one actual
partition piece. The proof takes the first carved piece that meets the path,
including contact at either endpoint. -/
namespace UndirectedSSSP.MetricPadding
open scoped NNReal
open MetricBalls
open BandContraction (Route)
open Hardening (Walk)
open OriginalSSSP (Edges Graph)
variable {n m : Nat}

theorem endpoints {g : OriginalOutput.Graph (Fin n) ℝ≥0 (Fin m)} {s v : Fin n} {p : ℝ≥0}
    {xs : List (Fin n)} (path : Route g s v p xs) : v∈s::xs := by
  induction path with
  | nil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem trace {es : Edges n m} {r : Sites n} {s v : Fin n} {p : ℝ≥0} {xs : List (Fin n)}
    (path : Route (Graph es) s v p xs) (held : ∀ z∈s::xs, z∈r) :
    Walk (SingleSource.edge (induced es r)) s v p ∧
      ∀ z∈s::xs, ∃ k, Walk (SingleSource.edge (induced es r)) s z k ∧ k≤p := by
  induction path with
  | nil => exact ⟨.nil,fun z hz => by obtain rfl := List.mem_singleton.mp hz; exact ⟨0,.nil,le_rfl⟩⟩
  | @cons x y v w p i xs step _ ih =>
    have tail := ih (fun z hz => held z (List.mem_cons_of_mem _ hz))
    have e := (induced_iff es r x y w).mpr ⟨held _ List.mem_cons_self,
      held _ (List.mem_cons_of_mem _ List.mem_cons_self),(OriginalSSSP.adj_iff _ _ _ _).mpr ⟨_,step⟩⟩
    have one : Walk (SingleSource.edge (induced es r)) x y w := by
      simpa only [zero_add] using Walk.snoc (Walk.nil (s := x)) e
    refine ⟨FiniteMetric.join_walk one tail.1,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | later
    · exact ⟨0,.nil,zero_le⟩
    · obtain ⟨a,way,h⟩ := tail.2 z later
      exact ⟨w+a,FiniteMetric.join_walk one way,add_le_add le_rfl h⟩

theorem first_piece {es : Edges n m} {r : Sites n} (ne : r.Nonempty) (d : ℝ≥0)
    (w : Fin n → Nat) (q : Nat) {s v : Fin n} {len : ℝ≥0} {xs : List (Fin n)}
    (route : Route (Graph es) s v len xs) (held : ∀ z∈s::xs,z∈r) (short : len≤d)
    (clear : s∉(piece es r ne d w q).outer\(piece es r ne d w q).inner)
    {z : Fin n} (hit : z∈s::xs) (carved : z∈(piece es r ne d w q).middle) :
    s∈(piece es r ne d w q).middle ∧ v∈(piece es r ne d w q).middle := by
  let c := r.min' ne
  let i := index es r c d w q
  have inner_mid : scale d (2*i)+d=scale d (2*i+1) := by simp [scale,add_mul]
  have mid_outer : scale d (2*i+1)+d=scale d (2*(i+1)) := by simp [scale,Nat.mul_add,add_mul];ring
  obtain ⟨whole,prefixes⟩ := trace route held
  obtain ⟨a,toZ,cost⟩ := prefixes z hit
  obtain ⟨_,b,fromC,rad⟩ := ball_iff.mp carved
  change b≤scale d (2*i+1) at rad
  have sx : s∈(piece es r ne d w q).outer := ball_iff.mpr
    ⟨held s List.mem_cons_self,b+a,FiniteMetric.join_walk fromC (reverse toZ),
      (add_le_add rad (cost.trans short)).trans_eq mid_outer⟩
  have inner : s∈(piece es r ne d w q).inner := Classical.byContradiction
    (fun absent => clear (Finset.mem_sdiff.mpr ⟨sx,absent⟩))
  obtain ⟨_,u,toS,bound⟩ := ball_iff.mp inner
  exact ⟨(nested es r ne d w q).2.1 inner,ball_iff.mpr ⟨held v (endpoints route),u+len,
    FiniteMetric.join_walk toS whole,(add_le_add bound short).trans_eq inner_mid⟩⟩

theorem path_padded (es : Edges n m) (w : Fin n → Nat) (q : Nat) (d : ℝ≥0)
    {s v : Fin n} {len : ℝ≥0} {xs : List (Fin n)} (route : Route (Graph es) s v len xs)
    (short : len≤d) (r : Sites n) (held : ∀ z∈s::xs,z∈r)
    (clear : ∀ p∈partition es d w q r, s∉p.outer\p.inner) :
    ∃ p∈partition es d w q r, s∈p.middle ∧ v∈p.middle := by
  induction r using partition.induct es d w q with
  | case1 r ne p ih =>
    rw [partition,dif_pos ne] at clear ⊢
    by_cases hit : ∃ z∈s::xs, z∈p.middle
    · obtain ⟨z,zp,zc⟩ := hit
      exact ⟨p,List.mem_cons_self,first_piece ne d w q route held short (clear p List.mem_cons_self) zp zc⟩
    · have remain (z : Fin n) (hz : z∈s::xs) : z∈r\p.middle :=
        Finset.mem_sdiff.mpr ⟨held z hz,fun hz' => hit ⟨z,hz,hz'⟩⟩
      obtain ⟨a,later,h⟩ := ih remain (fun a ha => clear _ (List.mem_cons_of_mem _ ha))
      exact ⟨a,List.mem_cons_of_mem _ later,h⟩
  | case2 r empty => exact (empty ⟨s,held _ List.mem_cons_self⟩).elim

theorem metric_padded (es : Edges n m) (w : Fin n → Nat) (q : Nat) (d : ℝ≥0)
    (s v : Fin n) {len : ℝ≥0} (distance : OriginalSSSP.labels es s v=some len) (short : len≤d)
    (clear : ∀ p∈partition es d w q Finset.univ,s∉p.outer\p.inner) :
    ∃ p∈partition es d w q Finset.univ, s∈p.middle ∧ v∈p.middle := by
  obtain ⟨xs,r,_⟩ := BandContraction.optimal_route (OriginalSSSP.valid es s) distance
  exact path_padded es w q d r short _ (fun z _ => Finset.mem_univ z) clear

theorem disjoint_cells (es : Edges n m) (w : Fin n → Nat) (q : Nat) (d : ℝ≥0) (r : Sites n) :
    (partition es d w q r).Pairwise (fun x y => Disjoint x.middle y.middle) := by
  induction r using partition.induct es d w q with
  | case1 r ne p ih =>
    rw [partition,dif_pos ne]
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih⟩
    intro y hy
    apply Finset.disjoint_left.mpr
    intro v hv member
    exact (Finset.mem_sdiff.mp ((partition_sites es d w q _ v).mp ⟨y,hy,member⟩)).2 hv
  | case2 r empty => rw [partition,dif_neg empty];exact .nil


theorem provenance (es : Edges n m) (d : ℝ≥0) (w : Fin n → Nat) (q : Nat)
    (r : Sites n) {p : Piece n} (member : p∈partition es d w q r) :
    ∃ rest⊆r, ∃ nonempty : rest.Nonempty, p=piece es rest nonempty d w q := by
  induction r using partition.induct es d w q with
  | case1 r ne here ih =>
    rw [partition,dif_pos ne] at member
    rcases List.mem_cons.mp member with first | later
    · exact ⟨r,fun _ h => h,ne,first⟩
    · obtain ⟨u,hu,un,real⟩ := ih later
      exact ⟨u,hu.trans Finset.sdiff_subset,un,real⟩
  | case2 r empty => rw [partition,dif_neg empty] at member;cases member

theorem cells_short (es : Edges n m) (w : Fin n → Nat) (wp : ∀v,0<w v) (q : Nat) (qp : 0<q)
    (d : ℝ≥0) (r : Sites n) {p : Piece n} (carved : p∈partition es d w q r)
    {x y : Fin n} (hx : x∈p.middle) (hy : y∈p.middle) :
    ∃ a, OriginalOutput.OriginalWalk (Graph es) x y a ∧
      a≤scale d (2*(2*q*((mass w r).log2+1)+1)) := by
  obtain ⟨u,sub,ne,rfl⟩ := provenance es d w q r carved
  let c := u.min' ne
  let i := index es u c d w q
  obtain ⟨a,path,price⟩ := diameter hx hy
  have erase {z t : Fin n} {b : ℝ≥0} (p : Walk (SingleSource.edge (induced es u)) z t b) :
      Walk (SingleSource.edge (OriginalSSSP.adj es)) z t b := by
    induction p with
    | nil => exact .nil
    | snoc _ e ih => exact .snoc ih ((induced_iff _ _ _ _ _).mp e).2.2
  have cap : i<q*((mass w u).log2+1) := (index_spec es u c (u.min'_mem ne) d w (wp c) q qp).1
  have size : (mass w u).log2 ≤ (mass w r).log2 := Nat.le_of_succ_le_succ (LocalCosts.bits_mono (mass_mono w sub))
  have icap := Nat.mul_le_mul_left q (Nat.succ_le_succ size)
  have count : 2*(2*i+1) ≤ 2*(2*q*((mass w r).log2+1)+1) := by
    rw [Nat.mul_assoc 2 q]
    exact Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (cap.le.trans icap)))
  have price' : 2*scale d (2*i+1)=scale d (2*(2*i+1)) := by simp [scale,Nat.cast_mul,mul_assoc]
  exact ⟨a,(OriginalSSSP.walks _).mp (erase path),price.trans (price'.le.trans (scale_mono d count))⟩

end UndirectedSSSP.MetricPadding
