import SSSP.Accounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! Full path compression and union by rank on discrete vertex addresses. For
rank threshold `j`, every vertex of rank at least `j` owns `2^j` units and each
lower-ranked root owns `2^rank` units. Linking cannot increase their sum. -/
namespace UndirectedSSSP.RankedUnionFind
open Finset
open UndirectedSSSP.Accounting (bits iterBits L)
abbrev Site (n : Nat) := Fin n

structure Raw (n : Nat) where
  parent : Vector (Site n) n
  ranks : Vector Nat n

def father (s : Raw n) (x : Site n) := s.parent[x.val]'x.isLt
def rank (s : Raw n) (x : Site n) := s.ranks[x.val]'x.isLt

def tokens (s : Raw n) (j : Nat) (x : Site n) :=
  if j≤rank s x then 2^j else if father s x=x then 2^rank s x else 0

structure Valid (s : Raw n) : Prop where
  increasing : ∀x,father s x≠x→ rank s x<rank s (father s x)
  account : ∀j,∑ x : Site n,tokens s j x≤n

def empty (n : Nat) : Raw n := ⟨Vector.ofFn id,Vector.replicate n 0⟩

theorem initial (n : Nat) : Valid (empty n) := by
  constructor
  · simp [empty,father]
  · intro j; cases j <;> simp [tokens,empty,father,rank]

def high (s : Raw n) (j : Nat) := univ.filter (fun x => j≤rank s x)

theorem rank_tail (s : Raw n) (good : Valid s) (j : Nat) : (high s j).card*2^j≤n := by
  have fee (x : Site n) : (if j≤rank s x then 2^j else 0)≤tokens s j x := by
    simp only [tokens]; split <;> simp_all
  have total := Finset.sum_le_sum (s:=univ) (fun x _ => fee x)
  have counted : (∑ x : Site n, if j≤rank s x then 2^j else 0)=(high s j).card*2^j := by
    rw [←Finset.sum_filter]; simp [high]
  exact counted ▸ total.trans (good.account j)

theorem rank_size (s : Raw n) (good : Valid s) (x : Site n) : 2^rank s x≤n := by
  let r := rank s x
  have fit := rank_tail s good r
  have isHigh : x∈high s r := by simp [high,r]
  have positive : 1≤(high s r).card := Finset.card_pos.mpr ⟨x,isHigh⟩
  have out := Nat.mul_le_mul_right (2^r) positive
  simpa using out.trans fit

private theorem lookup_set (a : Vector α n) (x y : Site n) (v : α) :
    (a.set x.val v x.isLt)[y.val]'y.isLt=if y=x then v else a[y.val]'y.isLt := by
  simp only [Vector.getElem_set]
  by_cases e : x=y
  · subst y; simp
  · have ne : x.val≠y.val := fun h => e (Fin.ext h)
    simp [e,Ne.symm e,ne]

/-- A single union of distinct roots whose ranks are already ordered. The
winning root increases its rank exactly in the equal-rank case. -/
def attach (s : Raw n) (loser winner : Site n) : Raw n :=
  ⟨s.parent.set loser.val winner loser.isLt,
   if rank s loser=rank s winner then s.ranks.set winner.val (rank s winner+1) winner.isLt else s.ranks⟩

private theorem new_father (s : Raw n) (l w x : Site n) :
    father (attach s l w) x=if x=l then w else father s x := lookup_set _ _ _ _

private theorem new_rank (s : Raw n) (l w x : Site n) :
    rank (attach s l w) x=if rank s l=rank s w ∧ x=w then rank s w+1 else rank s x := by
  change (if rank s l=rank s w then s.ranks.set w.val (rank s w+1) w.isLt else s.ranks)[x.val]'x.isLt=_
  by_cases same : rank s l=rank s w
  · rw [if_pos same,lookup_set]
    simp only [same,eq_self,true_and]
    split <;> rfl
  · rw [if_neg same,if_neg (fun h => same h.1)]; rfl

private theorem pair_change (old new : Site n→Nat) (l w : Site n) (ne : l≠w)
    (outside : ∀x,x≠l→x≠w→new x=old x) (pairFee : new l+new w≤old l+old w) :
    (∑x,new x)≤∑x,old x := by
  let rest := ((univ : Finset (Site n)).erase l).erase w
  have win : w∈(univ : Finset (Site n)).erase l := by simp [Ne.symm ne]
  have value (f : Site n→Nat) : (∑x,f x)=rest.sum f+f w+f l := by
    rw [←Finset.sum_erase_add univ f (Finset.mem_univ l),←Finset.sum_erase_add _ f win]
  have restEq : rest.sum new=rest.sum old := by
    apply Finset.sum_congr rfl
    intro x hx
    exact outside x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  rw [value,value,restEq]; omega

theorem rank_grows (s : Raw n) (l w x : Site n) : rank s x≤rank (attach s l w) x := by
  rw [new_rank]; split <;> simp_all

theorem attach_valid (s : Raw n) (good : Valid s) (l w : Site n) (ne : l≠w)
    (lRoot : father s l=l) (wRoot : father s w=w) (ordered : rank s l≤rank s w) : Valid (attach s l w) := by
  constructor
  · intro x edge
    rw [new_father] at edge ⊢
    by_cases lose : x=l
    · subst x; rw [if_pos rfl,new_rank,new_rank]
      by_cases tied : rank s l=rank s w
      · simp [tied,ne]
      · simpa [tied] using (Nat.lt_of_le_of_ne ordered tied)
    · rw [if_neg lose] at edge ⊢
      have old := good.increasing x edge
      have same : x≠w := fun e => edge (e ▸ wRoot)
      have grown := rank_grows s l w (father s x)
      rw [new_rank,if_neg (fun h => same h.2)]
      omega
  · intro j
    apply Nat.le_trans _ (good.account j)
    apply pair_change _ _ l w ne
    · intro x xl xw; simp [tokens,new_rank,new_father,xl,xw]
    · by_cases tied : rank s l=rank s w
      · by_cases already : j≤rank s w
        · have p : j≤rank s w+1 := by omega
          simp [tokens,new_rank,new_father,lRoot,wRoot,tied,ne,Ne.symm ne,already,p]
        · by_cases now : j≤rank s w+1
          · have jEq : j=rank s w+1 := by omega
            simp [tokens,new_rank,new_father,lRoot,wRoot,tied,ne,Ne.symm ne,already,now,jEq,Nat.pow_succ,Nat.mul_two]
          · simp [tokens,new_rank,new_father,lRoot,wRoot,tied,ne,Ne.symm ne,already,now,Nat.pow_succ,Nat.mul_two]
      · by_cases used : j≤rank s l <;> simp [tokens,new_rank,new_father,lRoot,wRoot,tied,ne,Ne.symm ne,used]

inductive Climb (s : Raw n) : Site n→Type where
  | done (x : Site n) (root : father s x=x) : Climb s x
  | next (x : Site n) (nonroot : father s x≠x) (rest : Climb s (father s x)) : Climb s x

def Climb.root : {x : Site n}→Climb s x→Site n
  | _,.done x _ => x
  | _,.next _ _ rest => rest.root

def Climb.nodes : {x : Site n}→Climb s x→List (Site n)
  | _,.done _ _ => []
  | _,.next x _ rest => x::rest.nodes

theorem rank_le_n (s : Raw n) (good : Valid s) (x : Site n) : rank s x≤n :=
  (Nat.le_of_lt Nat.lt_two_pow_self).trans (rank_size s good x)

def path (s : Raw n) (good : Valid s) (x : Site n) : Climb s x :=
  if h : father s x=x then .done x h else .next x h (path s good (father s x))
termination_by n-rank s x
decreasing_by have inc := good.increasing x h; have cap := rank_le_n s good (father s x); omega

private theorem at_root (t : Climb s x) : father s t.root=t.root := by
  induction t with
  | done x root => exact root
  | next x _ _ ih => exact ih

private theorem climb_ranks (good : Valid s) (t : Climb s x) : rank s x≤rank s t.root ∧
    ∀z∈t.nodes,rank s x≤rank s z ∧ father s z≠z ∧ rank s (father s z)≤rank s t.root := by
  induction t with
  | done x h => exact ⟨le_rfl,by simp [Climb.nodes]⟩
  | next x ne rest ih =>
    have inc := good.increasing x ne
    refine ⟨inc.le.trans ih.1,?_⟩
    intro z yes
    rcases List.mem_cons.mp yes with rfl | tail
    · exact ⟨le_rfl,ne,ih.1⟩
    · obtain ⟨lower,p,cap⟩ := ih.2 z tail; exact ⟨inc.le.trans lower,p,cap⟩

private theorem not_return {s : Raw n} (good : Valid s) (t : Climb s x) (z : Site n) (mem : z∈t.nodes) : z≠t.root := by
  obtain ⟨_,edge,cap⟩ := (climb_ranks good t).2 z mem
  exact fun eq => edge (eq ▸ at_root t)

private theorem path_unique (good : Valid s) (t : Climb s x) : t.nodes.Nodup := by
  induction t with
  | done x h => simp [Climb.nodes]
  | next x ne rest ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro loop
    have up := good.increasing x ne; have down := ((climb_ranks good rest).2 x loop).1; omega

private def stamp (a : Vector (Site n) n) (r : Site n) : List (Site n)→Vector (Site n) n
  | [] => a
  | x::xs => stamp (a.set x.val r x.isLt) r xs

private theorem stamp_read (a : Vector (Site n) n) (r : Site n) (xs : List (Site n)) (x : Site n) :
    (stamp a r xs)[x.val]'x.isLt=if x∈xs then r else a[x.val]'x.isLt := by
  induction xs generalizing a with
  | nil => simp [stamp]
  | cons y ys ih =>
    rw [stamp,ih,lookup_set]
    by_cases eq : x=y <;> by_cases mem : x∈ys <;> simp [eq,mem]

def flatten (s : Raw n) {x : Site n} (t : Climb s x) : Raw n := ⟨stamp s.parent t.root t.nodes,s.ranks⟩

theorem after_compression (s : Raw n) (t : Climb s x) (z : Site n) :
    father (flatten s t) z=if z∈t.nodes then t.root else father s z := stamp_read _ _ _ _

private theorem same_roots {s : Raw n} (good : Valid s) (t : Climb s x) (z : Site n) :
    father (flatten s t) z=z ↔ father s z=z := by
  rw [after_compression]
  by_cases on : z∈t.nodes
  · have old := ((climb_ranks good t).2 z on).2.1
    have new := not_return good t z on
    simp [on,old,Ne.symm new]
  · simp [on]

theorem flatten_valid (s : Raw n) (good : Valid s) (t : Climb s x) : Valid (flatten s t) := by
  constructor
  · intro z ne
    rw [after_compression] at ne ⊢
    by_cases on : z∈t.nodes
    · rw [if_pos on]
      obtain ⟨_,edge,cap⟩ := (climb_ranks good t).2 z on
      exact (good.increasing z edge).trans_le cap
    · rw [if_neg on] at ne ⊢; exact good.increasing z ne
  · intro j
    have same : (∑ z : Site _,tokens (flatten s t) j z)=∑ z : Site _,tokens s j z := by
      apply Finset.sum_congr rfl
      intro z _
      change (if j≤rank s z then 2^j else if father (flatten s t) z=z then 2^rank s z else 0)=
        (if j≤rank s z then 2^j else if father s z=z then 2^rank s z else 0)
      by_cases root : father s z=z
      · have new := (same_roots good t z).mpr root; rw [if_pos new,if_pos root]
      · have new : father (flatten s t) z≠z := fun h => root ((same_roots good t z).mp h); rw [if_neg new,if_neg root]
    exact same ▸ good.account j

def band (n r : Nat) := if r<iterBits 4 n then 0 else if r<iterBits 3 n then 1 else if r<iterBits 2 n then 2 else 3

def ceiling (n r : Nat) := if r<iterBits 4 n then iterBits 4 n else if r<iterBits 3 n then iterBits 3 n else
  if r<iterBits 2 n then iterBits 2 n else iterBits 1 n

private theorem iter_order (n i : Nat) : iterBits (i+1) n≤iterBits i n :=
  UndirectedSSSP.Accounting.bits_le (UndirectedSSSP.Accounting.iter_pos i n)

private theorem band_mono (n : Nat) {r q : Nat} (h : r≤q) : band n r≤band n q := by
  unfold band; split_ifs <;> omega

private theorem cap_mono (n : Nat) {r q : Nat} (h : r≤q) : ceiling n r≤ceiling n q := by
  have a := iter_order n 1; have b := iter_order n 2; have c := iter_order n 3
  change iterBits 2 n≤iterBits 1 n at a
  change iterBits 3 n≤iterBits 2 n at b
  change iterBits 4 n≤iterBits 3 n at c
  unfold ceiling; split_ifs <;> omega

private theorem last_rank (s : Raw n) (good : Valid s) (x : Site n) : rank s x<iterBits 1 n := by
  by_contra! large
  have cap := rank_size s good x
  have self : n+2<2^iterBits 1 n := Nat.lt_log2_self
  have bigger := Nat.pow_le_pow_right (by decide : 0<2) large
  omega

private theorem same_band {n r q : Nat} (equal : band n r=band n q) (top : q<iterBits 1 n) : q<ceiling n r := by
  unfold band at equal
  unfold ceiling
  split_ifs at equal ⊢ <;> omega

private theorem band_cap (n q : Nat) : band n q≤3 := by unfold band; split_ifs <;> omega

def credit (s : Raw n) (x : Site n) := min (rank s (father s x)) (ceiling n (rank s x))
def potential (s : Raw n) := ∑x : Site n,credit s x

private theorem upper_sum (s : Raw n) (j fee : Nat) (good : Valid s) (low : fee≤2^j) :
    (∑x : Site n, if j≤rank s x then fee else 0)≤n := by
  rw [←Finset.sum_filter]
  change (high s j).sum (fun _ => fee)≤n
  simpa using (Nat.mul_le_mul_left (high s j).card low).trans (rank_tail s good j)

theorem total_credit (s : Raw n) (good : Valid s) : potential s≤n*(L n+3) := by
  let a := iterBits 4 n; let b := iterBits 3 n; let c := iterBits 2 n; let d := iterBits 1 n
  have A := upper_sum s a b good (Nat.le_of_lt (Nat.lt_log2_self (n:=b)))
  have B := upper_sum s b c good (Nat.le_of_lt (Nat.lt_log2_self (n:=c)))
  have C := upper_sum s c d good (Nat.le_of_lt (Nat.lt_log2_self (n:=d)))
  have pay (x : Site n) : credit s x≤a+(if a≤rank s x then b else 0)+(if b≤rank s x then c else 0)+
      (if c≤rank s x then d else 0) := by
    apply (min_le_right _ _).trans
    change (if rank s x<a then a else if rank s x<b then b else if rank s x<c then c else d)≤_
    split_ifs <;> omega
  have sum := Finset.sum_le_sum (s:=univ) (fun x _ => pay x)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
  change (∑x : Site n,credit s x)≤n*(a+3)
  rw [Nat.mul_add]; omega

private theorem flatten_credit (s : Raw n) (good : Valid s) (t : Climb s x) (z : Site n) :
    credit s z≤credit (flatten s t) z := by
  change min (rank s (father s z)) (ceiling n (rank s z))≤min (rank s (father (flatten s t) z)) _
  rw [after_compression]
  by_cases on : z∈t.nodes
  · rw [if_pos on]; exact min_le_min_right _ ((climb_ranks good t).2 z on).2.2
  · rw [if_neg on]; exact le_rfl

theorem attach_credit (s : Raw n) (l w : Site n) (lRoot : father s l=l) (ordered : rank s l≤rank s w) :
    potential s≤potential (attach s l w) := by
  apply Finset.sum_le_sum
  intro x _
  apply min_le_min _ (cap_mono n (rank_grows s l w x))
  rw [new_father]
  by_cases lose : x=l
  · subst x; rw [if_pos rfl,lRoot]; exact ordered.trans (rank_grows s l w w)
  · rw [if_neg lose]; exact rank_grows s l w (father s x)

private def rise (s : Raw n) (root z : Site n) :=
  min (rank s root) (ceiling n (rank s z))-credit s z

private theorem paid_node (s : Raw n) (good : Valid s) (x r : Site n) (strict : father s x≠x)
    (notLast : rank s (father s x)<rank s r) :
    1+band n (rank s x)≤band n (rank s (father s x))+rise s r x := by
  have increasing := good.increasing x strict
  have monotone := band_mono n increasing.le
  by_cases same : band n (rank s x)=band n (rank s (father s x))
  · have inset := same_band same (last_rank s good (father s x))
    unfold rise credit
    rw [min_eq_left inset.le]
    have progress : rank s (father s x)<min (rank s r) (ceiling n (rank s x)) := lt_min notLast inset
    omega
  · omega

/-- In each full compression, rank bands can increase at most three times and
the very last hop is charged once. Every other scanned nonroot raises its
capped parent-rank credit by at least one. -/
private theorem path_payment {s : Raw n} (good : Valid s) (t : Climb s x) :
    t.nodes.length+band n (rank s x) ≤ 1+band n (rank s t.root)+(t.nodes.map (rise s t.root)).sum := by
  induction t with
  | done x root => simp [Climb.nodes,Climb.root]
  | next x nonroot rest ih =>
    change (x::rest.nodes).length+band n (rank s x)≤1+band n (rank s rest.root)+((x::rest.nodes).map (rise s rest.root)).sum
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have normal := band_mono n (good.increasing x nonroot).le
    cases rest with
    | done p root =>
      change 0+1+band n (rank s x)≤1+band n (rank s (father s x))+(rise s (father s x) x+0)
      omega
    | next p active later =>
      have strict := (good.increasing _ active).trans_le (climb_ranks good later).1
      have pay := paid_node s good x later.root nonroot strict
      change (father s x::later.nodes).length+band n (rank s (father s x))≤1+band n (rank s later.root)+((father s x::later.nodes).map (rise s later.root)).sum at ih
      change (father s x::later.nodes).length+1+band n (rank s x)≤1+band n (rank s later.root)+
        (rise s later.root x+((father s x::later.nodes).map (rise s later.root)).sum)
      omega

/-- The repeated writes of a compressed path are charged to its actual global
potential change. Paths are strictly ascending, so their stored vertex IDs
are distinct and no increment is charged twice. -/
theorem find_cost (s : Raw n) (good : Valid s) (t : Climb s x) :
    t.nodes.length + potential s ≤4 + potential (flatten s t) := by
  let delta := fun z => credit (flatten s t) z-credit s z
  have each (z : Site n) (on : z∈t.nodes) : rise s t.root z=delta z := by
    change _=min (rank s (father (flatten s t) z)) (ceiling n (rank s z))-credit s z
    rw [after_compression,if_pos on]; rfl
  have listEq := List.map_congr_left each
  have finite := Finset.sum_le_univ_sum_of_nonneg (s:=t.nodes.toFinset) (fun z => Nat.zero_le (delta z))
  rw [List.sum_toFinset _ (path_unique good t),←listEq] at finite
  have diff : potential s+(∑z : Site n,delta z)=potential (flatten s t) := by
    unfold potential
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _; have mono := flatten_credit s good t z; dsimp [delta]; omega
  have bill := path_payment (n:=n) good t
  have maxBand := band_cap n (rank s t.root)
  omega

structure State (n : Nat) where
  raw : Raw n
  valid : Valid raw

structure FindResult (n : Nat) where
  state : State n
  root : Site n
  hops : Nat
  isRoot : father state.raw root=root

def search (st : State n) (x : Site n) : FindResult n :=
  let t := path st.raw st.valid x
  ⟨⟨flatten st.raw t,flatten_valid st.raw st.valid t⟩,t.root,t.nodes.length,
    (same_roots st.valid t t.root).mpr (at_root t)⟩

private theorem search_fee (st : State n) (x : Site n) :
    (search st x).hops+potential st.raw≤4+potential (search st x).state.raw :=
  find_cost st.raw st.valid (path st.raw st.valid x)

private theorem still_root (st : State n) (x y : Site n) (h : father st.raw y=y) :
    father (search st x).state.raw y=y := (same_roots st.valid (path st.raw st.valid x) y).mpr h

/-- Link either ranked orientation, using one rank test after the two finds. -/
def link (st : State n) (a b : Site n) (ar : father st.raw a=a) (br : father st.raw b=b) : State n :=
  if eq : a=b then st
  else if low : rank st.raw a≤rank st.raw b then ⟨attach st.raw a b,attach_valid _ st.valid _ _ eq ar br low⟩
  else ⟨attach st.raw b a,attach_valid _ st.valid _ _ (Ne.symm eq) br ar (by omega)⟩

private theorem link_fee (st : State n) (a b : Site n) (ar : father st.raw a=a) (br : father st.raw b=b) :
    potential st.raw≤potential (link st a b ar br).raw := by
  unfold link; split
  · exact le_rfl
  · split
    · rename_i low; exact attach_credit st.raw _ _ ar low
    · rename_i high; exact attach_credit st.raw _ _ br (by omega)

inductive Operation (n : Nat) where
  | find (x : Site n)
  | unite (x y : Site n)
  deriving Repr

def perform (st : State n) : Operation n→State n×Nat
  | .find x => let r := search st x; (r.state,r.hops)
  | .unite x y =>
    let a := search st x
    let b := search a.state y
    (link b.state a.root b.root (still_root a.state y a.root a.isRoot) b.isRoot,a.hops+b.hops)

private theorem step_cost (st : State n) (op : Operation n) :
    (perform st op).2+potential st.raw ≤8+potential (perform st op).1.raw := by
  cases op with
  | find x =>
    change (search st x).hops+potential st.raw≤8+potential (search st x).state.raw
    have h := search_fee st x; omega
  | unite x y =>
    let a := search st x
    let b := search a.state y
    let final := link b.state a.root b.root (still_root a.state y a.root a.isRoot) b.isRoot
    have u : a.hops+potential st.raw≤4+potential a.state.raw := search_fee st x
    have v : b.hops+potential a.state.raw≤4+potential b.state.raw := search_fee a.state y
    have w : potential b.state.raw≤potential final.raw := link_fee _ _ _ _ _
    change a.hops+b.hops+potential st.raw≤8+potential final.raw
    omega

def run (st : State n) : List (Operation n)→State n×Nat
  | [] => (st,0)
  | op::ops =>
    let one := perform st op
    let rest := run one.1 ops
    (rest.1,one.2+rest.2)

private theorem telescopes (st : State n) (ops : List (Operation n)) :
    (run st ops).2+potential st.raw≤8*ops.length+potential (run st ops).1.raw := by
  induction ops generalizing st with
  | nil => simp [run]
  | cons op ops ih =>
    have one := step_cost st op
    have rest := ih (perform st op).1
    simp only [run,List.length_cons,Nat.mul_succ]; omega

/-- A whole executable sequence of `find` and `unite` operations. The number
of traversed parent arcs is at most `8q+n(L+3)`. All other pointer reads and
full-compression writes take a fixed constant number of word operations per
traversed arc or input operation, plus initial array construction. -/
theorem stream_cost (n : Nat) (ops : List (Operation n)) :
    (run ⟨empty n,initial n⟩ ops).2 ≤8*ops.length+n*(L n+3) := by
  let s : State n := ⟨empty n,initial n⟩
  have cost := telescopes s ops
  have cap := total_credit (run s ops).1.raw (run s ops).1.valid
  change (run s ops).2≤_
  omega

end UndirectedSSSP.RankedUnionFind
