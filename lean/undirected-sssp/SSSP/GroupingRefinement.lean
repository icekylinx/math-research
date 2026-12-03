import SSSP.OrderedGrouping
import SSSP.ComparisonGrouping

/-! Relate the native-ID comparison program to the invariant-carrying finite
rank proof. All comparisons on ranks here are semantic. -/
namespace SSSP.OrderedGrouping.Refinement

def natLT (a b : Nat) := decide (a<b)

def forget : {k l h : Nat} → Tree d k l h → Comparison.Tree Nat
  | _, _, _, .atom v => .leaf v.sites
  | _, _, _, .fork p _ _ u v => .fork p (forget u) (forget v)

def readBlock (n : Nat) (b : Comparison.Block Nat) : Block :=
  ⟨b.lower.getD 0,b.upper.getD n,b.members⟩

theorem at_same (t : Tree d k lo hi) (x : Nat) (l h : Option Nat)
    (low : l.getD 0 = lo) (high : h.getD n = hi) :
    readBlock n ((forget t).atKey natLT x l h) = t.cell x := by
  induction t generalizing l h with
  | atom _ => simp [forget,Comparison.Tree.atKey,Tree.cell,readBlock,low,high]
  | fork p lp ph u v iu iv =>
    by_cases xp : x<p
    · simpa [forget,Comparison.Tree.atKey,Tree.cell,natLT,xp] using iu l (some p) low rfl
    · simpa [forget,Comparison.Tree.atKey,Tree.cell,natLT,xp] using iv (some p) h rfl high

theorem blocks_same (t : Tree d k lo hi) (l h : Option Nat)
    (low : l.getD 0 = lo) (high : h.getD n = hi) :
    ((forget t).blocks l h).map (readBlock n) = t.leaves := by
  induction t generalizing l h with
  | atom _ => simp [forget,Comparison.Tree.blocks,Tree.leaves,readBlock,low,high]
  | fork p lp ph u v iu iv =>
    simp [forget,Comparison.Tree.blocks,Tree.leaves,iu l (some p) low rfl,iv (some p) h rfl high]

theorem pivots_same (t : Tree d k lo hi) : (forget t).pivots = t.pivots := by
  induction t with
  | atom _ => rfl
  | fork p lp ph u v iu iv => simp [forget,Comparison.Tree.pivots,Tree.pivots,iu,iv]

private theorem inside_same (b : Comparison.Block Nat) (hy : y<n) :
    b.inside natLT y = true ↔ (readBlock n b).Inside y := by
  obtain ⟨l,h,vs⟩ := b
  cases l <;> cases h <;> simp [Comparison.Block.inside,Comparison.Block.rename,readBlock,Block.Inside,natLT,Option.all,hy]

private theorem sort_same (xs : List Nat) : Comparison.ordered natLT xs = xs.mergeSort natLE := by
  unfold Comparison.ordered
  congr 1
  funext x y
  by_cases h : y<x
  · simp [natLT,natLE,h,Nat.not_le_of_lt h]
  · simp [natLT,natLE,h,Nat.le_of_not_gt h]

private theorem full_pivot (xs : List Nat) (d y : Nat) (h : xs.drop d ≠ []) :
    xs[d]?.getD y = (xs.drop d).head h := by
  rw [←List.head?_drop, List.head?_eq_head h]; rfl

/-- The same purchased median and the same reassignment in each admission. -/
theorem admit_same (hd : 0<d) (t : Tree d k lo hi) (y : Nat) (hy : lo≤y ∧ y<hi)
    (fresh : y∉t.sites) : (forget t).admit natLT d y = forget (t.admit hd y hy fresh).next := by
  induction t with
  | atom v =>
    rw [Tree.admit]
    by_cases full : (y::v.sites).length = 2*d
    · simp only [forget,Comparison.Tree.admit,full,if_true,dif_pos,halves,sort_same]
      congr 1
      apply full_pivot
    · have sz : ¬v.sites.length+1=2*d := full
      simp [forget,Comparison.Tree.admit,sz]
  | fork p lp ph u v iu iv =>
    rw [Tree.admit]
    by_cases yp : y<p
    · simp [forget,Comparison.Tree.admit,natLT,yp]; exact iu _ _
    · simp [forget,Comparison.Tree.admit,natLT,yp]; exact iv _ _

end SSSP.OrderedGrouping.Refinement

namespace SSSP.OrderedGrouping.Refinement

private theorem rows_same (adj : Rows) (x : Nat) : Comparison.row adj x = row adj x := rfl

private theorem mass_same (adj : Rows) (vs : List Nat) : Comparison.rowMass adj vs = degreeSum adj vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih => simp [Comparison.rowMass,degreeSum,ih]

private theorem perm_mass (adj : Rows) (h : xs.Perm ys) : degreeSum adj xs = degreeSum adj ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [degreeSum,ih]
  | swap _ _ _ => simp [degreeSum,Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

/-- One and the same FIFO queue is processed to exhaustion. The numerical fuel
is the total row budget and never truncates a queued incidence. -/
theorem drain_same (hd : 0<d) (adj : Rows) (pool : List Nat) (nd : pool.Nodup)
    (ub : ∀x∈pool,x<n) (fuel : Nat) (t : Tree d 1 0 n) (rest : List Nat) (q : List Incidence)
    (part : (t.sites++rest).Perm pool) (pending : Pending adj t rest q)
    (orig : ∀p∈t.pivots,p∈t.sites) (enough : q.length + degreeSum adj rest ≤ fuel) :
    let phase := drain hd adj pool nd ub t rest q part pending orig
    Comparison.drain natLT adj d fuel (forget t) rest q = (forget phase.tree,phase.rest) := by
  induction fuel generalizing t rest q with
  | zero =>
    cases q with
    | nil => rw [drain]; rfl
    | cons a qs => simp at enough
  | succ fuel ih =>
    cases q with
    | nil => rw [drain]; rfl
    | cons ab qs =>
      obtain ⟨x,y⟩ := ab
      have addr := at_same t x none none (n:=n) rfl rfl
      have test : (y∈rest ∧ ((forget t).atKey natLT x none none).inside natLT y) ↔
          y∈rest ∧ (t.cell x).Inside y := by
        by_cases yr : y∈rest
        · have yes := ub y (part.mem_iff.mp (List.mem_append_right _ yr))
          rw [←addr, ←inside_same _ yes]
        · simp [yr]
      rw [drain]
      simp only [Comparison.drain, test]
      by_cases admit : y∈rest ∧ (t.cell x).Inside y
      · simp only [if_pos admit,dif_pos admit,Phase.bump,rows_same]
        have mass : degreeSum adj rest = (adj y).length + degreeSum adj (rest.erase y) := by
          exact perm_mass adj (List.perm_cons_erase admit.1)
        have cost : (qs++row adj y).length + degreeSum adj (rest.erase y) ≤ fuel := by
          simp [row] at *; omega
        have yBound := ub y (part.mem_iff.mp (List.mem_append_right t.sites admit.1))
        have parts := List.pairwise_append.mp (part.nodup_iff.mpr nd)
        have fresh : y ∉ t.sites := fun h => (parts.2.2 y h y admit.1) rfl
        rw [admit_same hd t y ⟨Nat.zero_le _, yBound⟩ fresh]
        apply ih
        exact cost
      · simp only [if_neg admit,dif_neg admit,Phase.bump]
        apply ih
        simp at enough; omega

end SSSP.OrderedGrouping.Refinement

namespace SSSP.OrderedGrouping.Refinement

private theorem first_region_same (hd : 0<d) (adj : Rows) (s : Nat) (xs : List Nat)
    (nd : (s::xs).Nodup) (ub : ∀x∈s::xs,x<n) :
    let phase := initialPhase hd adj s xs nd ub
    Comparison.drain natLT adj d (Comparison.rowMass adj (s::xs)) (.leaf [s]) xs (Comparison.row adj s) =
      (forget phase.tree,phase.rest) := by
  let v : Leaf d 1 0 n := ⟨[s], by simp, by simp; omega, by simp, by
    intro x hx; simp at hx; subst x; exact ⟨Nat.zero_le _,ub s (by simp)⟩⟩
  let t : Tree d 1 0 n := .atom v
  have pend : Pending adj t xs (row adj s) := by
    intro x hx y _ edge _
    have eq : x=s := by simpa [t,v,Tree.sites] using hx
    subst x; exact List.mem_map.mpr ⟨y,edge,rfl⟩
  have orig : ∀p∈t.pivots,p∈t.sites := by simp [t,Tree.pivots]
  have cover : (t.sites++xs).Perm (s::xs) := List.Perm.refl _
  have cost : (row adj s).length + degreeSum adj xs ≤ Comparison.rowMass adj (s::xs) := by
    simp [row,Comparison.rowMass,mass_same]
  exact drain_same hd adj (s::xs) nd ub _ t xs _ cover pend orig cost

/-- The native-ID program on ordinary ranks has precisely the split forest
purchases and half-open leaf blocks of the certified queue. -/
theorem forest_same (hd : 0<d) (adj : Rows) (symm : SymmetricRows adj) (fuel : Nat)
    (vs : List Nat) (nd : vs.Nodup) (ub : ∀x∈vs,x<n) (enough : vs.length≤fuel) :
    let forest := Comparison.regions natLT adj d fuel vs
    let cert := terminalCover hd adj symm vs nd ub
    forest.flatMap Comparison.Tree.pivots = cert.pivots ∧
      (forest.flatMap (Comparison.Tree.blocks none none)).map (readBlock n) = cert.blocks := by
  induction fuel generalizing vs with
  | zero =>
    have empty : vs=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst vs; rw [terminalCover]; exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    cases vs with
    | nil => rw [terminalCover]; exact ⟨rfl,rfl⟩
    | cons s xs =>
      let ph := initialPhase hd adj s xs nd ub
      have eq := first_region_same hd adj s xs nd ub
      have perm := ph.perm
      have parts := List.pairwise_append.mp (perm.nodup_iff.mpr nd)
      have localBound : ∀x∈ph.rest,x<n := fun x hx => ub x (perm.mem_iff.mp (List.mem_append_right _ hx))
      have len := perm.length_eq
      rw [List.length_append] at len
      have pos := ph.tree.nonempty_sites hd (by decide)
      have short : ph.rest.length ≤ fuel := by omega
      have ih' := ih ph.rest parts.2.1 localBound short
      rw [terminalCover]
      simp only [Comparison.regions,eq,List.flatMap_cons,List.map_append,pivots_same]
      change ph.tree.pivots ++ _ = ph.tree.pivots ++ _ ∧
        (((forget ph.tree).blocks none none).map (readBlock n)) ++ _ = ph.tree.leaves ++ _
      rw [blocks_same ph.tree none none rfl rfl,ih'.1,ih'.2]
      exact ⟨rfl,rfl⟩

end SSSP.OrderedGrouping.Refinement

namespace SSSP.OrderedGrouping.Refinement

private theorem unique_block (bs : List Block) (nd : (bs.flatMap Block.sites).Nodup)
    (hb : b∈bs) (hc : c∈bs) (bx : x∈b.sites) (cx : x∈c.sites) : b=c := by
  induction bs with
  | nil => simp at hb
  | cons k ks ih =>
    have e := List.pairwise_append.mp nd
    rcases List.mem_cons.mp hb with hb | hb <;> rcases List.mem_cons.mp hc with hc | hc
    · exact hb.trans hc.symm
    · subst b
      exact False.elim (e.2.2 x bx x (List.mem_flatMap.mpr ⟨c,hc,cx⟩) rfl)
    · subst c
      exact False.elim (e.2.2 x cx x (List.mem_flatMap.mpr ⟨b,hb,bx⟩) rfl)
    · exact ih e.2.1 hb hc

private theorem owner (cert : Cover d n adj vs) (hx : x∈vs) :
    cert.home x ∈ cert.blocks ∧ x ∈ (cert.home x).sites := by
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp (cert.partition.mem_iff.mpr hx)
  cases eq : cert.blocks.find? (fun b => decide (x∈b.sites)) with
  | none => exact False.elim (List.find?_eq_none.mp eq b hb (decide_eq_true mem))
  | some c =>
    have pred : x∈c.sites := of_decide_eq_true (List.find?_some (p:=fun (v:Block) => decide (x∈v.sites)) eq)
    simpa [Cover.home,eq] using And.intro (List.mem_of_find?_eq_some eq) pred

private theorem owner_of (cert : Cover d n adj vs) (nd : vs.Nodup) (hb : b∈cert.blocks)
    (hx : x∈b.sites) : cert.home x=b := by
  have xv := cert.partition.mem_iff.mp (List.mem_flatMap.mpr ⟨b,hb,hx⟩)
  have own := owner cert xv
  exact unique_block _ (cert.partition.nodup_iff.mpr nd) own.1 hb own.2 hx

private theorem raw_find (bs : List (Comparison.Block Nat)) (x n : Nat) :
    (bs.find? (fun b => decide (x∈b.members))).map (readBlock n) =
    (bs.map (readBlock n)).find? (fun b => decide (x∈b.sites)) := by
  rw [List.find?_map]
  rfl

private theorem native_minimum (n : Nat) (xs : List Nat) (bound : ∀x∈xs,x<n) :
    (Comparison.least? natLT xs).getD n = least n xs ∧
    ∀p, Comparison.least? natLT xs = some p → p∈xs := by
  induction xs with
  | nil => exact ⟨rfl,by simp [Comparison.least?]⟩
  | cons v vs ih =>
    have lo := bound v (by simp)
    obtain ⟨val,mem⟩ := ih (fun x h => bound x (by simp [h]))
    cases e : Comparison.least? natLT vs with
    | none =>
      simp [e] at val
      simp [Comparison.least?,e,least,←val, Nat.min_eq_left (Nat.le_of_lt lo)]
    | some y =>
      simp [e] at val
      have ym := mem y e
      by_cases vy : v<y
      · simp [Comparison.least?,e,least,natLT,vy,←val,Nat.min_eq_left (Nat.le_of_lt vy)]
      · simp [Comparison.least?,e,least,natLT,vy,←val,Nat.min_eq_right (Nat.le_of_not_gt vy),ym]

private theorem raw_boundary (cert : Cover d n adj vs) (nd : vs.Nodup) (bound : ∀z∈vs,z<n)
    (bs : List (Comparison.Block Nat)) (roots : bs.map (readBlock n) = cert.blocks)
    (b : Comparison.Block Nat) (hb : b∈bs) (hx : x∈b.members) (hy : y∈vs)
    (xy : x<y) (edge : y∈adj x) (ext : cert.home x ≠ cert.home y) :
    Comparison.boundary natLT bs b y = some (if (cert.home x).hi ≤ y then (cert.home x).hi else (cert.home y).lo) := by
  have bm : readBlock n b∈cert.blocks := roots ▸ List.mem_map.mpr ⟨b,hb,rfl⟩
  have homex := owner_of cert nd bm (show x∈(readBlock n b).sites from hx)
  have ownY := owner cert hy
  have split := cert.separated _ ((homex.symm) ▸ bm) _ ownY.1 x (homex.symm ▸ hx) y ownY.2 xy edge ext
  have nz := bound y hy
  have found := raw_find bs y n
  rw [roots] at found
  cases e : bs.find? (fun c => decide (y∈c.members)) with
  | none =>
    simp only [e,Option.map_none] at found
    exact False.elim ((List.find?_eq_none.mp found.symm _ ownY.1) (decide_eq_true ownY.2))
  | some b' =>
    simp only [e,Option.map_some] at found
    have homey : cert.home y=readBlock n b' := by simp [Cover.home,←found]
    rw [homex,homey] at split ⊢
    unfold Comparison.boundary
    cases upper : b.upper with
    | none =>
      have notTop : ¬n≤y := by omega
      have need : x<b'.lower.getD 0 := by simpa [readBlock,upper,notTop] using split
      cases low : b'.lower with
      | none => simp [low] at need
      | some l => simp [readBlock,upper,low,notTop,Option.any,e]
    | some h =>
      by_cases reach : h≤y
      · simp [readBlock,upper,natLT,Option.any,reach,Nat.not_lt_of_ge reach]
      · have need : x<b'.lower.getD 0 := by simpa [readBlock,upper,reach] using split
        have yh := Nat.lt_of_not_ge reach
        cases low : b'.lower with
        | none => simp [low] at need
        | some l => simp [readBlock,upper,low,natLT,Option.any,reach,yh,e]

/-- Each native proposal equals precisely the proposal attached to the same vertex
in the certified terminal cover, including the unbounded-endpoint cases. -/
theorem proposal_same (cert : Cover d n adj vs) (nd : vs.Nodup) (bound : ∀z∈vs,z<n)
    (bs : List (Comparison.Block Nat)) (roots : bs.map (readBlock n) = cert.blocks)
    (b : Comparison.Block Nat) (hb : b∈bs) (hx : x∈b.members) :
    Comparison.proposal natLT adj vs bs b x = cert.proposal x := by
  have bm : readBlock n b∈cert.blocks := roots ▸ List.mem_map.mpr ⟨b,hb,rfl⟩
  have homex := owner_of cert nd bm (show x∈(readBlock n b).sites from hx)
  have filtered : (adj x).filter (fun y => decide (y∈vs ∧ y∉b.members) && natLT x y) = cert.exterior x := by
    unfold Cover.exterior
    apply List.filter_congr
    intro y _
    by_cases yv : y∈vs
    · have bi : y∈b.members ↔ cert.home x=cert.home y := by
        constructor
        · intro ym
          exact homex.trans (owner_of cert nd bm (show y∈(readBlock n b).sites from ym)).symm
        · intro eq
          have yes := (owner cert yv).2
          rw [←eq,homex] at yes; exact yes
      by_cases same : y∈b.members
      · have eq := bi.mp same
        simp [natLT,yv,same,eq]
      · have ne := fun eq => same (bi.mpr eq)
        simp [natLT,yv,same,ne]
        exact fun _ => ne
    · simp [yv]
  have bounds : ∀y∈cert.exterior x,y<n := by
    intro y h; exact bound y (of_decide_eq_true (List.mem_filter.mp h).2).2.1
  have min := native_minimum n (cert.exterior x) bounds
  unfold Comparison.proposal
  rw [filtered]
  cases e : Comparison.least? natLT (cert.exterior x) with
  | none =>
    have ff : cert.first x=n := by simpa [Cover.first,e] using min.1.symm
    simp [Cover.proposal,ff]
  | some y =>
    have ff : cert.first x=y := by simpa [Cover.first,e] using min.1.symm
    have present := min.2 y e
    obtain ⟨edge,ok⟩ := List.mem_filter.mp present
    obtain ⟨xy,yv,ext⟩ := of_decide_eq_true ok
    have yn := bound y yv
    simpa [Cover.proposal,Cover.price,ff,yn] using raw_boundary cert nd bound bs roots b hb hx yv xy edge ext

end SSSP.OrderedGrouping.Refinement

namespace SSSP.OrderedGrouping.Refinement

private theorem sort_perm (xs : List Nat) : (Comparison.ordered natLT xs).Perm xs := by
  rw [sort_same]; exact List.mergeSort_perm _ _

private theorem sort_ascending (xs : List Nat) : (Comparison.ordered natLT xs).Pairwise (· ≤ ·) := by
  rw [sort_same]
  have h := List.pairwise_mergeSort (le:=natLE)
    (fun a b c ab bc => by simp [natLE] at *; omega) (fun a b => by simp [natLE]; omega) xs
  simpa [natLE] using h

private theorem filterMap_on_members {f g : V → Option W} (xs : List V) (eq : ∀x∈xs,f x=g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have atX := eq x (by simp)
    have rest := ih (fun z hz => eq z (by simp [hz]))
    simp [List.filterMap_cons,atX,rest]

private theorem least_perm (n : Nat) (h : xs.Perm ys) : least n xs = least n ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [least,ih]
  | swap x y zs =>
    simp only [least,←Nat.min_assoc]
    rw [Nat.min_comm y x]
  | trans _ _ i j => exact i.trans j

private def firstGE (xs : List Nat) (x : Nat) := xs.find? (fun p => decide (x≤p))

private theorem drop_head (xs : List Nat) (y : Nat) :
    (xs.dropWhile (fun p => natLT p y)).head? = firstGE xs y := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p<y
    · simpa [List.dropWhile,natLT,firstGE,h,Nat.not_le_of_lt h] using ih
    · simp [List.dropWhile,natLT,firstGE,h,Nat.le_of_not_gt h]

private theorem drop_stable (xs : List Nat) (xy : x≤y) :
    firstGE (xs.dropWhile (fun p => natLT p x)) y = firstGE xs y := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p<x
    · have py := Nat.not_le_of_lt (Nat.lt_of_lt_of_le h xy)
      simpa [List.dropWhile,natLT,firstGE,h,py] using ih
    · simp [List.dropWhile,natLT,h]

private theorem sweep_vertices (sites cuts : List Nat) :
    (Comparison.sweep natLT cuts sites).map Prod.fst = sites := by
  induction sites generalizing cuts with
  | nil => rfl
  | cons x xs ih => simp [Comparison.sweep,ih]

private theorem swept_site (hz : (z,o)∈Comparison.sweep natLT cuts sites) : z∈sites := by
  rw [←sweep_vertices sites cuts]
  exact List.mem_map.mpr ⟨_,hz,rfl⟩

private theorem sweep_mark (sites cuts : List Nat) (asc : sites.Pairwise (· ≤ ·))
    (hz : (z,o)∈Comparison.sweep natLT cuts sites) : o=firstGE cuts z := by
  induction sites generalizing cuts with
  | nil => simp [Comparison.sweep] at hz
  | cons x xs ih =>
    have bound := List.pairwise_cons.mp asc
    rcases List.mem_cons.mp hz with first | last
    · have zx := congrArg Prod.fst first
      have mark := congrArg Prod.snd first
      change z=x at zx; subst z
      exact mark.trans (drop_head cuts x)
    · have after := bound.1 z (swept_site last)
      exact (ih _ bound.2 last).trans (drop_stable cuts after)

private theorem least_lower {xs : List Nat} (hn : y≤n) (bound : ∀z∈xs,y≤z) : y≤least n xs := by
  induction xs with
  | nil => exact hn
  | cons z zs ih => exact Nat.le_min.mpr ⟨bound _ (by simp),ih (fun v hv => bound v (by simp [hv]))⟩

private theorem first_value (cuts : List Nat) (asc : cuts.Pairwise (· ≤ ·)) (bound : ∀p∈cuts,p<n) :
    (firstGE cuts x).getD n = above n x cuts := by
  induction cuts with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨ord,sorted⟩ := List.pairwise_cons.mp asc
    have tail := ih sorted (fun z hz => bound z (by simp [hz]))
    by_cases elig : x≤p
    · have lower : p ≤ above n x ps := least_lower (Nat.le_of_lt (bound p (by simp)))
        (fun z hz => ord z (List.mem_filter.mp hz).1)
      simp only [firstGE,List.find?_cons,decide_eq_true elig,if_true,Option.getD_some,
        above,List.filter_cons,least,Bool.true_eq]
      exact (Nat.min_eq_left lower).symm
    · simpa [firstGE,above,elig] using tail

/-- A row of the comparison-only answer has exactly the sites of the matching
terminal block, and gives each site precisely its certified optional closer. -/
theorem finishing_same (cert : Cover d n adj vs) (nd : vs.Nodup) (bound : ∀z∈vs,z<n)
    (bs : List (Comparison.Block Nat)) (roots : bs.map (readBlock n) = cert.blocks)
    {b : Comparison.Block Nat} (hb : b∈bs) :
    let out := Comparison.finishBlock natLT adj vs bs b
    (out.map Prod.fst).Perm b.members ∧ ∀ z o, (z,o)∈out → o=cert.closer z := by
  have bm : readBlock n b∈cert.blocks := roots ▸ List.mem_map.mpr ⟨b,hb,rfl⟩
  let c := cert.cuts (readBlock n b)
  have eq : b.members.filterMap (Comparison.proposal natLT adj vs bs b) = c :=
    filterMap_on_members _ (fun _ h => proposal_same cert nd bound bs roots b hb h)
  have cb : ∀p∈c, p<n := fun _ h => cert.actual _ (cert.cut_actual bm h)
  unfold Comparison.finishBlock
  rw [eq]
  dsimp only
  constructor
  · rw [sweep_vertices]; exact sort_perm _
  · intro z o hz
    have zm := (sort_perm _).mem_iff.mp (swept_site hz)
    have home := owner_of cert nd bm (show z∈(readBlock n b).sites from zm)
    have observed := sweep_mark _ _ (sort_ascending _) hz
    have sorted := sort_perm c
    have score := first_value (Comparison.ordered natLT c) (sort_ascending _)
      (fun _ hp => cb _ (sorted.mem_iff.mp hp)) (x:=z)
    have permEq : above n z (Comparison.ordered natLT c) = above n z c := least_perm n (sorted.filter _)
    have price : o.getD n = (cert.tag z).2 := by
      rw [observed,score,permEq]
      simp [Cover.tag,home,c]
    cases o with
    | none =>
      have empty : (cert.tag z).2=n := price.symm
      simp [Cover.closer,empty]
    | some p =>
      have actual := List.mem_of_find?_eq_some observed.symm
      have less := cb p (sorted.mem_iff.mp actual)
      have val : (cert.tag z).2=p := price.symm
      simp [Cover.closer,val,less]

/-- Complete reference refinement on finite ranks. The output has exactly the
certified purchases and terminal rows, in their native order, with the certified
closer at every vertex. Equality of row and closer is the reported bag relation. -/
theorem run_same (hd : 0<d) (adj : Rows) (symm : SymmetricRows adj)
    (vs : List Nat) (nd : vs.Nodup) (ub : ∀z∈vs,z<n) :
    let cert := terminalCover hd adj symm vs nd ub
    let answer := Comparison.run natLT adj d vs
    answer.purchases = cert.pivots ∧ ∃ bs : List (Comparison.Block Nat),
      bs.map (readBlock n) = cert.blocks ∧
      answer.blocks = bs.map (Comparison.finishBlock natLT adj vs bs) ∧
      ∀b∈bs, let out := Comparison.finishBlock natLT adj vs bs b
        (out.map Prod.fst).Perm b.members ∧ ∀z o, (z,o)∈out → o=cert.closer z := by
  let f := Comparison.regions natLT adj d vs.length vs
  let bs := f.flatMap (Comparison.Tree.blocks none none)
  have eq := forest_same hd adj symm vs.length vs nd ub (Nat.le_refl _)
  exact ⟨eq.1,bs,eq.2,rfl,fun _ h => finishing_same _ nd ub bs eq.2 h⟩

end SSSP.OrderedGrouping.Refinement
