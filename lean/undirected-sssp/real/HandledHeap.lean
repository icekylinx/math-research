import HeapTail

/-! Direct-address structural operations for a handled linking heap. A cut
splices one child out of its sibling row and prepends it to the root row.
The cascade follows marked parents and charges these physical splices to the
root-and-mark potential. -/
namespace UndirectedSSSP.HandledHeap

open Finset
open scoped BigOperators

abbrev Site (n : Nat) := Fin n

structure Forest (n : Nat) where
  live : Vector Bool n
  parent : Vector (Option (Site n)) n
  left : Vector (Option (Site n)) n
  right : Vector (Option (Site n)) n
  firstChild : Vector (Option (Site n)) n
  degree : Vector Nat n
  marked : Vector Bool n
  firstRoot : Option (Site n)

variable {n : Nat}

def empty (n : Nat) : Forest n :=
  ⟨Vector.replicate n false, Vector.replicate n none, Vector.replicate n none,
    Vector.replicate n none, Vector.replicate n none, Vector.replicate n 0,
    Vector.replicate n false, none⟩

private def put (a : Vector A n) (i : Site n) (v : A) : Vector A n :=
  a.set i.val v i.isLt

private def putAt (a : Vector A n) (i : Option (Site n)) (v : A) : Vector A n :=
  match i with
  | none => a
  | some j => put a j v

@[simp] private theorem get_put (a : Vector A n) (i j : Site n) (v : A) :
    (put a j v).get i = if i=j then v else a.get i := by
  by_cases same : i=j
  · subst j
    exact (Vector.getElem_set_self i.isLt).trans (by simp)
  · have ne : j.val ≠ i.val := fun e => same (Fin.ext e.symm)
    rw [ite_eq_right same]
    exact Vector.getElem_set_ne j.isLt i.isLt ne

@[simp] private theorem get_putAt (a : Vector A n) (i : Site n) (j : Option (Site n)) (v : A) :
    (putAt a j v).get i = if j=some i then v else a.get i := by
  cases j with
  | none => simp [putAt]
  | some j => simp [putAt,eq_comm]

/-- Initialize a fresh handle as the first root. The old first root receives
the new handle as predecessor. No child or root row is traversed. -/
def insertRoot (h : Forest n) (x : Site n) : Forest n :=
  { h with
    live := put h.live x true
    parent := put h.parent x none
    left := put (putAt h.left h.firstRoot (some x)) x none
    right := put h.right x h.firstRoot
    firstChild := put h.firstChild x none
    degree := put h.degree x 0
    marked := put h.marked x false
    firstRoot := some x }

/-- Cut a known child `x` of `p`, clear its mark and prepend it as a root.
The old links are read before making any writes. -/
def cut (h : Forest n) (x p : Site n) : Forest n :=
  let l := h.left.get x
  let r := h.right.get x
  { h with
    parent := put h.parent x none
    left := put (putAt (putAt h.left r l) h.firstRoot (some x)) x none
    right := put (putAt h.right l r) x h.firstRoot
    firstChild := if l.isNone then put h.firstChild p r else h.firstChild
    degree := put h.degree p (h.degree.get p-1)
    marked := put h.marked x false
    firstRoot := some x }

/-- Move `loser` from the root row to the front of `winner`'s children.
Children are stored with the most recently linked first. -/
def linkRoots (h : Forest n) (loser winner : Site n) : Forest n :=
  let l := h.left.get loser
  let r := h.right.get loser
  let child := h.firstChild.get winner
  { h with
    parent := put h.parent loser (some winner)
    left := put (putAt (putAt h.left r l) child (some loser)) loser none
    right := put (putAt h.right l r) loser child
    firstChild := put h.firstChild winner (some loser)
    degree := put h.degree winner (h.degree.get winner+1)
    marked := put h.marked loser false
    firstRoot := if l.isNone then r else h.firstRoot }

theorem linkRoots_links (h : Forest n) (loser winner i : Site n) :
    let result := linkRoots h loser winner
    result.left.get i = (if i=loser then none else if h.firstChild.get winner=some i then some loser
      else if h.right.get loser=some i then h.left.get loser else h.left.get i) ∧
    result.right.get i = (if i=loser then h.firstChild.get winner
      else if h.left.get loser=some i then h.right.get loser else h.right.get i) ∧
    result.firstChild.get i = (if i=winner then some loser else h.firstChild.get i) ∧
    result.degree.get i = (if i=winner then h.degree.get winner+1 else h.degree.get i) := by
  simp only [linkRoots,get_put,get_putAt,and_self]

@[simp] theorem linkRoots_parent (h : Forest n) (loser winner i : Site n) :
    (linkRoots h loser winner).parent.get i = if i=loser then some winner else h.parent.get i := by
  simp [linkRoots]

theorem cut_links (h : Forest n) (x p i : Site n) :
    let result := cut h x p
    result.left.get i = (if i=x then none else if h.firstRoot=some i then some x
      else if h.right.get x=some i then h.left.get x else h.left.get i) ∧
    result.right.get i = (if i=x then h.firstRoot else if h.left.get x=some i then h.right.get x
      else h.right.get i) ∧
    result.firstChild.get i = (if (h.left.get x).isNone ∧ i=p then h.right.get x
      else h.firstChild.get i) ∧
    result.degree.get i = (if i=p then h.degree.get p-1 else h.degree.get i) := by
  simp only [cut,get_put,get_putAt]
  by_cases first : (h.left.get x).isNone <;> simp [first]

@[simp] theorem cut_parent (h : Forest n) (x p i : Site n) :
    (cut h x p).parent.get i = if i=x then none else h.parent.get i := by simp [cut]

@[simp] theorem cut_mark (h : Forest n) (x p i : Site n) :
    (cut h x p).marked.get i = if i=x then false else h.marked.get i := by simp [cut]

def setMark (h : Forest n) (x : Site n) : Forest n :=
  { h with marked := put h.marked x true }

@[simp] theorem setMark_read (h : Forest n) (x i : Site n) :
    (setMark h x).marked.get i = if i=x then true else h.marked.get i := by simp [setMark]

/-- Active parent links only, with an erased ranking witness used to prove
that a cascade bounded by the number of handles reaches its stopping case. -/
structure Parents (h : Forest n) : Prop where
  liveParent : ∀ x p, h.live.get x=true → h.parent.get x=some p → h.live.get p=true
  ranking : ∃ height : Site n → Nat,
    (∀ x, height x<n) ∧ ∀ x p, h.parent.get x=some p → height p<height x

theorem empty_parents (n : Nat) : Parents (empty n) := by
  refine ⟨?_, ?_⟩
  · simp [empty,Vector.get]
  · exact ⟨fun x => x.val,fun x => x.isLt,by simp [empty,Vector.get]⟩

theorem insertRoot_parents {h : Forest n} (good : Parents h) (x : Site n) : Parents (insertRoot h x) := by
  have retains (a b) (link : (insertRoot h x).parent.get a=some b) :
      a≠x ∧ h.parent.get a=some b := by
    by_cases same : a=x <;> simp_all [insertRoot]
  obtain ⟨height,small,order⟩ := good.ranking
  refine ⟨?_,⟨height,small,fun a b edge => order a b (retains a b edge).2⟩⟩
  intro a b live link
  obtain ⟨other,edge⟩ := retains a b link
  have old : h.live.get a=true := by simpa [insertRoot,other] using live
  by_cases eq : b=x
  · simp [insertRoot,eq]
  · simpa [insertRoot,eq] using good.liveParent a b old edge

theorem cut_parents {h : Forest n} (good : Parents h) (x p : Site n) : Parents (cut h x p) := by
  have retained : ∀ a b, (cut h x p).parent.get a=some b → h.parent.get a=some b := by
    intro a b eq
    by_cases same : a=x <;> simp_all
  obtain ⟨height,small,ordered⟩ := good.ranking
  exact ⟨fun a b live edge => good.liveParent a b live (retained a b edge),
    ⟨height,small,fun a b edge => ordered a b (retained a b edge)⟩⟩

theorem setMark_parents {h : Forest n} (good : Parents h) (x : Site n) : Parents (setMark h x) :=
  ⟨good.liveParent,good.ranking⟩

private def siteCredit (h : Forest n) (i : Site n) : Nat :=
  if h.live.get i then
    (if (h.parent.get i).isNone then 1 else 0) + (if h.marked.get i then 2 else 0)
  else 0

/-- One unit per root and two per marked live node. -/
def potential (h : Forest n) : Nat := ∑ i : Site n, siteCredit h i

private theorem sum_change (x : Site n) (a b : Site n → Nat)
    (rest : ∀ i, i≠x → a i=b i) :
    (∑ i, a i) + b x = (∑ i, b i) + a x := by
  have same : ∑ i ∈ (univ : Finset (Site n)).erase x, a i =
      ∑ i ∈ (univ : Finset (Site n)).erase x, b i :=
    Finset.sum_congr rfl (fun i hi => rest i (Finset.mem_erase.mp hi).1)
  rw [←Finset.sum_erase_add univ a (Finset.mem_univ x),
    ←Finset.sum_erase_add univ b (Finset.mem_univ x),same]
  omega

theorem potential_le (h : Forest n) : potential h ≤ 3*n := by
  calc
    potential h ≤ ∑ _ : Site n, 3 := by
      apply Finset.sum_le_sum
      intro i _
      unfold siteCredit
      split_ifs <;> omega
    _ = 3*n := by simp [Nat.mul_comm]

theorem insertRoot_credit (h : Forest n) (x : Site n) (fresh : h.live.get x=false) :
    potential (insertRoot h x)=potential h+1 := by
  have eq := sum_change x (siteCredit (insertRoot h x)) (siteCredit h) (fun i hi => by
    simp [siteCredit,hi,insertRoot])
  simpa [siteCredit,insertRoot,fresh,potential] using eq

theorem cut_credit (h : Forest n) (x p : Site n) (live : h.live.get x=true)
    (parent : h.parent.get x=some p) :
    potential (cut h x p) + (if h.marked.get x then 2 else 0) = potential h + 1 := by
  have eq := sum_change x (siteCredit (cut h x p)) (siteCredit h) (fun i hi => by
    simp [siteCredit,hi,cut])
  simpa [siteCredit,cut,live,parent,potential] using eq

theorem linkRoots_credit (h : Forest n) (loser winner : Site n) (live : h.live.get loser=true)
    (root : h.parent.get loser=none) :
    potential (linkRoots h loser winner)+1+(if h.marked.get loser then 2 else 0) = potential h := by
  have eq := sum_change loser (siteCredit (linkRoots h loser winner)) (siteCredit h) (fun i hi => by
    simp [siteCredit,hi,linkRoots])
  simpa [siteCredit,linkRoots,live,root,potential,Nat.add_assoc] using eq

theorem setMark_credit (h : Forest n) (x : Site n) (live : h.live.get x=true)
    (clear : h.marked.get x=false) : potential (setMark h x)=potential h+2 := by
  have credit : potential (setMark h x) + siteCredit h x =
      potential h + siteCredit (setMark h x) x := by
    exact sum_change x (siteCredit (setMark h x)) (siteCredit h) (fun i hi => by
      simp [siteCredit,hi,setMark])
  have before : siteCredit h x = if (h.parent.get x).isNone then 1 else 0 := by
    simp [siteCredit,live,clear]
  have after : siteCredit (setMark h x) x = (if (h.parent.get x).isNone then 1 else 0)+2 := by
    simp [siteCredit,setMark,live]
  rw [before,after] at credit
  omega

structure Cascade (n : Nat) where
  forest : Forest n
  cuts : Nat
  finished : Bool

/-- Stop on a root or the first previously unmarked nonroot. On a marked
nonroot, perform a physical cut and continue at its former parent. -/
def cascade (h : Forest n) (x : Site n) : Nat → Cascade n
  | 0 => ⟨h,0,false⟩
  | fuel+1 =>
    match h.parent.get x with
    | none => ⟨h,0,true⟩
    | some p =>
      if h.marked.get x then
        let tail := cascade (cut h x p) p fuel
        ⟨tail.forest,tail.cuts+1,tail.finished⟩
      else ⟨setMark h x,0,true⟩

theorem cascade_credit (h : Forest n) (x : Site n) (fuel : Nat)
    (good : Parents h) (live : h.live.get x=true) :
    (cascade h x fuel).cuts + potential (cascade h x fuel).forest ≤ potential h+2 := by
  induction fuel generalizing h x with
  | zero => simp [cascade]
  | succ fuel ih =>
    cases hp : h.parent.get x with
    | none => simp [cascade,hp]
    | some p =>
      cases hm : h.marked.get x with
      | false => simp [cascade,hp,hm,setMark_credit h x live hm]
      | true =>
        have liveP : (cut h x p).live.get p=true := good.liveParent x p live hp
        have rest := ih (cut h x p) p (cut_parents good x p) liveP
        have fee := cut_credit h x p live hp
        simp only [hm,ite_true] at fee
        simp only [cascade,hp,hm,ite_true]
        omega

private theorem cascade_terminates (h : Forest n) (height : Site n → Nat) (x : Site n) (fuel : Nat)
    (ordered : ∀ a b, h.parent.get a=some b → height b<height a) (fits : height x<fuel) :
    (cascade h x fuel).finished=true := by
  induction fuel generalizing h x with
  | zero => omega
  | succ fuel ih =>
    cases hp : h.parent.get x with
    | none => simp [cascade,hp]
    | some p =>
      cases hm : h.marked.get x with
      | false => simp [cascade,hp,hm]
      | true =>
        have shorter := ordered x p hp
        simp only [cascade,hp,hm,ite_true]
        apply ih
        · intro a b edge
          apply ordered a b
          by_cases same : a=x <;> simp_all
        · omega

theorem cascade_finished (h : Forest n) (x : Site n) (good : Parents h) :
    (cascade h x n).finished=true := by
  obtain ⟨height,small,ordered⟩ := good.ranking
  exact cascade_terminates h height x n ordered (small x)

theorem cascade_parents (h : Forest n) (x : Site n) (fuel : Nat) (good : Parents h) :
    Parents (cascade h x fuel).forest := by
  induction fuel generalizing h x with
  | zero => exact good
  | succ fuel ih =>
    cases hp : h.parent.get x with
    | none => simpa [cascade,hp] using good
    | some p =>
      cases hm : h.marked.get x with
      | false => simpa [cascade,hp,hm] using setMark_parents good x
      | true => simpa [cascade,hp,hm] using ih (cut h x p) p (cut_parents good x p)

theorem cascade_parent_subset (h : Forest n) (x : Site n) (fuel : Nat) (a b : Site n)
    (edge : (cascade h x fuel).forest.parent.get a=some b) : h.parent.get a=some b := by
  induction fuel generalizing h x with
  | zero => exact edge
  | succ fuel ih =>
    cases hp : h.parent.get x with
    | none => simpa [cascade,hp] using edge
    | some p =>
      cases hm : h.marked.get x with
      | false => simpa [cascade,hp,hm,setMark] using edge
      | true =>
        have previous := ih (cut h x p) p (by simpa [cascade,hp,hm] using edge)
        by_cases eq : a=x <;> simp_all

/-- A key decrease violating its parent edge performs one ordinary cut and
then applies the cascade to the former parent. -/
def cutCascade (h : Forest n) (x p : Site n) : Cascade n :=
  let tail := cascade (cut h x p) p n
  ⟨tail.forest,tail.cuts+1,tail.finished⟩

theorem cutCascade_credit (h : Forest n) (x p : Site n)
    (good : Parents h) (live : h.live.get x=true) (parent : h.parent.get x=some p) :
    (cutCascade h x p).cuts + potential (cutCascade h x p).forest ≤ potential h+4 := by
  have liveP : (cut h x p).live.get p=true := good.liveParent x p live parent
  have rest := cascade_credit (cut h x p) p n (cut_parents good x p) liveP
  have fee := cut_credit h x p live parent
  simp only [cutCascade]
  omega

theorem cutCascade_finished (h : Forest n) (x p : Site n) (good : Parents h) :
    (cutCascade h x p).finished=true :=
  cascade_finished (cut h x p) p (cut_parents good x p)

theorem cutCascade_root (h : Forest n) (x p : Site n) : (cutCascade h x p).forest.parent.get x=none := by
  cases hnew : (cutCascade h x p).forest.parent.get x with
  | none => rfl
  | some a =>
    have previous := cascade_parent_subset (cut h x p) p n x a hnew
    simp at previous

section Rows

/-- Traverse just one stored sibling row using its direct successor links. -/
def readRow (h : Forest n) (start : Option (Site n)) : Nat → List (Site n)
  | 0 => []
  | fuel+1 =>
    match start with
    | none => []
    | some x => x :: readRow h (h.right.get x) fuel

/-- A ghost row follows the actual successor cells, ending at `none`. -/
inductive Follows (h : Forest n) : Option (Site n) → List (Site n) → Prop
  | nil : Follows h none []
  | cons (x : Site n) (tail : Follows h (h.right.get x) xs) : Follows h (some x) (x::xs)

theorem readRow_exact {h : Forest n} {start : Option (Site n)} {xs : List (Site n)}
    (follows : Follows h start xs) (fuel : Nat) (enough : xs.length≤fuel) :
    readRow h start fuel=xs := by
  induction follows generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x tail ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => rw [readRow, ih fuel (by simpa using enough)]

theorem readRow_count (h : Forest n) (start : Option (Site n)) (fuel : Nat) :
    (readRow h start fuel).length≤fuel := by
  induction fuel generalizing start with
  | zero => exact le_rfl
  | succ fuel ih =>
    cases start with
    | none => simp [readRow]
    | some x => simpa [readRow] using Nat.succ_le_succ (ih (h.right.get x))

def readChildren (h : Forest n) (x : Site n) : List (Site n) :=
  readRow h (h.firstChild.get x) (h.degree.get x)

def liveSet (h : Forest n) : Finset (Site n) := univ.filter (fun x => h.live.get x=true)

/-- The child rows can be supplied in chronological link order, while
their physical linked representation stores the newest first. The final
field is the usual bound on losses that makes degree-tail charging valid. -/
structure ChildRows (h : Forest n) where
  chronological : Site n → List (Site n)
  follows : ∀ x∈liveSet h,
    Follows h (h.firstChild.get x) (chronological x).reverse
  counted : ∀ x∈liveSet h, h.degree.get x=(chronological x).length
  inside : ∀ x∈liveSet h, ∀ y∈chronological x, y∈liveSet h
  owned : ∀ x∈liveSet h, ∀ y∈chronological x, h.parent.get y=some x
  distinct : ∀ x∈liveSet h, (chronological x).Nodup
  losses : ∀ x∈liveSet h, ∀ j : Fin (chronological x).length,
    j.val ≤ h.degree.get ((chronological x).get j)+1

theorem ChildRows.read_exact {h : Forest n} (rows : ChildRows h) (x : Site n) (live : x∈liveSet h) :
    readChildren h x=(rows.chronological x).reverse :=
  readRow_exact (rows.follows x live) _ (by simp [rows.counted x live])

def ChildRows.tailView {h : Forest n} (rows : ChildRows h) : HeapTail.Heap (Site n) where
  live := liveSet h
  children := rows.chronological
  owner := h.parent.get
  inside := rows.inside
  owned := rows.owned
  distinct := rows.distinct
  linkOrder := by
    intro x lx j
    have hy := rows.inside x lx _ (List.get_mem _ j)
    exact (rows.counted _ hy) ▸ rows.losses x lx j

/-- The actual bounded successor traversals for a batch satisfy the
degree-tail bound when the stored chronological certificate is valid. -/
theorem ChildRows.batch_reads {h : Forest n} (rows : ChildRows h) (s : Finset (Site n))
    (live : s⊆liveSet h) (nonempty : 0<s.card) :
    s.sum (fun x => (readChildren h x).length) ≤
      (3*((liveSet h).card/s.card).log2+9)*s.card := by
  have agrees : s.sum (fun x => (readChildren h x).length) = s.sum (HeapTail.degree rows.tailView) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [rows.read_exact x (live hx),HeapTail.degree,ChildRows.tailView]
  rw [agrees]
  have bound := HeapTail.degree_sum rows.tailView s live nonempty
  rw [show rows.tailView.live=liveSet h from rfl] at bound
  exact bound

end Rows

section Keys

variable {W : Type*} [LinearOrder W]

structure Queue (n : Nat) (W : Type*) where
  forest : Forest n
  key : Vector (Option W) n
  minimum : Option (Site n)

def blank (n : Nat) (W : Type*) : Queue n W :=
  ⟨empty n,Vector.replicate n none,none⟩

/-- Inspect only the old minimum's key and the new candidate. -/
private def newMinimum (keys : Vector (Option W) n) (x : Site n) (key : W) :
    Option (Site n) → Option (Site n)
  | none => some x
  | some i =>
    match keys.get i with
    | none => some x
    | some best => if key<best then some x else some i

def Minimum (keys : Vector (Option W) n) : Option (Site n) → Prop
  | none => ∀ i, keys.get i=none
  | some i => ∃ v, keys.get i=some v ∧ ∀ j w, keys.get j=some w → v≤w

theorem blank_minimum (n : Nat) (W : Type*) [LinearOrder W] :
    Minimum (blank n W).key (blank n W).minimum := by
  simp [Minimum,blank,Vector.get]

private theorem newMinimum_valid (keys : Vector (Option W) n) (x : Site n) (k : W)
    (i : Option (Site n)) (best : Minimum keys i) (low : ∀ v, keys.get x=some v → k≤v) :
    Minimum (put keys x (some k)) (newMinimum keys x k i) := by
  cases i with
  | none =>
    refine ⟨k,by simp,?_⟩
    intro j w hj
    by_cases same : j=x <;> simp_all [Minimum]
  | some i =>
    obtain ⟨v,hv,least⟩ := best
    by_cases same : i=x
    · subst i
      have next : newMinimum keys x k (some x)=some x := by simp [newMinimum,hv]
      rw [next]
      refine ⟨k,by simp,?_⟩
      intro j w new
      by_cases eq : j=x
      · have e : k=w := Option.some.inj (by simpa [eq] using new)
        exact e.le
      · exact (low v hv).trans (least j w (by simpa [eq] using new))
    · by_cases before : k<v
      · simp only [newMinimum,hv,ite_eq_left before]
        refine ⟨k,by simp,?_⟩
        intro j w new
        by_cases eq : j=x
        · have e : k=w := Option.some.inj (by simpa [eq] using new)
          exact e.le
        · exact (le_of_lt before).trans (least j w (by simpa [eq] using new))
      · simp only [newMinimum,hv,ite_eq_right before]
        refine ⟨v,by simpa [same] using hv,?_⟩
        intro j w new
        by_cases eq : j=x
        · have e : k=w := Option.some.inj (by simpa [eq] using new)
          exact (le_of_not_gt before).trans e.le
        · exact least j w (by simpa [eq] using new)

def insert (h : Queue n W) (x : Site n) (k : W) : Queue n W :=
  ⟨insertRoot h.forest x,put h.key x (some k),newMinimum h.key x k h.minimum⟩

theorem insert_minimum (h : Queue n W) (x : Site n) (k : W) (fresh : h.key.get x=none)
    (best : Minimum h.key h.minimum) : Minimum (insert h x k).key (insert h x k).minimum :=
  newMinimum_valid h.key x k h.minimum best (by simp [fresh])

/-- A decrease looks at one parent key. A violated parent edge starts the
splice cascade. Otherwise the topology needs no writes. -/
def decreaseTopology (h : Queue n W) (x : Site n) (k : W) : Cascade n :=
  match h.forest.parent.get x with
  | none => ⟨h.forest,0,true⟩
  | some p =>
    match h.key.get p with
    | none => ⟨h.forest,0,true⟩
    | some parentKey => if k<parentKey then cutCascade h.forest x p else ⟨h.forest,0,true⟩

def decrease (h : Queue n W) (x : Site n) (k : W) : Queue n W × Nat :=
  let result := decreaseTopology h x k
  (⟨result.forest,put h.key x (some k),newMinimum h.key x k h.minimum⟩,result.cuts)

theorem decrease_minimum (h : Queue n W) (x : Site n) (k : W)
    (low : ∀ v, h.key.get x=some v → k≤v) (best : Minimum h.key h.minimum) :
    Minimum (decrease h x k).1.key (decrease h x k).1.minimum :=
  newMinimum_valid h.key x k h.minimum best low

theorem decrease_credit (h : Queue n W) (x : Site n) (k : W)
    (good : Parents h.forest) (live : h.forest.live.get x=true) :
    (decrease h x k).2 + potential (decrease h x k).1.forest ≤ potential h.forest+4 := by
  unfold decrease decreaseTopology
  cases parent : h.forest.parent.get x with
  | none => simp
  | some p =>
    cases key : h.key.get p with
    | none => simp [key]
    | some v =>
      by_cases violation : k<v
      · simpa [key,violation] using cutCascade_credit h.forest x p good live parent
      · simp [key,violation]

theorem decrease_parent_subset (h : Queue n W) (x : Site n) (k : W) (a b : Site n)
    (edge : (decrease h x k).1.forest.parent.get a=some b) : h.forest.parent.get a=some b := by
  unfold decrease decreaseTopology at edge
  cases parent : h.forest.parent.get x with
  | none => simpa [parent] using edge
  | some p =>
    cases key : h.key.get p with
    | none => simpa [parent,key] using edge
    | some v =>
      by_cases violation : k<v
      · have next : (cascade (cut h.forest x p) p n).forest.parent.get a=some b := by
          simpa [parent,key,violation,cutCascade] using edge
        have old := cascade_parent_subset _ _ _ a b next
        by_cases eq : a=x <;> simp_all
      · simpa [parent,key,violation] using edge

theorem decrease_root_of_violation (h : Queue n W) (x p : Site n) (k v : W)
    (parent : h.forest.parent.get x=some p) (key : h.key.get p=some v) (violation : k<v) :
    (decrease h x k).1.forest.parent.get x=none := by
  simpa [decrease,decreaseTopology,parent,key,violation] using cutCascade_root h.forest x p

def HeapOrdered (h : Queue n W) : Prop :=
  ∀ a b u v, h.forest.parent.get a=some b → h.key.get a=some u → h.key.get b=some v → v≤u

theorem decrease_ordered (h : Queue n W) (x : Site n) (old k : W)
    (original : h.key.get x=some old) (low : k≤old) (good : Parents h.forest)
    (ordered : HeapOrdered h) : HeapOrdered (decrease h x k).1 := by
  intro a b u v newParent newChild newKey
  have edge := decrease_parent_subset h x k a b newParent
  have different : b≠a := by
    obtain ⟨height,_,strict⟩ := good.ranking
    intro same
    subst b
    exact Nat.lt_irrefl _ (strict _ _ edge)
  by_cases child : a=x
  · subst a
    have childKey : k=u := Option.some.inj (by simpa [decrease] using newChild)
    have parentKey : h.key.get b=some v := by simpa [decrease,different] using newKey
    rw [←childKey]
    apply le_of_not_gt
    intro bad
    rw [decrease_root_of_violation h x b k v edge parentKey bad] at newParent
    contradiction
  · have childKey : h.key.get a=some u := by simpa [decrease,child] using newChild
    by_cases parent : b=x
    · subst b
      have new : k=v := Option.some.inj (by simpa [decrease] using newKey)
      exact new.ge.trans (low.trans (ordered _ _ _ _ edge childKey original))
    · exact ordered _ _ _ _ edge childKey (by simpa [decrease,parent] using newKey)

end Keys

end UndirectedSSSP.HandledHeap
