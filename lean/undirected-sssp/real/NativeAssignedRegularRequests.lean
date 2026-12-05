import NativeAssignedRegularScan
import NativePlateauHosts

/-! Generate the first-placement request of a real backward operation.
The decision uses its stored two Euler words and its one prepared LCA
answer. The allowance comparison chooses the actual protected endpoint;
forward rows and rows already paid at their working delay issue nothing. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularRequests
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Side)
open NativeVirtualRosters (lca)
open NativeSoftBodyEulerWords (Word name)
open NativeClockLCA (offset)
open NativeAssignedRegularScan (Request)
open AffordablePlacement (Container)
open OrderedCuts (Location permits)
open MarkTree (Site)
variable {t : ClockTree}

theorem ends (x y : Site t) : (lca x y).Holds x ∧ (lca x y).Holds y := by
  induction t with
  | vertex => cases x;cases y;exact ⟨trivial,trivial⟩
  | join l w r il ir =>
    cases x <;> cases y <;> first | exact il _ _ | exact ir _ _ | exact ⟨trivial,trivial⟩

theorem test (work : ℝ) (x y : Site t) :
    permits work x y ↔ offset x≤offset y ∨ (lca x y).height≤work := by
  induction t with
  | vertex => cases x;cases y;simp [permits,offset]
  | join l w r il ir =>
    cases x with
    | left x => cases y with
      | left y => simpa only [permits,offset,lca,Container.height,Nat.add_le_add_iff_left] using il x y
      | right y =>
        have small := NativeClockLCA.offset_lt x
        have before : offset (Site.left (r:=r) (w:=w) x)≤offset (Site.right (l:=l) (w:=w) y) := by simp only [offset];omega
        simp only [permits,true_iff]
        exact Or.inl before
    | right x => cases y with
      | left y =>
        have small := NativeClockLCA.offset_lt y
        have after : ¬offset (Site.right (l:=l) (w:=w) x)≤offset (Site.left (r:=r) (w:=w) y) := by simp only [offset];omega
        simp only [permits,lca,Container.height,BarrierOrder.unit,after,false_or]
      | right y => simpa only [permits,offset,lca,Container.height,Nat.add_le_add_iff_left] using ir x y

variable {d : Nat} {trees : Nat→ClockTree}
  (whereAt : Fin d→Location trees) (allowance : Fin d→ℝ) (direction : Fin d→Side)

structure Row where
  tail : Fin d
  head : Fin d
  root : Nat
  first : Site (trees root)
  last : Site (trees root)
  tail_at : whereAt tail=⟨root,first⟩
  head_at : whereAt head=⟨root,last⟩
  leftWord : Nat
  rightWord : Nat
  left_eq : leftWord=offset first
  right_eq : rightWord=offset last
  joint : Word
  joint_eq : joint=name 0 0 (lca first last)
  physical : Word
  resolved : ∃c : Container (trees root),physical=name 0 0 c ∧ (lca first last).Nested c ∧ c.height=(lca first last).height
  normalized : BarrierOrder.HeightOrdered (trees root) →
    physical=name 0 0 (NativePlateauHosts.promote (lca first last))
  work : ℝ
  allowed : permits (max work (max (allowance tail) (allowance head))) first last
  tail_safe : direction tail≠.front→allowance tail≤work
  head_safe : direction head≠.rear→allowance head≤work

namespace Row
variable {whereAt allowance direction}

def host (r : Row whereAt allowance direction) : Container (trees r.root) := Classical.choose r.resolved

theorem atHost (r : Row whereAt allowance direction) :
    r.physical=name 0 0 r.host ∧ (lca r.first r.last).Nested r.host ∧ r.host.height=(lca r.first r.last).height :=
  Classical.choose_spec r.resolved

theorem inside (r : Row whereAt allowance direction) : r.host.Holds r.first ∧ r.host.Holds r.last :=
  ⟨NativeAssignedRegularScan.contains r.atHost.2.1 (ends r.first r.last).1,
    NativeAssignedRegularScan.contains r.atHost.2.1 (ends r.first r.last).2⟩

theorem earlier (r : Row whereAt allowance direction) : r.physical.enter≤AffordablePlacement.front (lca r.first r.last) := by
  rw [r.atHost.1]
  change AffordablePlacement.front r.host≤_
  by_cases same : lca r.first r.last=r.host
  · rw [same]
  · exact (AffordablePlacement.nested_strict r.atHost.2.1 same).1.le

end Row

def request (i : Fin d) (root : Nat) (x : Site (trees root)) (located : whereAt i=⟨root,x⟩)
    (c : Container (trees root)) (word : Word) (stored : word=name 0 0 c)
    (inside : c.Holds x) (priced : c.height≤allowance i) : Request whereAt allowance :=
  ⟨i,word,by rw [located];exact ⟨c,stored,inside,priced⟩⟩

variable (r : Row whereAt allowance direction)

private theorem reverse_price (back : ¬r.leftWord≤r.rightWord) :
    r.joint.unit≤max r.work (max (allowance r.tail) (allowance r.head)) := by
  have no : ¬offset r.first≤offset r.last := by simpa only [r.left_eq,r.right_eq] using back
  have paid := ((test _ r.first r.last).mp r.allowed).resolve_left no
  simpa only [r.joint_eq,name] using paid

private theorem tail_direction (bad : ¬r.joint.unit≤r.work) (paid : r.joint.unit≤allowance r.tail) :
    direction r.tail=.front := by
  by_contra no
  exact bad (paid.trans (r.tail_safe no))

private theorem head_price (back : ¬r.leftWord≤r.rightWord) (bad : ¬r.joint.unit≤r.work)
    (tail : ¬r.joint.unit≤allowance r.tail) : r.joint.unit≤allowance r.head :=
  (le_max_iff.mp ((le_max_iff.mp (reverse_price whereAt allowance direction r back)).resolve_left bad)).resolve_left tail

private theorem head_direction (bad : ¬r.joint.unit≤r.work) (paid : r.joint.unit≤allowance r.head) :
    direction r.head=.rear := by
  by_contra no
  exact bad (paid.trans (r.head_safe no))

def issue : Option (Request whereAt allowance) :=
  if ahead : r.leftWord≤r.rightWord then none
  else if paid : r.joint.unit≤r.work then none
  else if tail : r.joint.unit≤allowance r.tail then
    some (request whereAt allowance r.tail r.root r.first r.tail_at r.host r.physical r.atHost.1
      r.inside.1 (by simpa only [r.joint_eq,name,r.atHost.2.2] using tail))
  else
    some (request whereAt allowance r.head r.root r.last r.head_at r.host r.physical r.atHost.1
      r.inside.2 (by
        simpa only [r.joint_eq,name,r.atHost.2.2] using head_price whereAt allowance direction r ahead paid tail))

theorem unnecessary (none : issue whereAt allowance direction r=none) : permits r.work r.first r.last := by
  unfold issue at none
  split at none
  · rename_i before
    exact (test _ _ _).mpr (.inl (by simpa only [r.left_eq,r.right_eq] using before))
  · split at none
    · rename_i paid
      exact (test _ _ _).mpr (.inr (by simpa only [r.joint_eq,name] using paid))
    · split at none <;> contradiction

/-- The selected original endpoint has the prescribed direction and the
request stores the physical representative of the row's real binary LCA. The explicit endpoint equality
also retains duplicate or parallel original occurrences independently. -/
theorem selected (picked : Request whereAt allowance) (found : issue whereAt allowance direction r=some picked) :
    picked.word=r.physical ∧
      ((picked.id=r.tail ∧ direction r.tail=.front ∧ r.joint.unit≤allowance r.tail) ∨
       (picked.id=r.head ∧ direction r.head=.rear ∧ r.joint.unit≤allowance r.head)) := by
  unfold issue at found
  split at found
  · contradiction
  · rename_i back
    split at found
    · contradiction
    · rename_i bad
      split at found
      · rename_i paid
        obtain rfl := Option.some.inj found
        exact ⟨rfl,.inl ⟨rfl,tail_direction whereAt allowance direction r bad paid,paid⟩⟩
      · rename_i no
        have paid := head_price whereAt allowance direction r back bad no
        obtain rfl := Option.some.inj found
        exact ⟨rfl,.inr ⟨rfl,head_direction whereAt allowance direction r bad paid,paid⟩⟩

def tests : Nat :=
  if r.leftWord≤r.rightWord then 1 else if r.joint.unit≤r.work then 2 else 3

theorem tests_bound : tests whereAt allowance direction r≤3 := by
  unfold tests
  split <;> try omega
  split <;> omega

def generated (rows : List (Row whereAt allowance direction)) := rows.filterMap (issue whereAt allowance direction)

theorem volume (rows : List (Row whereAt allowance direction)) :
    (generated whereAt allowance direction rows).length≤rows.length := List.length_filterMap_le ..

theorem charged (rows : List (Row whereAt allowance direction)) :
    (rows.map (tests whereAt allowance direction)).sum+
      (NativeAssignedRegularScan.run whereAt allowance (generated whereAt allowance direction rows)).reads+
      (NativeAssignedRegularScan.run whereAt allowance (generated whereAt allowance direction rows)).comparisons+
      (NativeAssignedRegularScan.run whereAt allowance (generated whereAt allowance direction rows)).writes≤d+6*rows.length := by
  have tests (xs : List (Row whereAt allowance direction)) : (xs.map (tests whereAt allowance direction)).sum≤3*xs.length := by
    induction xs with
    | nil => simp
    | cons r xs ih =>
      have bound := tests_bound whereAt allowance direction r
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have charged := NativeAssignedRegularScan.work whereAt allowance (generated whereAt allowance direction rows)
  have size := volume whereAt allowance direction rows
  have calls := tests rows
  omega

end UndirectedSSSP.NativeAssignedRegularRequests
