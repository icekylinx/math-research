import NativeShellDiscovery

/-! Rounding and constant-time scaled comparisons on the short price
components. The ordinary component traversal supplies a coarse integer
hint. One binary search inside that short interval gives the unit-octave
rank. Extra octaves are allocated only in components with positive
prices, once per such component. -/
noncomputable section
namespace UndirectedSSSP.NativePaddedGrids
open scoped NNReal BigOperators
open NativeNearComponents NativeNearTables
open NativeRadialEnvelope (Directed)
variable {n m : Nat} (q : Input n m) (pad : Nat)

abbrev Active (a : Block q) := 0<r q (minimum q a)
def positives : Finset (Block q) := Finset.univ.filter (Active q)
def width (a : Block q) := (2*((groups q).get a).length)*q.exponent + if Active q a then pad else 0

theorem active (x : Fin n) (pos : 0<r q x) : Active q (block q x) := by
  have travel : ∀{a b},Bottleneck.Path (Directed (links q)) a b → 0<r q a → 0<r q b := by
    intro a b path
    induction path with
    | nil => exact id
    | cons e _ ih => exact fun _ => ih ((directed q _ _).mp e).choose_spec.2.2.2.1
  exact travel ((same q x _).mp (minimum_spec q (block q x)).1.symm) pos

def grids :=
  let groups := groups q
  let roots := NativeShellDiscovery.roots q
  let radius := q.radius
  Vector.ofFn (fun a : Block q =>
    let low := radius.get (roots.get a)
    let wide := (2*(groups.get a).length)*q.exponent + if 0<low then pad else 0
    (prices 1 wide (positiveBase low)).toArray)

theorem grid_read (a : Block q) (j : Nat) (fit : j≤width q pad a) :
    (((grids q pad).get a)[j]?).getD 0=base q a*2^j := by
  have read : (grids q pad).get a=(prices 1 (width q pad a) (base q a)).toArray := by
    rw [grids,show (Vector.ofFn _).get a=_ from Vector.getElem_ofFn a.isLt,NativeShellDiscovery.root_read]
    rfl
  rw [read]
  simpa only [pow_one] using price_read 1 _ j _ fit

def hints := (NativeShellDiscovery.levels q).map (·*q.exponent)
def positions :=
  let grid := grids q pad
  let hint := hints q
  let part := (parts q).2.owner
  let values := q.radius
  Vector.ofFn (fun x => DyadicTable.locate (grid.get (part.get x)) 0 (values.get x) (hint.get x) q.exponent)

theorem search_work (x : Fin n) : ((positions q pad).get x).2≤DyadicTable.bits q.exponent := by
  unfold positions
  rw [show (Vector.ofFn _).get x=_ from Vector.getElem_ofFn x.isLt]
  exact DyadicTable.comparisons _ _ _ _

theorem position_at {x : Fin n} (hp : 0<q.exponent) (pos : 0<r q x) :
    let a := block q x
    let i := ((positions q pad).get x).1
    i+pad≤width q pad a ∧ base q a*2^i≤r q x ∧ r q x<base q a*2^(i+1) := by
  let a := block q x
  let u := ideal q hp x
  let p := q.exponent
  let start := u*p
  let read := fun i : Nat => (((grids q pad).get a)[i]?).getD 0
  let t := DyadicTable.predecessor read (r q x) start p
  have recorded : (hints q).get x=start := (Vector.getElem_map _ x.isLt).trans (congrArg (·*p) (NativeShellDiscovery.level_read q hp x))
  have scan : (positions q pad).get x=t := by
    rw [positions,show (Vector.ofFn _).get x=_ from Vector.getElem_ofFn x.isLt]
    change DyadicTable.predecessor read (r q x) ((hints q).get x) p=t
    rw [recorded]
  have span := index_bound q hp x
  change u+2≤2*((groups q).get a).length at span
  have cap : start+p+pad≤width q pad a := by
    rw [width,ite_eq_left (active q x pos)]
    have w := Nat.mul_le_mul_right p (show u+1≤2*((groups q).get a).length by omega)
    rw [Nat.add_mul,Nat.one_mul] at w
    exact Nat.add_le_add_right w pad
  obtain ⟨low,high⟩ := brackets q hp x pos
  have low' : base q a*2^start≤r q x := by simpa only [a,start,u,p,Nat.mul_comm (ideal q hp x) q.exponent,pow_mul] using low
  have high' : r q x<base q a*2^(start+p) := by
    have e : start+p=q.exponent*(ideal q hp x+1) := by dsimp [start,u,p]; ring
    rwa [e,pow_mul]
  have beginAt : read start≤r q x := (grid_read q pad a start (by omega)).le.trans low'
  obtain ⟨_,bound,below,done|next⟩ := DyadicTable.predecessor_spec read (r q x) start p beginAt
  · change t.1=start+p at done
    change read t.1≤_ at below
    rw [done] at below
    exact (high'.not_ge ((grid_read q pad a (start+p) (by omega)).symm.le.trans below)).elim
  · change t.1≤start+p at bound
    change read t.1≤_ at below
    change r q x<read (t.1+1) at next
    have inside : t.1<start+p := lt_of_le_of_ne bound (fun same => by
      rw [same] at below
      exact high'.not_ge ((grid_read q pad a (start+p) (by omega)).symm.le.trans below))
    rw [scan]
    change t.1+pad≤width q pad a ∧ base q a*2^t.1≤r q x ∧ r q x<base q a*2^(t.1+1)
    exact ⟨by omega,(grid_read q pad a _ (by omega)).symm.le.trans below,next.trans_eq (grid_read q pad a _ (by omega))⟩

def scaled (j : Nat) :=
  let grid := grids q pad
  let names := (parts q).2.owner
  let rank := positions q pad
  let values := q.radius
  Vector.ofFn (fun x => if 0<values.get x then ((grid.get (names.get x))[(rank.get x).1+j]?).getD 0 else 0)

theorem scale (hp : 0<q.exponent) (x : Fin n) {j : Nat} (ok : j≤pad) :
    (scaled q pad j).get x=2^j*(scaled q pad 0).get x := by
  have atS (i : Nat) : (scaled q pad i).get x=(if 0<r q x then
    (((grids q pad).get (block q x))[((positions q pad).get x).1+i]?).getD 0 else 0) := Vector.getElem_ofFn _
  rw [atS,atS]
  by_cases pos : 0<r q x
  · rw [ite_eq_left pos,ite_eq_left pos,Nat.add_zero]
    have bound := (position_at q pad hp pos).1
    rw [grid_read q pad _ _ (by omega),grid_read q pad _ _ (by omega),pow_add]; ring
  · rw [ite_eq_right pos,ite_eq_right pos,mul_zero]

theorem rounded (hp : 0<q.exponent) (x : Fin n) (pos : 0<r q x) :
    0<(scaled q pad 0).get x ∧ (scaled q pad 0).get x≤r q x ∧ r q x<2*(scaled q pad 0).get x := by
  obtain ⟨fit,lo,hi⟩ := position_at q pad hp pos
  have read : (scaled q pad 0).get x=(if 0<r q x then
    (((grids q pad).get (block q x))[((positions q pad).get x).1+0]?).getD 0 else 0) := Vector.getElem_ofFn _
  rw [read,ite_eq_left pos,Nat.add_zero,grid_read q pad _ _ (by omega)]
  have positive := base_pos q (block q x)
  exact ⟨mul_pos positive (by positivity),lo,hi.trans_eq (by rw [pow_succ]; ring)⟩

theorem additions : (∑ a : Block q,width q pad a)=(2*n)*q.exponent+(positives q).card*pad := by
  simp only [width,Finset.sum_add_distrib,NativeNearTables.additions]
  rw [←Finset.sum_filter]
  simp [positives]

end UndirectedSSSP.NativePaddedGrids
