import NativePassivePackets

/-! Split each rear roster into virtual tickets and actual callbacks.
The group API also accepts a nonpositive nominal unit, outside the positive
execution interface, by using one as its internal positive cap. -/
noncomputable section
namespace UndirectedSSSP.NativePassiveGroups
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Group)
open MarkTree (Site)
open OrderedCuts (rank)
open ProxyCalendar.ObservedForest (barrier)

def unit (ν : ℝ) := if 0<ν then ν else 1

theorem unit_pos (ν : ℝ) : 0<unit ν := by unfold unit; split <;> positivity

abbrev bank (ν w : ℝ) {old : ClockTree} (virt : Site old → Bool) (xs : List (Site old)) : Group old w :=
  NativePassivePackets.group (unit ν) w (unit_pos ν) (fun x => !virt x)
    (xs.filter virt) (xs.filter fun x => !virt x)

private theorem listed {old : ClockTree} (virt : Site old → Bool) (xs : List (Site old))
    {x : Site old} (mem : x∈xs) :
    NativePassivePackets.members (fun x => !virt x) (xs.filter virt) (xs.filter fun x => !virt x) x := by
  cases h : virt x <;> simp [NativePassivePackets.members,h,mem]

theorem separate (ν w : ℝ) {old : ClockTree} (virt : Site old → Bool) (xs : List (Site old))
    {x y : Site old} (inX : x∈xs) (inY : y∈xs) (eq : (bank ν w virt xs).slot x=(bank ν w virt xs).slot y) : x=y :=
  NativePassivePackets.distinct _ _ _ _ _ _ (listed virt xs inX) (listed virt xs inY) eq

theorem size (ν w : ℝ) {old : ClockTree} (virt : Site old → Bool) (xs : List (Site old)) :
    rank.lpack (bank ν w virt xs).tree≤2+2*xs.length := by
  have count : (xs.filter virt).length+(xs.filter fun x => !virt x).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases hx : virt x <;> simp [hx] at * <;> omega
  exact count ▸ NativePassivePackets.population (unit ν) w (unit_pos ν) (fun x => !virt x)
    (xs.filter virt) (xs.filter fun x => !virt x)

theorem micro {ν : ℝ} (hn : 0<ν) (w : ℝ) {old : ClockTree} (virt : Site old → Bool) (xs : List (Site old))
    {x y : Site old} (hx : virt x=true) (hy : virt y=true) :
    barrier ((bank ν w virt xs).slot x) ((bank ν w virt xs).slot y) ≤ ν := by
  have bound := NativePassivePackets.backwards (unit ν) w (unit_pos ν) (fun x => !virt x)
    (xs.filter virt) (xs.filter fun x => !virt x) x y (by simp [hx]) (by simp [hy])
  exact bound.trans (by simp [unit,hn])

theorem before_real (ν w : ℝ) {old : ClockTree} (virt : Site old → Bool) (xs : List (Site old))
    {x y : Site old} (hx : virt x=true) (hy : virt y=false) :
    barrier ((bank ν w virt xs).slot x) ((bank ν w virt xs).slot y)=0 :=
  NativePassivePackets.real_after _ _ _ _ _ _ x y (by simp [hx]) (by simp [hy])

theorem virtual_rank (ν w : ℝ) {old : ClockTree} (virt : Site old → Bool) (xs : List (Site old))
    {x : Site old} (mem : x∈xs) (hx : virt x=true) :
    rank ((bank ν w virt xs).slot x)=((xs.filter virt).map rank).idxOf (rank x) := by
  simp only [bank,NativePassivePackets.group,hx,Bool.not_true,Bool.false_eq_true,ite_false,rank]
  exact NativePassivePackets.slot_rank _ _ (List.mem_filter.mpr ⟨mem,hx⟩)

end UndirectedSSSP.NativePassiveGroups
