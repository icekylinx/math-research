import NativePassiveGroups

/-! Physical assembly of the second adjustment with a distinct virtual bank
at each rear extremum. The classification follows the original global anchor
when a request descends into a child. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativePassiveFrames
open NativePhysicalExtremes (Position site)
open NativeRegularExtremes (Frame)
open NativeExtremeGroups (group group_size group_unique)
open NativeCappedForest (ClockTree)
open MarkTree (Site)
open OrderedCuts (rank)
open NativeScopedPlacements (anchor fronts backs lefts rights partition)

def assemble (ν : ℝ) : (t : ClockTree) → (Site t → Bool) → List (Position t) → Frame t
  | .vertex m,_,_ => .leaf m
  | .join l w r,virt,xs =>
    .fork w (group _ w (xs.filterMap fronts)) (NativePassiveGroups.bank ν w virt (xs.filterMap backs))
      (assemble ν l (fun x => virt (.left x)) (xs.filterMap lefts))
      (assemble ν r (fun x => virt (.right x)) (xs.filterMap rights))

theorem population (ν : ℝ) (t : ClockTree) (virt : Site t → Bool) (xs : List (Position t)) :
    rank.lpack (assemble ν t virt xs).tree + 3 ≤ 4*rank.lpack t+2*xs.length := by
  induction t with
  | vertex m => change 1+3≤4*1+2*xs.length; omega
  | join l w r il ir =>
    have left := il (fun x => virt (.left x)) (xs.filterMap lefts)
    have right := ir (fun x => virt (.right x)) (xs.filterMap rights)
    have first := group_size _ w (xs.filterMap fronts)
    have last := NativePassiveGroups.size ν w virt (xs.filterMap backs)
    have all := partition xs
    change rank.lpack (group _ w (xs.filterMap fronts)).tree+
      (rank.lpack (assemble ν l (fun x => virt (.left x)) (xs.filterMap lefts)).tree+
      rank.lpack (assemble ν r (fun x => virt (.right x)) (xs.filterMap rights)).tree+
      rank.lpack (NativePassiveGroups.bank ν w virt (xs.filterMap backs)).tree)+3≤4*(rank.lpack l+rank.lpack r)+2*xs.length
    omega

theorem separate (ν : ℝ) (t : ClockTree) (virt : Site t → Bool) (xs : List (Position t)) {p q : Position t}
    (hp : p∈xs) (hq : q∈xs) (same : site (assemble ν t virt xs) p=site (assemble ν t virt xs) q) : anchor p=anchor q := by
  induction t with
  | vertex m => cases p <;> cases q <;> first | rfl | (rename_i x; cases x; rfl) | (rename_i x y; cases x; cases y; rfl)
  | join l w r il ir =>
    cases p with
    | first x =>
      cases q with
      | first y =>
        exact group_unique _ w (xs.filterMap fronts)
          (List.mem_filterMap.mpr ⟨.first x,hp,rfl⟩) (List.mem_filterMap.mpr ⟨.first y,hq,rfl⟩) (Site.left.inj same)
      | last _ | left _ | right _ => exact nomatch same
    | last x =>
      cases q with
      | first _ => exact nomatch same
      | last y =>
        exact NativePassiveGroups.separate ν w virt (xs.filterMap backs)
          (List.mem_filterMap.mpr ⟨.last x,hp,rfl⟩) (List.mem_filterMap.mpr ⟨.last y,hq,rfl⟩) (Site.right.inj (Site.right.inj same))
      | left _ | right _ => exact nomatch Site.right.inj same
    | left p =>
      cases q with
      | first _ => exact nomatch same
      | last _ => exact nomatch Site.right.inj same
      | right _ => exact nomatch Site.left.inj (Site.right.inj same)
      | left q =>
        exact congrArg Site.left (il (fun x => virt (.left x)) (xs.filterMap lefts) (List.mem_filterMap.mpr ⟨.left p,hp,rfl⟩)
          (List.mem_filterMap.mpr ⟨.left q,hq,rfl⟩) (Site.left.inj (Site.left.inj (Site.right.inj same))))
    | right p =>
      cases q with
      | first _ => exact nomatch same
      | last _ => exact nomatch Site.right.inj same
      | left _ => exact nomatch Site.left.inj (Site.right.inj same)
      | right q =>
        exact congrArg Site.right (ir (fun x => virt (.right x)) (xs.filterMap rights) (List.mem_filterMap.mpr ⟨.right p,hp,rfl⟩)
          (List.mem_filterMap.mpr ⟨.right q,hq,rfl⟩) (Site.right.inj (Site.left.inj (Site.right.inj same))))

end UndirectedSSSP.NativePassiveFrames
