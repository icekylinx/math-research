import NativeSoftBodyPortKeys
import NativeSoftBodyFrameRanks

/-! A stable ordinal plus the padded virtual width gives the actual
physical group slot. All uses of the old list search disappear from the
numeric formula, including the rear group that mixes real and virtual tickets. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPassivePorts
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position)
open NativeScopedPlacements (anchor fronts backs lefts rights)
open NativeSoftBodyPortKeys (group select rear)
open NativePassiveFrames (assemble)
open NativeSoftBodyFrameRanks (port)
open AffordablePlacement (span)
open OrderedCuts (rank)
open MarkTree (Site)

def banked : {t : ClockTree} → Position t → Bool
  | .vertex _,_ => false
  | .join ..,.first _ | .join ..,.last _ => true
  | _,.left p | _,.right p => banked p

def value (banked real : Bool) (prior virtuals : Nat) : Nat :=
  if banked then (if real then 2^NativeFiberRefinement.depth virtuals else 0)+prior else 0

def numbered (virt : Site t→Bool) (pre all : List (Position t)) (p : Position t) : Nat :=
  let key := group virt p
  value (banked p) key.2 (select virt key pre).length (select virt (p.tick,false) all).length

private theorem ordinal {t : ClockTree} (pre tail : List (Site t)) (x : Site t) (fresh : x∉pre) :
    ((pre++x::tail).map rank).idxOf (rank x)=pre.length := by
  have no : rank x∉pre.map rank := fun h => by
    obtain ⟨y,present,same⟩ := List.mem_map.mp h
    exact fresh ((NativeFiberJobs.rank_injective _ same) ▸ present)
  simp [List.idxOf_append,no]

private theorem projection {t u : ClockTree} (f : Position t→Option (Position u)) (up : Site u→Site t)
    (agree : ∀ q r,f q=some r→anchor q=up (anchor r)) (xs : List (Position t)) (p : Position u)
    (miss : up (anchor p)∉xs.map anchor) : anchor p∉(xs.filterMap f).map anchor := by
  intro past
  obtain ⟨r,inside,eq⟩ := List.mem_map.mp past
  obtain ⟨q,mem,atR⟩ := List.mem_filterMap.mp inside
  exact miss (List.mem_map.mpr ⟨q,mem,(agree _ _ atR).trans (congrArg up eq)⟩)

private theorem retained {t : ClockTree} (f : Position t→Option (Site t))
    (agree : ∀q x,f q=some x→anchor q=x) (xs : List (Position t)) (x : Site t)
    (miss : x∉xs.map anchor) : x∉xs.filterMap f := by
  intro present
  obtain ⟨q,mem,hit⟩ := List.mem_filterMap.mp present
  exact miss (List.mem_map.mpr ⟨q,mem,agree _ _ hit⟩)

theorem actual (ν : ℝ) (t : ClockTree) (virt : Site t→Bool) (pre tail : List (Position t)) (p : Position t)
    (fresh : anchor p∉pre.map anchor) :
    port (assemble ν t virt (pre++p::tail)) p=numbered virt pre (pre++p::tail) p := by
  induction t with
  | vertex m => cases p <;> rfl
  | join l w r il ir =>
    cases p with
    | first x =>
      have miss := retained fronts (fun q y eq => by cases q <;> simp_all [fronts,anchor]) pre x fresh
      let h := NativeExtremeGroups.group_rank (.join l w r) w ((pre++.first x::tail).filterMap fronts) x
        (List.mem_filterMap.mpr ⟨.first x,List.mem_append_right _ List.mem_cons_self,rfl⟩)
      change rank ((NativeExtremeGroups.group _ w _).slot x)=_
      rw [h]
      simp only [List.filterMap_append,List.filterMap_cons,fronts,ordinal _ _ x miss,numbered,group,rear,
        Position.tick,banked,value,Bool.false_and,ite_true,Bool.false_eq_true,ite_false,Nat.zero_add,
        NativeSoftBodyPortKeys.first,List.length_map]
    | last x =>
      let all := pre++.last x::tail
      let xs := all.filterMap backs
      have miss := retained backs (fun q y eq => by cases q <;> simp_all [backs,anchor]) pre x fresh
      have member : x∈xs := List.mem_filterMap.mpr ⟨.last x,List.mem_append_right _ List.mem_cons_self,rfl⟩
      change rank ((NativePassiveGroups.bank ν w virt xs).slot x)=numbered virt pre all (.last x)
      cases vx : virt x with
      | true =>
        rw [NativePassiveGroups.virtual_rank ν w virt xs member vx]
        have miss' : x∉(pre.filterMap backs).filter virt := fun h => miss (List.mem_filter.mp h).1
        simp only [xs,all,List.filterMap_append,List.filterMap_cons,backs,List.filter_append,List.filter_cons,
          vx,ite_true,ordinal _ _ x miss',numbered,group,Position.tick,rear,anchor,Bool.not_true,Bool.true_and,
          NativeSoftBodyPortKeys.last,List.length_map,banked,value,Bool.false_eq_true,ite_false,
          Bool.not_eq_false',Nat.zero_add]
        simp
      | false =>
        let actual := fun y : Site (.join l w r) => !virt y
        have chosen : x∈xs.filter actual := List.mem_filter.mpr ⟨member,by simp [actual,vx]⟩
        have miss' : x∉(pre.filterMap backs).filter actual := fun h => miss (List.mem_filter.mp h).1
        have aeq : actual x=true := by simp [actual,vx]
        have out : rank (NativePassivePackets.slot w (xs.filter actual) x)=((pre.filterMap backs).filter actual).length := by
          rw [NativePassivePackets.slot_rank w _ chosen]
          simp only [NativePassivePackets.keys,xs,all,List.filterMap_append,List.filterMap_cons,backs,
            List.filter_append,List.filter_cons,aeq,ite_true,ordinal _ _ x miss']
        change rank (if !virt x then MarkTree.Site.right (NativePassivePackets.slot w (xs.filter actual) x)
          else MarkTree.Site.left (NativePassivePackets.slot (min (NativePassiveGroups.unit ν) w) (xs.filter virt) x))=_
        simp only [vx,Bool.not_false,ite_true,rank,NativePassivePackets.block,NativeFiberRefinement.leaves,
          NativePassivePackets.keys,List.length_map,numbered,group,Position.tick,rear,anchor,Bool.true_and,
          banked,value,NativeSoftBodyPortKeys.last,ite_true,List.length_map]
        simp [all,xs,actual]
        refine out.trans ?_
        congr 2
    | left p =>
      have miss := projection lefts Site.left (fun q y eq => by cases q <;> simp_all [lefts,anchor]) pre p fresh
      change port (assemble ν l _ ((pre++p.left::tail).filterMap lefts)) p=_
      simp only [List.filterMap_append,List.filterMap_cons,lefts]
      rw [il _ _ _ p miss]
      simp only [numbered,group,banked,rear,anchor,NativeSoftBodyPortKeys.left,List.length_map,
        List.filterMap_append,List.filterMap_cons,lefts]
    | right p =>
      have miss := projection rights Site.right (fun q y eq => by cases q <;> simp_all [rights,anchor]) pre p fresh
      change port (assemble ν r _ ((pre++p.right::tail).filterMap rights)) p=_
      simp only [List.filterMap_append,List.filterMap_cons,rights]
      rw [ir _ _ _ p miss]
      simp only [numbered,group,banked,rear,anchor,NativeSoftBodyPortKeys.right,List.length_map,
        List.filterMap_append,List.filterMap_cons,rights]

end UndirectedSSSP.NativeSoftBodyPassivePorts
