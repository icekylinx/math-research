import NativeAssignedRegularRanks

/-! The first placement's stable per-tick scatter gives every occupied
port its exact absolute physical leaf rank. At a singleton leaf its sole
old anchor has ordinal zero. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularOrdinals
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (assemble anchor fronts backs lefts rights)
open NativeAssignedRegularBuild (count first_count last_count left_count right_count Input)
open NativeSoftBodyFrameRanks (port lookup)
open NativeSoftBodyPortOrdinals (build localCount)
open MarkTree (Site)
open OrderedCuts (rank)

private theorem idx {t : ClockTree} (xs ys : List (Site t)) (x : Site t) (fresh : x∉xs) :
    ((xs++x::ys).map rank).idxOf (rank x)=xs.length := by
  have no : rank x∉xs.map rank := by
    rintro h
    obtain ⟨y,mem,same⟩ := List.mem_map.mp h
    exact fresh ((NativeFiberJobs.rank_injective _ same) ▸ mem)
  simp [List.idxOf_append,no]

private theorem project {α β γ δ : Type} (take : α→Option β) (source : α→γ) (name : β→δ) (up : δ→γ)
    (law : ∀x y,take x=some y→source x=up (name y)) (xs : List α) (k : δ) (miss : up k∉xs.map source) :
    k∉(xs.filterMap take).map name := by
  intro present
  obtain ⟨v,kept,eq⟩ := List.mem_map.mp present
  obtain ⟨u,old,hit⟩ := List.mem_filterMap.mp kept
  exact miss (List.mem_map.mpr ⟨u,old,(law _ _ hit).trans (congrArg up eq)⟩)

theorem ordinal (t : ClockTree) (pre tail : List (Position t)) (p : Position t) (fresh : anchor p∉pre.map anchor) :
    port (assemble t (pre++p::tail)) p=count pre p.tick := by
  induction t with
  | vertex m =>
    have allSame (a b : Position (.vertex m)) : anchor a=anchor b := by cases anchor a;cases anchor b;rfl
    cases pre with
    | nil => rfl
    | cons x xs => exact False.elim (fresh (List.mem_map.mpr ⟨x,List.mem_cons_self,allSame x p⟩))
  | join l w r il ir =>
    cases p with
    | first x =>
      have miss := project fronts anchor id id (fun a b eq => by cases a <;> simp_all [fronts,anchor]) pre x fresh
      have m := NativeExtremeGroups.group_rank (.join l w r) w ((pre++.first x::tail).filterMap fronts) x
        (List.mem_filterMap.mpr ⟨.first x,List.mem_append_right _ List.mem_cons_self,rfl⟩)
      change rank ((NativeExtremeGroups.group _ w _).slot x)=count pre 0
      rw [m,first_count]
      simp only [List.filterMap_append,List.filterMap_cons,fronts]
      exact idx _ _ _ (by simpa using miss)
    | last x =>
      have miss := project backs anchor id id (fun a b eq => by cases a <;> simp_all [backs,anchor]) pre x fresh
      have m := NativeExtremeGroups.group_rank (.join l w r) w ((pre++.last x::tail).filterMap backs) x
        (List.mem_filterMap.mpr ⟨.last x,List.mem_append_right _ List.mem_cons_self,rfl⟩)
      change rank ((NativeExtremeGroups.group _ w _).slot x)=count pre (AffordablePlacement.span (.join l w r))
      rw [m,last_count]
      simp only [List.filterMap_append,List.filterMap_cons,backs]
      exact idx _ _ _ (by simpa using miss)
    | left p =>
      have miss := project lefts anchor anchor Site.left (fun a b eq => by cases a <;> simp_all [lefts,anchor]) pre (anchor p) fresh
      change port (assemble l ((pre++p.left::tail).filterMap lefts)) p=count pre (p.tick+1)
      rw [left_count pre p.tick p.fits]
      simp only [List.filterMap_append,List.filterMap_cons,lefts]
      exact il _ _ p miss
    | right p =>
      have miss := project rights anchor anchor Site.right (fun a b eq => by cases a <;> simp_all [rights,anchor]) pre (anchor p) fresh
      change port (assemble r ((pre++p.right::tail).filterMap rights)) p=count pre (p.tick+AffordablePlacement.span l+2)
      rw [right_count pre p.tick p.fits]
      simp only [List.filterMap_append,List.filterMap_cons,rights]
      exact ir _ _ p miss

def reference {t : ClockTree} (p : Position t) : Input t :=
  ⟨⟨rank (anchor p),OrderedCuts.rank_lt _⟩,⟨p.tick,Nat.lt_succ_of_le p.fits⟩⟩

def read {t : ClockTree} (starts : Array Nat) (state : NativeSoftBodyPortOrdinals.State (rank.lpack t) (AffordablePlacement.span t+1))
    (r : Input t) : Nat := lookup starts r.2.val ((state.slots.get r.1).getD 0)

theorem actual {t : ClockTree} (pre tail : List (Position t)) (p : Position t) (fresh : anchor p∉pre.map anchor)
    (rows : List (Input t)) (same : rows=(pre++p::tail).map reference) :
    read (NativeAssignedRegularRanks.starts t rows) (build rows) (reference p)=rank (site (assemble t (pre++p::tail)) p) := by
  subst rows
  let xs := pre++p::tail
  let r := reference p
  have miss : r.1∉(pre.map reference).map Prod.fst := by
    intro h
    obtain ⟨a,kept,eq⟩ := List.mem_map.mp (by simpa only [List.map_map,Function.comp_def] using h :
      r.1∈pre.map (fun a => (reference a).1))
    exact fresh (List.mem_map.mpr ⟨a,kept,NativeFiberJobs.rank_injective _ (congrArg Fin.val eq)⟩)
  have value := NativeSoftBodyPortOrdinals.actual (pre.map reference) (tail.map reference) r miss
  have eq : xs.map reference=pre.map reference++r::tail.map reference := by simp only [xs,r,List.map_append,List.map_cons]
  have counts := NativeAssignedRegularBuild.count_agrees t (pre.map reference) pre
    (by simp only [List.map_map,Function.comp_def,reference]) r.2
  change read (NativeAssignedRegularRanks.starts t (xs.map reference)) (build (xs.map reference)) r=_
  rw [read,NativeAssignedRegularRanks.exact_starts t (xs.map reference) xs (by simp only [List.map_map,Function.comp_def,reference]),
    eq,value,Option.getD_some,counts]
  change lookup _ p.tick (count pre p.tick)=_
  rw [←ordinal t pre tail p fresh]
  exact NativeSoftBodyFrameRanks.actual _ _

end UndirectedSSSP.NativeAssignedRegularOrdinals
