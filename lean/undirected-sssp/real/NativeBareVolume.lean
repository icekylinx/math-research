import NativeBareBranches
import NativeDeletionVolume

/-! Each root-deleted branch of the actual fine bare tree injects into a
single postorder group of the original reference tree. The length and
bottleneck computed at every reachable fine site therefore differ by at
most the original polylogarithmic branch cap. -/
noncomputable section
namespace UndirectedSSSP.NativeBareVolume

open scoped NNReal
open ReferenceDetours (Host)
open NativeBareBranches (Together Edge)
open ReferenceFineMetrics (Trail)
open OriginalOutput (IsDistance)
open Bottleneck (Path)
variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {included : ∀ v,OriginalMarks.selected p v=true → g.stage.hard.get v=true}
variable (out : ReferencePivots.Result g included) (eta : ℝ≥0) (positive : ∀ i,0<(es i).cost) (limit : Nat) (nonzero : 0<limit)
set_option quotPrecheck false
local notation "F" => ReferenceFineScales.fine out eta positive limit nonzero
local notation "Q" => (ReferenceFinePhysical.index out eta positive limit nonzero).size
local notation "src" => (F).host 0
local notation "branchEdge" => Edge out eta positive limit nonzero
local notation "cap" => ReferencePivots.cap n
local notation "phys" => HostReference.site out.reference.index
local notation "seeds" => NativeBareMetrics.seeds out eta positive limit nonzero
local notation "kept" => NativeBareCorridors.handles out eta positive limit nonzero

theorem bounded (base : Fin Q) (xs : List (Fin Q)) (nd : xs.Nodup)
    (paths : ∀x∈xs,Path branchEdge base x) : xs.length<cap := by
  classical
  have strict : 1<cap := by
    have two : 2≤Accounting.bits (n+2) := LocalCosts.bits_mono (show 2≤n+2 by omega)
    exact one_lt_pow₀ (by omega) (by decide)
  by_cases named : ∃ a : Host out,a.succ=(F).mark base ∧ ReferenceCorridors.pivotBits out a=false
  · obtain ⟨a,rep,free⟩ := named
    obtain ⟨group,bound,inside⟩ := PostorderMarks.component out.selection.marked
      (ReferenceOwnerDepth.deleted_small out positive) (NativeDeletionVolume.unique out) (fun _ => True)
      (phys a) (NativeDeletionVolume.present out a) (NativeDeletionVolume.clear out free)
    have located (x : Fin Q) (mem : x∈xs) : ∃b : Host out,b.succ=(F).mark x ∧ phys b∈group := by
      rcases NativeBareBranches.connected out eta positive limit nonzero (paths x mem) with eq | ⟨c,b,u,v,_,_,route⟩
      · exact ⟨a,rep.trans eq,inside _ .refl⟩
      · obtain rfl := Fin.succ_injective _ (rep.trans u.symm)
        exact ⟨b,v,inside _ (NativeDeletionVolume.reach out route)⟩
    let owner (x : ↥xs.toFinset) := (located x (List.mem_toFinset.mp x.property)).choose
    have namedAt (x : ↥xs.toFinset) : (owner x).succ=(F).mark x := (located x (List.mem_toFinset.mp x.property)).choose_spec.1
    let loc (x : ↥xs.toFinset) : ↥group.toFinset :=
      ⟨phys (owner x),List.mem_toFinset.mpr (located x (List.mem_toFinset.mp x.property)).choose_spec.2⟩
    have injection : Function.Injective loc := by
      intro i j same
      apply Subtype.ext
      apply NativeBareBranches.mark_injective out eta positive limit nonzero
      rw [←namedAt i,←namedAt j]
      exact congrArg Fin.succ (out.reference.index.unique (congrArg Subtype.val same))
    have count : xs.length≤group.toFinset.card := by
      simpa only [Fintype.card_coe,List.toFinset_card_of_nodup nd] using Fintype.card_le_of_injective loc injection
    exact lt_of_le_of_lt (count.trans (List.toFinset_card_le group)) bound
  · have incl : xs.toFinset⊆{base} := by
      intro x h
      rcases NativeBareBranches.connected out eta positive limit nonzero (paths x (List.mem_toFinset.mp h)) with eq | ⟨a,_,r,_,f,_,_⟩
      · exact Finset.mem_singleton.mpr (NativeBareBranches.mark_injective out eta positive limit nonzero eq.symm)
      · exact False.elim (named ⟨a,r,f⟩)
    have le := Finset.card_le_card incl
    simp only [List.toFinset_card_of_nodup nd,Finset.card_singleton] at le
    exact lt_of_le_of_lt le strict

private theorem branches {r vs ds} (t : Trail (F).bare kept seeds r vs ds) :
    ∃xs : List (Fin Q), vs=xs++[r.item.host] ∧
      ∀x∈xs,x≠src ∧ Path branchEdge r.item.record.site x := by
  have start : seeds src=true := by simp [NativeBareMetrics.seeds]
  induction t with
  | root => exact ⟨[],rfl,by simp⟩
  | @step prev verts edges x i old row keep free ih =>
    obtain ⟨xs,listed,paths⟩ := ih
    have nx : x≠src := fun eq => Bool.noConfusion (free.symm.trans (eq ▸ start))
    refine ⟨x::xs,congrArg (x::·) listed,?_⟩
    intro v here
    rcases List.mem_cons.mp here with rfl|prior
    · exact ⟨nx,.nil _⟩
    · obtain ⟨rest,head⟩ := old.head
      have prevMem : prev.item.record.site∈xs := by
        cases xs with
        | nil => contradiction
        | cons a rest =>
          have eq := (List.cons.inj (listed.symm.trans head)).1
          exact eq ▸ List.mem_cons_self
      exact ⟨(paths v prior).1,.cons ⟨nx,(paths _ prevMem).1,i,keep,row.reverse⟩ (paths v prior).2⟩

theorem depth {x : Fin Q} {r} (emitted : (NativeBareMetrics.table out eta positive limit nonzero).get x=some r) :
    r.item.record.depth<cap := by
  rw [NativeBareMetrics.table_eq] at emitted
  obtain ⟨_,_,vs,ds,t,distinct⟩ := ReferenceFineMetrics.table_read emitted
  obtain ⟨xs,listed,paths⟩ := branches out eta positive limit nonzero t
  have nd : xs.Nodup := (List.nodup_append.mp (listed ▸ distinct)).1
  have bound := bounded out eta positive limit nonzero r.item.record.site xs nd (fun v mem => (paths v mem).2)
  have count := t.depth.2
  rw [listed,List.length_append,List.length_singleton] at count
  omega

theorem scales {x : Fin Q} {r} (emitted : (NativeBareMetrics.table out eta positive limit nonzero).get x=some r)
    {d : ℝ≥0} (best : IsDistance (OriginalSSSP.Graph (F).bare) src x d) :
    r.item.host=src ∧ r.radius≤d ∧ d≤r.length ∧ r.length≤(cap:ℝ≥0)*r.radius := by
  obtain ⟨host,lo,hi,span⟩ := NativeBareMetrics.bounds out eta positive limit nonzero emitted best
  have maxDepth : (r.item.record.depth:ℝ≥0)≤(cap:ℝ≥0) := by exact_mod_cast (depth out eta positive limit nonzero emitted).le
  exact ⟨host,lo,hi,span.trans (mul_le_mul_of_nonneg_right maxDepth zero_le)⟩

end UndirectedSSSP.NativeBareVolume
