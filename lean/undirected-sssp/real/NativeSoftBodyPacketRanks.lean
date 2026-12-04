import NativeSoftBodyPassivePorts

/-! Within one physical packet, filtering the input roster and reading
the resulting physical ranks gives consecutive occupied ports in that
same order. The virtual padding preceding a real rear packet changes
only its starting rank. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPacketRanks
open NativeCappedForest (ClockTree)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (anchor)
open NativeSoftBodyPortKeys (group select)
open NativeSoftBodyPassivePorts (numbered value banked)
open NativePassiveFrames (assemble)
open MarkTree (Site)
open OrderedCuts (rank)

private theorem enumerate (xs : List A) (keep : A→Bool) (f : A→Nat) (base : Nat)
    (atRow : ∀pre x tail,xs=pre++x::tail → keep x=true → f x=base+(pre.filter keep).length) :
    (xs.filter keep).map f=List.range' base (xs.filter keep).length := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    have tail (pre y back) (eq : xs=pre++y::back) (yes : keep y=true) :=
      atRow (x::pre) y back (congrArg (List.cons x) eq) yes
    cases first : keep x with
    | false =>
      simp only [List.filter_cons,first,Bool.false_eq_true,ite_false]
      exact ih base (fun pre y back eq yes => by simpa [first] using tail pre y back eq yes)
    | true =>
      have now := atRow [] x xs rfl first
      have rest := ih (base+1) (fun pre y back eq yes => by
        simpa [first,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail pre y back eq yes)
      simp [first,rest,List.range',now]

def start (ν : ℝ) (t : ClockTree) (virt : Site t→Bool) (xs : List (Position t)) (key : Nat×Bool) :=
  let table := NativeSoftBodyFrameRanks.table (assemble ν t virt xs)
  NativeSoftBodyFrameRanks.lookup table key.1
    (if key.2 then 2^NativeFiberRefinement.depth (select virt (key.1,false) xs).length else 0)

theorem actual (ν : ℝ) (t : ClockTree) (virt : Site t→Bool) (xs : List (Position t)) (key : Nat×Bool)
    (known : (xs.map anchor).Nodup) (occupied : ∀p∈select virt key xs,banked p=true) :
    let positions := select virt key xs
    let ranks := positions.map (fun p => rank (site (assemble ν t virt xs) p))
    ranks=List.range' (start ν t virt xs key) positions.length := by
  intro positions ranks
  apply enumerate xs (fun p => decide (group virt p=key)) _ _
  intro pre p tail eq keep
  change decide (group virt p=key)=true at keep
  have same := of_decide_eq_true keep
  have tick : p.tick=key.1 := congrArg Prod.fst same
  have active := occupied p (List.mem_filter.mpr ⟨eq ▸ List.mem_append_right _ List.mem_cons_self,keep⟩)
  rw [eq] at known ⊢
  have fresh : anchor p∉pre.map anchor := by
    rw [List.map_append,List.map_cons,List.nodup_append] at known
    exact fun h => known.2.2 _ h _ List.mem_cons_self rfl
  rw [←NativeSoftBodyFrameRanks.actual,NativeSoftBodyPassivePorts.actual ν t virt pre tail p fresh]
  simp only [start,NativeSoftBodyFrameRanks.lookup,numbered,value,active,ite_true,same,tick,select,Nat.add_assoc]

end UndirectedSSSP.NativeSoftBodyPacketRanks
