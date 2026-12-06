import NativeSplitCut

/-! Reassign the active dyadic pieces of one new interval to its handle
and obtain the winner from their saved minima. This visits the short list
of pieces once and never scans the leaves of an unchanged piece. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitIntervals

open NativeSplitPieces (Piece)
open NativeSplitRegisters (State put Price)
open NativeSplitPaint (first)

structure Fold (n : Nat) where
  owner : Vector (Fin n) n
  winner : Fin n
  probes : Nat

def fold (value : Vector Price n) (wins : Vector (Fin n) n) (group : Fin n) (pieces : List Piece)
    (bounded : ∀p∈pieces,p.stop≤n) (owner : Vector (Fin n) n) (best : Fin n) : Fold n :=
  match pieces with
  | [] => ⟨owner,best,0⟩
  | p::rest =>
    let tag := first p (bounded p List.mem_cons_self)
    let candidate := wins.get tag
    let choose := if value.get candidate≤value.get best then candidate else best
    let tail := fold value wins group rest (fun q h => bounded q (List.mem_cons_of_mem _ h)) (put owner tag group) choose
    {tail with probes:=tail.probes+1}

theorem folded (v : Vector Price n) (wins : Vector (Fin n) n) (g : Fin n) (pieces : List Piece)
    (bounded : ∀p∈pieces,p.stop≤n) (owner : Vector (Fin n) n) (best : Fin n) :
    let out := fold v wins g pieces bounded owner best
    out.probes=pieces.length ∧
      (out.winner=best ∨ ∃p,∃m : p∈pieces,out.winner=wins.get (first p (bounded p m))) ∧
      v.get out.winner≤v.get best ∧
      (∀p,∀m : p∈pieces,v.get out.winner≤v.get (wins.get (first p (bounded p m)))) ∧
      (∀p,∀m : p∈pieces,out.owner.get (first p (bounded p m))=g) ∧
      (∀x : Fin n,(∀p∈pieces,p.start≠x.val) → out.owner.get x=owner.get x) := by
  induction pieces generalizing owner best with
  | nil => exact ⟨rfl,.inl rfl,le_rfl,by simp,by simp,fun _ _ => rfl⟩
  | cons p rest ih =>
    let tag := first p (bounded p List.mem_cons_self)
    let candidate := wins.get tag
    let choose := if v.get candidate≤v.get best then candidate else best
    let later := fun q h => bounded q (List.mem_cons_of_mem p h)
    let tail := fold v wins g rest later (put owner tag g) choose
    obtain ⟨count,have_,seed,minimum,present,away⟩ := ih later (put owner tag g) choose
    have values : v.get choose≤v.get candidate ∧ v.get choose≤v.get best := by
      unfold choose;split
      · exact ⟨le_rfl,by assumption⟩
      · exact ⟨le_of_not_ge (by assumption),le_rfl⟩
    refine ⟨by change tail.probes+1=rest.length+1;rw [show tail.probes=rest.length from count],
      ?_,seed.trans values.2,?_,?_,?_⟩
    · change tail.winner=best ∨ ∃q,∃m : q∈p::rest,tail.winner=wins.get (first q (bounded q m))
      rcases have_ with same|⟨q,m,read⟩
      · rw [show tail.winner=choose from same]
        unfold choose
        split
        · exact .inr ⟨p,List.mem_cons_self,rfl⟩
        · exact .inl rfl
      · exact .inr ⟨q,List.mem_cons_of_mem p m,read⟩
    · intro q mem
      rcases List.mem_cons.mp mem with eq|old
      · subst q;exact seed.trans values.1
      · exact minimum q old
    · intro q mem
      rcases List.mem_cons.mp mem with eq|old
      · subst q
        by_cases again : ∃j∈rest,j.start=tag.val
        · obtain ⟨j,hj,at_⟩ := again
          have eq : first j (later j hj)=tag := Fin.ext at_
          change tail.owner.get tag=g
          rw [←eq]
          exact present j hj
        · have left : ∀j∈rest,j.start≠tag.val := fun j hj eq => again ⟨j,hj,eq⟩
          exact (away tag left).trans (by simp)
      · exact present q old
    · intro x none
      have after := away x (fun q m => none q (List.mem_cons_of_mem _ m))
      have different : tag≠x := fun eq => none p List.mem_cons_self (congrArg Fin.val eq)
      exact after.trans (by simp [different])

def label (s : State n) (group : Fin n) (pieces : List Piece) (bounded : ∀p∈pieces,p.stop≤n) : State n × Nat :=
  let run := fold s.price s.pieceMin group pieces bounded s.interval group
  ({s with interval:=run.owner,intervalMin:=put s.intervalMin group run.winner},run.probes)

theorem measured (s : State n) (group : Fin n) (pieces : List Piece) (bounded : ∀p∈pieces,p.stop≤n) :
    let out := label s group pieces bounded
    out.2=pieces.length ∧ out.1.member=s.member ∧ out.1.pieceMin=s.pieceMin ∧ out.1.price=s.price ∧
      s.price.get (out.1.intervalMin.get group)≤s.price.get group ∧
      (∀p,∀m : p∈pieces,s.price.get (out.1.intervalMin.get group)≤s.price.get (s.pieceMin.get (first p (bounded p m)))) ∧
      (∀p,∀m : p∈pieces,out.1.interval.get (first p (bounded p m))=group) := by
  have done := folded s.price s.pieceMin group pieces bounded s.interval group
  have saved : (label s group pieces bounded).1.intervalMin.get group=
      (fold s.price s.pieceMin group pieces bounded s.interval group).winner := by simp [label]
  exact ⟨done.1,rfl,rfl,rfl,saved ▸ done.2.2.1,fun p m => saved ▸ done.2.2.2.1 p m,done.2.2.2.2.1⟩

end UndirectedSSSP.NativeSplitIntervals
