import NativeMemorySparseIndex

/-! Every sparse-array target has exactly the reference physical
position. The theorem includes missing leaves, fixed roles and negative
budgets; the reference virtual view occurs only in the proof. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeMemorySparseReference
open NativeVirtualParents (Times assemble)
open NativeVirtualRosters (nodeRoster lca)
open NativeMemoryIndexedAncestry (label)
open NativeMemorySparseIndex (Cached query)
open NativeVirtualTree (View)
open NativeMemoryTargets (target)
open AffordablePlacement (Container front)
open BarrierOrder (HeightOrdered Before)
open MarkTree (Site)
variable {g : MarkTree.Tree ℝ}
variable (times : Times g) (xs : List (Site g)) (find : Site g→Site g→Container g)
  (reads : ∀x y,find x y=lca x y)
variable (cache : Cached times (nodeRoster find xs)) (order : HeightOrdered g)
variable {v : View g} (built : NativeVirtualTree.build g xs=some v) (ordered : xs.Pairwise Before)

include cache order reads built ordered in
theorem physical (x : Site v.tree) (entry : Nat) (correct : entry=front (Container.leaf (v.site x)))
    (first : Bool) (fee : ℝ) :
    (query times (nodeRoster find xs) cache order (v.site x) entry correct (some first) fee).position=
      (NativeBodyExtremes.lookup v order x fee first (IndexedAffordablePlacement.prepare x)).1 := by
  obtain ⟨i,source⟩ := NativeMemoryVirtualIndex.located times xs find reads built ordered (Container.leaf x)
  rw [NativeMemoryVirtualIndex.leaf] at source
  have found := NativeMemorySparseIndex.present times (nodeRoster find xs) cache (v.site x) entry correct i source
  simp only [query]
  split
  · rename_i absent
    rw [found] at absent
    contradiction
  · rename_i j hit
    have same : j=i := Option.some.inj (hit.symm.trans found)
    subst j
    split
    · exact NativeMemoryIndexedPlacement.physical times order xs find reads built ordered
        cache.data.nodes cache.named cache.data.ancestors cache.indexed x i source fee (by assumption) first
    · rename_i negative
      have highest := IndexedAffordablePlacement.read_highest (IndexedAffordablePlacement.prepare x) (v.ordered order).1 fee
      rw [NativeMemoryVirtualRoster.highest_negative (v.ordered order).1 fee (lt_of_not_ge negative) x] at highest
      unfold NativeBodyExtremes.lookup
      dsimp only
      congr 1
      rw [highest,NativeMemoryVirtualIndex.leaf]

include cache order reads built ordered in
theorem missing (x : Site g) (entry : Nat) (correct : entry=front (Container.leaf x))
    (absent : v.project x=none) :
    (NativeMemoryOrdinalLookup.lookup cache.ordinals entry).1=none := by
  cases read : (NativeMemoryOrdinalLookup.lookup cache.ordinals entry).1 with
  | none => rfl
  | some i =>
    have source := NativeMemorySparseIndex.source times (nodeRoster find xs) cache x entry correct i read
    obtain ⟨c,atC⟩ := NativeMemoryVirtualIndex.recovered times xs find reads built ordered i
    obtain ⟨y,atY⟩ := NativeMemoryVirtualRoster.node_leaf v c x (atC.trans source)
    have present := (v.project_exact x y).mpr atY
    rw [absent] at present
    contradiction

private theorem unseen (x : Site g) (entry : Nat) (correct : entry=front (Container.leaf x))
    (absent : (NativeMemoryOrdinalLookup.lookup cache.ordinals entry).1=none) (first : Bool) (fee : ℝ) :
    (query times (nodeRoster find xs) cache order x entry correct (some first) fee).position=NativePhysicalExtremes.fixed x := by
  simp only [query]
  split
  · rfl
  · rename_i i hit
    rw [absent] at hit
    contradiction

private theorem reference_read (view : View g) (x : Site g) (y : Site view.tree)
    (hit : view.project x=some y) (first : Bool) (fee : ℝ) :
    (target (some view) order x (some first) fee).position=
      (NativeBodyExtremes.lookup view order y fee first (IndexedAffordablePlacement.prepare y)).1 := by
  simp only [target]
  split
  · rename_i absent
    rw [hit] at absent
    contradiction
  · rename_i z present
    have same : z=y := Option.some.inj (present.symm.trans hit)
    subst z
    rfl

include cache order reads ordered in
theorem exact (x : Site g) (entry : Nat) (correct : entry=front (Container.leaf x)) (dir : Option Bool) (fee : ℝ) :
    (query times (nodeRoster find xs) cache order x entry correct dir fee).position=
      (target (NativeVirtualTree.build g xs) order x dir fee).position := by
  cases dir with
  | none => cases NativeVirtualTree.build g xs <;> rfl
  | some first =>
    cases result : NativeVirtualTree.build g xs with
    | none =>
      have empty : xs=[] := by
        cases xs with
        | nil => rfl
        | cons y ys =>
          have has := (NativeVirtualTree.build_exact g (y::ys) y).mpr List.mem_cons_self
          rw [result] at has
          exact False.elim has
      subst xs
      have absent : (NativeMemoryOrdinalLookup.lookup cache.ordinals entry).1=none := by
        cases at_ : (NativeMemoryOrdinalLookup.lookup cache.ordinals entry).1 with
        | none => rfl
        | some i =>
          have bound := (NativeVirtualParents.assemble_work times (nodeRoster find [])).2.2.2
          have rows := congrArg List.length (NativeVirtualParents.assemble_rows times (nodeRoster find []))
          simp only [List.length_map] at rows
          have emptyNodes : nodeRoster find ([] : List (Site g))=[] := rfl
          rw [emptyNodes] at bound
          rw [emptyNodes] at rows
          simp only [List.length_nil] at bound
          have zero : (assemble times (nodeRoster find [])).parents.rows.length=0 := by
            rw [emptyNodes]
            omega
          exact False.elim (Nat.not_lt_zero i.val (i.isLt.trans_le zero.le))
      exact unseen times [] find cache order x entry correct absent first fee
    | some v =>
      cases at_ : v.project x with
      | none =>
        have absent := missing times xs find reads cache order result ordered x entry correct at_
        rw [unseen times xs find cache order x entry correct absent first fee]
        simp only [target]
        split
        · rfl
        · rename_i y present
          rw [at_] at present
          contradiction
      | some y =>
        have site := (v.project_exact x y).mp at_
        have pos := physical times xs find reads cache order result ordered y entry (correct.trans (congrArg (fun z => front (Container.leaf z)) site.symm)) first fee
        rw [reference_read order v x y at_ first fee]
        subst x
        exact pos

end UndirectedSSSP.NativeMemorySparseReference
