import NativeCopiedRows
import NativeQuotient
import HandledBodyAssembly

/-! Read copy-specific physical books without mixing raw slots during
execution. Only final hard labels and exterior body seeds take a minimum
over the retained clock copies. -/

noncomputable section

namespace UndirectedSSSP.NativeCopiedOutput

open scoped NNReal
open NativeCopiedRows (Copy)
open NativeRoles (Address)
open OriginalOutput (IsDistance OriginalWalk Reachable Walk LocalCandidate)
open PhysicalBusiness (Body Sound)
open RawRetirement (minimum minimum_spec MinimumSpec)

variable {n m b c : Nat}

def best (read : Copy n c → Option ℝ≥0) (role : Address n) : Option ℝ≥0 :=
  (minimum (fun j => read ⟨role,j⟩) (List.finRange c)).map Prod.snd

theorem best_read {read : Copy n c → Option ℝ≥0} {role : Address n} {d : ℝ≥0}
    (value : best read role=some d) :
    ∃ j, read ⟨role,j⟩=some d := by
  unfold best at value
  cases h : minimum (fun j => read ⟨role,j⟩) (List.finRange c) with
  | none => simp [h] at value
  | some picked =>
    obtain ⟨j,z⟩ := picked
    have spec := minimum_spec (fun j => read ⟨role,j⟩) (List.finRange c)
    rw [h,MinimumSpec] at spec
    have same : z=d := by simpa [h] using value
    exact ⟨j,same ▸ spec.2.1⟩

theorem best_exact {read : Copy n c → Option ℝ≥0} {role : Address n} {d : ℝ≥0}
    (lower : ∀ j z, read ⟨role,j⟩=some z → d≤z)
    {j : Fin c} (exactAt : read ⟨role,j⟩=some d) :
    best read role=some d := by
  unfold best
  cases h : minimum (fun i => read ⟨role,i⟩) (List.finRange c) with
  | none =>
    have spec := minimum_spec (fun i => read ⟨role,i⟩) (List.finRange c)
    rw [h,MinimumSpec] at spec
    have no := spec j (List.mem_finRange j)
    rw [exactAt] at no
    contradiction
  | some picked =>
    obtain ⟨i,z⟩ := picked
    have spec := minimum_spec (fun i => read ⟨role,i⟩) (List.finRange c)
    rw [h,MinimumSpec] at spec
    have equal : z=d := le_antisymm (spec.2.2 j (List.mem_finRange j) d exactAt) (lower i z spec.2.1)
    simpa only [Option.map_some,Prod.snd] using congrArg some equal

def hard (book : Body (Copy n c)) (v : Fin n) : Option ℝ≥0 :=
  best book.direct ⟨v,.hard⟩

def exterior (book : Body (Copy n c)) (v : Fin n) : Option ℝ≥0 :=
  best book.exterior ⟨v,.entry⟩

variable {edges : OriginalRows.Input n m ℝ≥0} {s : Fin n} {owner : Fin n → Option (Fin b)}

structure Reached (book : Body (Copy n c)) : Prop where
  hardFound : ∀ v d, owner v=none → IsDistance (OriginalRows.graph edges) s v d →
    ∃ j : Fin c, book.direct ⟨⟨v,.hard⟩,j⟩=some d
  lastEntry : ∀ v j d, owner v=some j → IsDistance (OriginalRows.graph edges) s v d →
    ∃ (x : Fin n) (slot : Fin c) (a tailCost : ℝ≥0),
      owner x=some j ∧ book.exterior ⟨⟨x,.entry⟩,slot⟩=some a ∧
      Walk (OriginalRows.graph edges) (fun x _ y => owner x=some j ∧ owner y=some j) x v tailCost ∧ a+tailCost=d

def answer (edges : OriginalRows.Input n m ℝ≥0) (owner : Fin n → Option (Fin b))
    (book : Body (Copy n c)) : Fin n → Option ℝ≥0 :=
  let seeds := Vector.ofFn (exterior book)
  let marks := Vector.ofFn (hard book)
  HandledBodyAssembly.assemble edges seeds.get marks.get owner

/-- Any retained exact hard or last-entry copy suffices for the actual
handled induced-body sweep, including when the writer comes from another
soft body. All returned labels remain on original graph distances. -/
theorem exact_labels {book : Body (Copy n c)}
    (valid : Sound (OriginalRows.graph edges) s Copy.site book) (reach : Reached (edges := edges) (s := s) (owner := owner) book) :
    (∀ v d, answer edges owner book v=some d ↔ IsDistance (OriginalRows.graph edges) s v d) ∧
      (∀ v, answer edges owner book v=none ↔ ¬Reachable (OriginalRows.graph edges) s v) := by
  have hardWalk (v : Fin n) (d : ℝ≥0) (stored : hard book v=some d) :
      OriginalWalk (OriginalRows.graph edges) s v d := by
    obtain ⟨i,got⟩ := best_read stored
    exact valid.2.1 ⟨⟨v,.hard⟩,i⟩ _ got
  have outsideWalk (v : Fin n) (d : ℝ≥0) (stored : exterior book v=some d) :
      OriginalWalk (OriginalRows.graph edges) s v d := by
    obtain ⟨i,got⟩ := best_read stored
    exact valid.2.2 ⟨⟨v,.entry⟩,i⟩ _ got
  have hardExact (v : Fin n) (d : ℝ≥0) (unowned : owner v=none)
      (metric : IsDistance (OriginalRows.graph edges) s v d) : hard book v=some d := by
    obtain ⟨i,got⟩ := reach.hardFound v d unowned metric
    exact best_exact (fun slot p h => metric.2 p (valid.2.1 ⟨⟨v,.hard⟩,slot⟩ p h)) got
  have write (v : Fin n) (j : Fin b) (d : ℝ≥0) (owned : owner v=some j)
      (metric : IsDistance (OriginalRows.graph edges) s v d) :
      LocalCandidate (OriginalRows.graph edges) owner (exterior book) (some j) v d := by
    obtain ⟨x,i,a,tailCost,body,got,path,total⟩ := reach.lastEntry v j d owned metric
    have shortest := BodyAssembly.shortest_prefix (valid.2.2 ⟨⟨x,.entry⟩,i⟩ a got)
      path.forget (total.symm ▸ metric)
    have selected : exterior book x=some a :=
      best_exact (fun slot p h => shortest.2 p (valid.2.2 ⟨⟨x,.entry⟩,slot⟩ p h)) got
    exact ⟨x,a,tailCost,body,selected,path,total⟩
  have same : answer edges owner book =
      BodyAssembly.assemble (BodyAssembly.weightedRows edges) (exterior book) (hard book)
        owner (BodyAssembly.bodySites owner) := by
    have seeds : (Vector.ofFn (exterior book)).get = exterior book :=
      funext fun v => Vector.getElem_ofFn v.isLt
    have marks : (Vector.ofFn (hard book)).get = hard book :=
      funext fun v => Vector.getElem_ofFn v.isLt
    simp only [answer,seeds,marks]
    funext v
    exact HandledBodyAssembly.assemble_eq edges (exterior book) (hard book) owner v
  rw [same]
  refine BodyAssembly.assemble_spec le_antisymm (BodyAssembly.weightedRows_match edges)
    (hard book) s owner _ (fun j x => (BodyAssembly.bodySites_mem owner j x).mpr) ?_ outsideWalk ?_ write
  · rintro v ⟨d,walk⟩
    obtain ⟨q,atV,_⟩ := OriginalSSSP.reachable_label walk
    exact ⟨q,OriginalSSSP.exact_label atV⟩
  · intro v unowned d
    refine ⟨?_,hardExact v d unowned⟩
    intro found
    obtain ⟨q,atV,_⟩ := OriginalSSSP.reachable_label (hardWalk v d found)
    have metric := OriginalSSSP.exact_label atV
    exact Option.some.inj ((hardExact v q unowned metric).symm.trans found) ▸ metric

open ExecutableFrontend (InputEdges SourceMask)

theorem original_checked {N M : Nat} {original : InputEdges N M ℝ≥0} {source : Fin N}
    {mask : SourceMask original source} (q : mask.Quotient)
    (owner : Fin q.addresses.size → Option (Fin b)) (book : Body (Copy q.addresses.size c))
    (sound : Sound (OriginalRows.graph (HardeningPipeline.edges q.numerical)) q.source Copy.site book)
    (cover : Reached (edges := HardeningPipeline.edges q.numerical) (s := q.source) (owner := owner) book) :
    OutputChecker.check (NativeQuotient.finish q
      (Vector.ofFn (answer (HardeningPipeline.edges q.numerical) owner book))) source=true := by
  apply NativeQuotient.finish_checked q (fun v => decide (v=q.source))
  let ref := NativeQuotient.input q (fun v => decide (v=q.source))
  intro v
  obtain ⟨d,known,_⟩ := ref.label_covered v
  have metric := OriginalSSSP.exact_label known
  refine ⟨d,?_,metric⟩
  let values := answer (HardeningPipeline.edges q.numerical) owner book
  have read : (Vector.ofFn values).get v=values v := Vector.getElem_ofFn v.isLt
  change (Vector.ofFn values).get v=some d
  rw [read]
  exact ((exact_labels sound cover).1 v d).mpr metric

end UndirectedSSSP.NativeCopiedOutput
