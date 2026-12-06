import NativeExteriorPaths

/-! An actual last crossing from any eligible observed exterior writer
is sufficient for induced-body completion. The destination may share
the writer's root and need not have its own real callback. -/

noncomputable section

namespace UndirectedSSSP.NativeLastWrites

open scoped NNReal
open OriginalOutput (Incident Walk IsDistance LocalCandidate Reachable)
open NativeSelectedPaths (Context graph hard entry)
open NativeExteriorWriters (Writer Eligible input cache)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {prepared : OriginalMarks.Prepared es s k} {geometry : HardeningPipeline.Geometry es prepared}

/-- Certificate for the last entry of one chosen original shortest path.
The writer may read a direct slot or its own separately retired E/H clone. -/
structure LastWriter (C : Context geometry) (body : Fin geometry.bodyCount) (target : Fin n)
    (dist : ℝ≥0) where
  tail : Fin n
  head : Fin n
  id : Fin m
  prior : ℝ≥0
  suffixCost : ℝ≥0
  writer : Writer C tail prior
  edge : Incident (graph es) id tail ((input es).get id).weight head
  boundary : NativeRoles.Boundary (cache geometry) tail head
  eligible : Eligible writer head ((input es).get id).weight
  soft : ((cache geometry).get head).hard = false
  owner : geometry.owner.get head = some body
  suffix : Walk (graph es) (fun x _ y => geometry.owner.get x = some body ∧ geometry.owner.get y = some body)
    head target suffixCost
  total : prior+((input es).get id).weight+suffixCost=dist

theorem LastWriter.candidate {C : Context geometry} {body : Fin geometry.bodyCount} {target : Fin n} {dist : ℝ≥0}
    (last : LastWriter C body target dist) (best : IsDistance (graph es) s target dist) :
    LocalCandidate (graph es) geometry.owner.get (fun x => C.run.book.physical.exterior (entry x))
      (some body) target dist := by
  have first := last.writer.walk.snoc last.edge trivial
  have entryBest := BodyAssembly.shortest_prefix first last.suffix.forget (last.total.symm ▸ best)
  have receipt := NativeExteriorWriters.exterior_retained C last.writer last.id last.edge
    last.boundary last.soft last.eligible entryBest
  exact ⟨last.head,_,last.suffixCost,last.owner,receipt,last.suffix,last.total⟩

/-- A layout supplies actual hard labels and a last original write into
each reached body. It may use any mix of same-root and cross-root exterior
arcs and any valid direct or terminal E/H sender. -/
structure Cover (C : Context geometry) : Prop where
  hardReceipts : ∀ v d, geometry.owner.get v = none → IsDistance (graph es) s v d →
    C.run.book.physical.direct (hard v) = some d
  lastWriters : ∀ v j d, geometry.owner.get v = some j → IsDistance (graph es) s v d →
    Nonempty (LastWriter C j v d)

theorem answer_exact (C : Context geometry) (cover : Cover C) :
    (∀ v d, C.answer v = some d ↔ IsDistance (graph es) s v d) ∧
    (∀ v, C.answer v = none ↔ ¬ Reachable (graph es) s v) := by
  apply NativeExteriorPaths.answer_of_receipts C cover.hardReceipts
  intro v j d owner best
  obtain ⟨last⟩ := cover.lastWriters v j d owner best
  exact last.candidate best

theorem finish_checked (C : Context geometry) (cover : Cover C) :
    OutputChecker.check C.finish s = true :=
  NativeExteriorPaths.finish_of_answer C (answer_exact C cover).1

end UndirectedSSSP.NativeLastWrites
