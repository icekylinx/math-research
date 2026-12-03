import DictionaryStretch

/-! Prefix supports of the actual matching schedule. Every earlier failure
in a band-octave already owns a short route in the snapshot of a later test. -/
namespace UndirectedSSSP.FailureSchedule
open scoped NNReal
open Finset
open DictionaryRun (Input)
open CoarseDictionary (degree cutoffExponent degree_positive)
variable {n m : Nat}

noncomputable section
def leftSite (G : Input n m) (e : Fin m) := BandSites.encode G e false
def rightSite (G : Input n m) (e : Fin m) := BandSites.encode G e true
def left (G : Input n m) := MatchingSlots.left (degree n m) (leftSite G)
def right (G : Input n m) := MatchingSlots.right (degree n m) (rightSite G)
def time (G : Input n m) := MatchingSlots.batch (degree n m) (leftSite G) (rightSite G)

def rowAt (G : Input n m) (j : Nat) : List (Fin m) :=
  if hj : j<degree n m*degree n m then
    (MatchingProgram.grid (degree n m) (degree_positive ..) (leftSite G) (rightSite G)).get ⟨j,hj⟩
  else []

def snapshot (G : Input n m) : Nat → DictionaryRun.Stage m
  | 0 => ⟨PermanentBands.handles G.edges,0⟩
  | j+1 => DictionaryRun.step G (cutoffExponent n m) (snapshot G j) (rowAt G j)

theorem in_job (G : Input n m) (i : Fin m) : i∈rowAt G (time G i) := by
  have room : time G i < degree n m * degree n m :=
    MatchingSlots.batch_range (degree n m) (degree_positive ..) (leftSite G) (rightSite G) i
  unfold rowAt
  rw [dite_eq_left room]
  exact (MatchingProgram.grid_member ..).mpr rfl

theorem snapshot_mono (G : Input n m) {a b : Nat} (le : a≤b) :
    (snapshot G a).ids.toFinset⊆(snapshot G b).ids.toFinset := by
  induction le with
  | refl => rfl
  | step _ ih => exact ih.trans (DictionaryRun.retained ..)

theorem keeps (G : Input n m) (j : Nat) : DictionaryRun.core G⊆(snapshot G j).ids.toFinset :=
  snapshot_mono G (Nat.zero_le j)

theorem snapshot_eq (G : Input n m) (j : Nat) :
    snapshot G j=DictionaryRun.execute G (cutoffExponent n m) (snapshot G 0) ((List.range j).map (rowAt G)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change DictionaryRun.step G _ (snapshot G j) (rowAt G j)=_
    rw [ih,List.range_succ,List.map_append]
    simp only [DictionaryRun.execute,List.foldl_append,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]

theorem row_order (G : Input n m) :
    (List.range (degree n m*degree n m)).map (rowAt G)=CoarseDictionary.batches G := by
  apply List.ext_getElem
  · simp [CoarseDictionary.batches,MatchingProgram.jobs]
  · intro j lo hi
    have small : j<degree n m*degree n m := by simpa using lo
    simp [CoarseDictionary.batches,MatchingProgram.jobs,rowAt,leftSite,rightSite,small]
    rfl

theorem finished (G : Input n m) : snapshot G (degree n m*degree n m)=CoarseDictionary.final G := by
  rw [snapshot_eq,row_order]
  unfold CoarseDictionary.final
  rfl

def failed (G : Input n m) (i : Fin m) :=
  DictionaryRun.failed G (snapshot G (time G i)).ids (cutoffExponent n m) i
def stratum (G : Input n m) (key : DictionaryRun.Key G) :=
  (univ : Finset (Fin m)).filter (fun e => failed G e=true ∧ DictionaryRun.group G e=key)

theorem earlier (G : Input n m) {e f : Fin m} {key : DictionaryRun.Key G} (tested : f∈stratum G key)
    (before : time G f<time G e) :
    DictionaryRun.Routed G (snapshot G (time G e)).ids (DictionaryRun.detour G) f := by
  have path := DictionaryRun.spanned G _ (keeps G (time G f)) (cutoffExponent n m) _ (in_job G f) (mem_filter.mp tested).2.1
  exact DictionaryRun.upgrade G (snapshot_mono G before) le_rfl path

abbrev Clone (G : Input n m) := MatchingSlots.Clone (BandSites.active G).length
def entry (G : Input n m) (c : Clone G) := match c with
  | .inl v | .inr v => (BandSites.active G).get v.1
def atSite (G : Input n m) (v : Clone G) := (entry G v).2
def vertices (G : Input n m) (band : Fin (DictionaryRun.count G)) :=
  (MatchingSlots.vertices (degree n m) (leftSite G) (rightSite G)).filter (fun v => (entry G v).1=band)

theorem endpoints (G : Input n m) (e : Fin m) :
    entry G (left G e)=BandSites.endpoint G e false ∧ entry G (right G e)=BandSites.endpoint G e true :=
  ⟨BandSites.decode ..,BandSites.decode ..⟩

theorem in_stratum (G : Input n m) {e : Fin m} {k : DictionaryRun.Key G} (tested : e∈stratum G k) :
    e∈MatchingBatches.inside (stratum G k) (left G) (right G) (vertices G k.1) := by
  have belongs := MatchingSlots.all_vertices (degree n m) (leftSite G) (rightSite G) e
  have band : DictionaryRun.bandId G e=k.1 := congrArg Prod.fst (mem_filter.mp tested).2.2
  exact mem_filter.mpr ⟨tested,mem_filter.mpr ⟨belongs.1,(congrArg Prod.fst (endpoints G e).1).trans band⟩,
    mem_filter.mpr ⟨belongs.2,(congrArg Prod.fst (endpoints G e).2).trans band⟩⟩

theorem coords (G : Input n m) {e : Fin m} {k : DictionaryRun.Key G} (tested : e∈stratum G k) :
    let q := DictionaryRun.coords G k
    q (G.edges.get e).left=atSite G (left G e) ∧ q (G.edges.get e).right=atSite G (right G e) := by
  have band : DictionaryRun.bandId G e=k.1 := congrArg Prod.fst (mem_filter.mp tested).2.2
  obtain ⟨l,r⟩ := endpoints G e
  unfold atSite
  rw [l,r]
  simp [BandSites.endpoint,DictionaryRun.coords,DictionaryRun.classBand,band]

theorem same_octave (G : Input n m) {e f : Fin m} {key : DictionaryRun.Key G} (he : e∈stratum G key)
    (hf : f∈stratum G key) : (G.edges.get f).weight≤2*(G.edges.get e).weight := by
  obtain ⟨_,efail,ea⟩ := mem_filter.mp he
  obtain ⟨_,ffail,fa⟩ := mem_filter.mp hf
  obtain ⟨lo,_⟩ := DictionaryRun.failed_window G (keeps G (time G e)) efail
  obtain ⟨_,hi⟩ := DictionaryRun.failed_window G (keeps G (time G f)) ffail
  rw [ea] at lo
  rw [fa] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left lo (by norm_num))

end
end UndirectedSSSP.FailureSchedule
