import NativeCallbackSourceCache
import NativeOldFibers

/-! Enumerate callback sources from their retained flat array.  This
gives the old-copy source scatter its occurrence stream without asking
for a typed leaf path or recomputing the rank of each old location. -/

noncomputable section
namespace UndirectedSSSP.NativeCallbackSourceStream
open NativeCappedForest (ClockTree)
open NativeCallbackLeaves (Slot number output)
open NativeOldFibers (leaves)
open NativeOldRegistration (base)
open NativeRoles (Address)
open MarkTree (Site)
open OrderedCuts (rank)
variable {n : Nat} {V W : Type*}

theorem ranks (t : ClockTree) : (leaves t).map rank=List.range (rank.lpack t) := by
  induction t with
  | vertex b => rfl
  | join l h r il ir =>
    simp only [leaves,List.map_append,List.map_map,rank,rank.lpack,Function.comp_def]
    rw [il,show (List.map (fun u => rank.lpack l+rank u) (leaves r))=
      (List.map (fun k => rank.lpack l+k) (List.map rank (leaves r))) from (List.map_map ..).symm,ir]
    exact List.range_add.symm

private theorem read_range {X : Type*} (xs : List X) (k : Nat) (enough : xs.length≤k) :
    (List.range k).filterMap (fun i => xs[i]?)=xs := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp at enough
    | succ k =>
      rw [List.range_succ_eq_map]
      simpa only [List.filterMap_cons,List.getElem?_cons_zero,List.filterMap_map,
        List.getElem?_cons_succ,Option.toList_some,List.singleton_append,Function.comp_def] using
        congrArg (List.cons x) (ih k (by simpa using enough))

theorem array_stream (t : ClockTree) (stored : Array V) (name : Site t → V)
    (size : stored.size=rank.lpack t) (read : ∀u,stored[rank u]?=some (name u)) :
    stored.toList=(leaves t).map name := by
  have all := read_range stored.toList (rank.lpack t) (by rw [Array.length_toList,size])
  rw [←ranks t,List.filterMap_map] at all
  simp only [Function.comp_def,Array.getElem?_toList,read] at all
  simpa using all.symm

variable (data : Nat → Slot n) (sources : Nat → Array V)

theorem actual (t : ClockTree) (lo : Nat) :
    (NativeCallbackSourceCache.prepare data sources t lo).toList=
      (leaves (output (number data t lo).2)).map (NativeCallbackOrigins.read data sources t lo) :=
  array_stream _ _ _ (NativeCallbackSourceCache.volume data sources t lo)
    (NativeCallbackSourceCache.actual data sources t lo)

def records (label : V → Address n) (source : V → W) (stored : Array (Option V)) : List (Address n × W) :=
  stored.toList.filterMap (fun value => value.map (fun v => (base (label v),source v)))

theorem records_actual (label : V → Address n) (source : V → W) (t : ClockTree) (lo : Nat) :
    records label source (NativeCallbackSourceCache.prepare data sources t lo)=
      (leaves (output (number data t lo).2)).filterMap
        (fun u => (NativeCallbackOrigins.read data sources t lo u).map (fun v => (base (label v),source v))) := by
  rw [records,actual,List.filterMap_map]
  rfl

theorem optional {X : Type*} (xs : List X) (read : X → Option V)
    (label : V → Address n) (source : V → W) (fallback : W) :
    xs.filterMap (fun x => (read x).map (fun v => (base (label v),source v)))=
      xs.flatMap (fun x => ((read x).map label).toList.map
        (fun a => (base a,((read x).map source).getD fallback))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases seen : read x <;> simp [seen,ih]

theorem marked (label : V → Address n) (source : V → W) (fallback : W)
    (same : ∀j,(sources j).map label=(data j).names) (t : ClockTree) (lo : Nat) :
    records label source (NativeCallbackSourceCache.prepare data sources t lo)=
      (leaves (output (number data t lo).2)).flatMap (fun u =>
        (NativeCallbackLeaves.name (number data t lo).2 u).toList.map
          (fun a => (base a,((NativeCallbackOrigins.read data sources t lo u).map source).getD fallback))) := by
  rw [records_actual,optional]
  apply List.flatMap_congr
  intro u _
  rw [NativeCallbackOrigins.named data sources label same t lo u]

theorem volume (label : V → Address n) (source : V → W) (stored : Array (Option V)) :
    (records label source stored).length≤stored.size := by
  exact (List.length_filterMap_le ..).trans_eq Array.length_toList

end UndirectedSSSP.NativeCallbackSourceStream
