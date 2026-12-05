import NativeOrdinaryWriterScans

/-! The indexed ordinary writer executes one donor test per chosen batch.
Only successful tests enter the row loop. Its counters are advanced at
the test and at the individual physical or scalar row. The counters of
all committed callbacks on a persistent atom share the same row budget. -/

noncomputable section
namespace UndirectedSSSP.NativeOrdinaryExecutionLedger
open scoped NNReal
open OriginalOutput (Graph)
open ProxyCalendar (Fire)
open PhysicalBusiness (Body Batch Row)
open BusinessIndex (Accumulator Entry)
open NativeCuts (Cut)
open NativePhysicalCalendar (Sample)
open NativeSubatomBusinessRows (Wire)
open NativeOrdinaryWriterScans (picked scans)
open NativeOrdinaryWriters (dispatch ports)
variable {V I T : Type} [DecidableEq T] {G : Graph V ℝ≥0 I} {sites : T → V}

structure Meter (T : Type) where
  result : Accumulator T
  tests : Nat
  rows : Nat

def write {x : T} (z : ℝ≥0) (front : Fire → Cut ℝ) (s : Meter T) (r : Row G sites x) : Meter T :=
  ⟨PhysicalBusiness.row z front r s.result,s.tests,s.rows+1⟩

theorem written {x : T} (z : ℝ≥0) (front : Fire → Cut ℝ) (rs : List (Row G sites x)) (s : Meter T) :
    rs.foldl (write z front) s =
      ⟨rs.foldl (fun a r => PhysicalBusiness.row z front r a) s.result,s.tests,s.rows+rs.length⟩ := by
  induction rs generalizing s with
  | nil => cases s; rfl
  | cons r rs ih =>
    simp only [List.foldl_cons,List.length_cons,ih,write]
    congr 1
    omega

def test (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) (s : Meter T) (e : Entry G sites) : Meter T :=
  match PhysicalBusiness.source e.1 c snapshot s.result.1 with
  | none => {s with tests := s.tests+1}
  | some (z,flags) =>
    e.1.rows.foldl (write z front) ⟨({s.result.1 with spent := flags},s.result.2),s.tests+1,s.rows⟩

theorem tested (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) (s : Meter T) (e : Entry G sites) :
    let out := test c snapshot front s e
    out.result=PhysicalBusiness.send c snapshot front s.result e.1 ∧
      out.tests=s.tests+1 ∧ out.rows≤s.rows+e.1.rows.length := by
  unfold test PhysicalBusiness.send
  cases hit : PhysicalBusiness.source e.1 c snapshot s.result.1 with
  | none => exact ⟨rfl,rfl,Nat.le_add_right ..⟩
  | some val =>
    obtain ⟨z,flags⟩ := val
    dsimp only
    rw [written]
    exact ⟨rfl,rfl,le_rfl⟩

theorem loop (c : Fire) (snapshot : Body T) (front : Fire → Cut ℝ) (es : List (Entry G sites)) (s : Meter T) :
    let out := es.foldl (test c snapshot front) s
    out.result=es.foldl (fun a e => PhysicalBusiness.send c snapshot front a e.1) s.result ∧
      out.tests=s.tests+es.length ∧ out.rows≤s.rows+(es.map (fun e => e.1.rows.length)).sum := by
  induction es generalizing s with
  | nil => exact ⟨rfl,rfl,le_rfl⟩
  | cons e es ih =>
    obtain ⟨value,checks,rows⟩ := tested c snapshot front s e
    obtain ⟨tail,cost,volume⟩ := ih (test c snapshot front s e)
    simp only [List.foldl_cons,List.length_cons,List.map_cons,List.sum_cons]
    rw [value] at tail
    exact ⟨tail,by omega,by omega⟩

variable {k m w : Nat} (G : Graph V ℝ≥0 I) (sites : Fin k → V) (rows : Vector (Wire (Fin k) m) w)
variable (root : Fin k → Nat) (active : Nat) (fallback : Fin k)
set_option quotPrecheck false
local notation "bank" => dispatch G sites rows root active fallback

def deliver (x : Fin k) (c : Fire) (snap : Body (Fin k)) (front : Fire → Cut ℝ) :=
  (picked G sites rows root active fallback x).foldl (test c snap front) ⟨(snap,[]),0,0⟩

theorem delivery (x : Fin k) (c : Fire) (snap : Body (Fin k)) (front : Fire → Cut ℝ) :
    let out := deliver G sites rows root active fallback x c snap front
    out.result=IndexedNativeCalendar.deliver bank x c snap front ∧
      out.tests=(picked G sites rows root active fallback x).length ∧
      out.rows≤scans G sites rows root active fallback x := by
  simpa only [deliver,IndexedNativeCalendar.deliver,picked,scans,Nat.zero_add] using
    loop c snap front (picked G sites rows root active fallback x) ⟨(snap,[]),0,0⟩

variable {g : MarkTree.Tree ℝ} (address : Fin k → MarkTree.Site g)

def charge (s : Sample (Fin k) (Fin k) g) :=
  deliver G sites rows root active fallback s.handle s.reading.event s.snapshot
    (fun f => s.reading.cut (address ((ports root active fallback).destination f)))

theorem callbacks (ss : List (Sample (Fin k) (Fin k) g)) (unique : (ss.map Sample.handle).Nodup) :
    (ss.map (fun s => (charge G sites rows root active fallback address s).rows)).sum≤2*w ∧
    (ss.map (fun s => (charge G sites rows root active fallback address s).tests)).sum≤w := by
  let meter := charge G sites rows root active fallback address
  let bytes := scans G sites rows root active fallback
  have rowBound : (ss.map (fun s => (meter s).rows)).sum≤(ss.map (fun s => bytes s.handle)).sum :=
    List.sum_le_sum (fun s _ => (delivery G sites rows root active fallback s.handle _ _ _).2.2)
  have testEq : 2*(ss.map (fun s => (meter s).tests)).sum=(ss.map (fun s => bytes s.handle)).sum := by
    clear unique rowBound
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
      have eq := (delivery G sites rows root active fallback s.handle s.reading.event s.snapshot
        (fun f => s.reading.cut (address ((ports root active fallback).destination f)))).2.1
      exact congrArg (·+_) (by rw [show (meter s).tests=_ from eq]; exact (NativeOrdinaryWriterScans.per ..).symm)
  have total := NativeOrdinaryWriterScans.all G sites rows root active fallback (ss.map Sample.handle) unique
  simp only [List.map_map,Function.comp_def] at total
  change (ss.map (fun s => bytes s.handle)).sum≤2*w at total
  exact ⟨rowBound.trans total,by change (ss.map (fun s => (meter s).tests)).sum≤w; omega⟩

end UndirectedSSSP.NativeOrdinaryExecutionLedger
