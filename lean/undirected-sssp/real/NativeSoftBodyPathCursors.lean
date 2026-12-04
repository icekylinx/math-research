import NativeSoftBodyVisitCursor
import NativeDonorBank
import NativeBucketVolume

/-! A direct-address bank of heavy-path cursors. Each online hook touches
only its recorded chain. The sum of pending maximum depths pays for
every bucket visited when an actual callback removes a future exit. -/
namespace UndirectedSSSP.NativeSoftBodyPathCursors
open NativeDonorBank (set read_set)
abbrev Command (n : Nat) := Fin n × Nat
abbrev Event (n : Nat) := Fin n × WarmDepths.Visit
abbrev Bank (n : Nat) := Vector WarmCursor.Cursor n

def select (xs : List (Fin n × X)) (j : Fin n) := xs.filterMap (fun x => if x.1=j then some x.2 else none)

private theorem select_eq (xs : List (Fin n × X)) (j : Fin n) :
    select xs j=(xs.filter (fun p => decide (p.1=j))).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases same : p.1=j <;> simp [select,same] at ih ⊢ <;> exact ih

def prepare (widths : Vector Nat n) (xs : List (Command n)) : Bank n :=
  let rows := BusinessIndex.bucketed (fun p : Command n => some p.1) xs
  Vector.ofFn (fun j => WarmCursor.prepare (widths.get j) ((rows.get j).map Prod.snd))

theorem prepared (widths : Vector Nat n) (xs : List (Command n)) (j : Fin n) :
    (prepare widths xs).get j=WarmCursor.prepare (widths.get j) (select xs j) := by
  unfold prepare
  rw [show ∀(f : Fin n→WarmCursor.Cursor),(Vector.ofFn f).get j=f j from fun _ => Vector.getElem_ofFn j.isLt]
  rw [BusinessIndex.bucketed_at,select_eq]
  simp only [Option.some.injEq]

def credit (tab : Bank n) := ∑ j,(tab.get j).high

structure Playback (n : Nat) where
  bank : Bank n
  visits : List (Event n)
  probes : Nat

def run : List (Command n) → Bank n → Playback n
  | [],bank => ⟨bank,[],0⟩
  | (i,d)::xs,bank =>
    let now := WarmCursor.observe (bank.get i) d
    let later := run xs (set bank i now.cursor)
    ⟨later.bank,(i,now.visit)::later.visits,now.probes+later.probes⟩

private theorem point (tab : Bank n) (j : Fin n) (c : WarmCursor.Cursor) :
    credit (set tab j c)+(tab.get j).high=credit tab+c.high := by
  let old := fun i => (tab.get i).high
  let new_ := fun i => ((set tab j c).get i).high
  have things : ∑i∈Finset.univ.erase j,new_ i=∑i∈Finset.univ.erase j,old i :=
    Finset.sum_congr rfl (fun i inside => by simp [new_,old,read_set,(Finset.mem_erase.mp inside).1])
  have a := Finset.sum_erase_add (s:=Finset.univ) old (Finset.mem_univ j)
  have b := Finset.sum_erase_add (s:=Finset.univ) new_ (Finset.mem_univ j)
  have has : new_ j=c.high := by simp [new_,read_set]
  change (∑i,new_ i)+old j=(∑i,old i)+c.high
  omega

theorem probes (xs : List (Command n)) (tab : Bank n) :
    (run xs tab).probes+credit (run xs tab).bank≤xs.length+credit tab := by
  induction xs generalizing tab with
  | nil => simp [run]
  | cons p xs ih =>
    obtain ⟨j,d⟩ := p
    let step := WarmCursor.observe (tab.get j) d
    have a : step.cursor.high+step.probes≤(tab.get j).high+1 := WarmCursor.seek_work _ _
    have b := point tab j step.cursor
    have c := ih (set tab j step.cursor)
    change step.probes+(run xs (set tab j step.cursor)).probes+credit (run xs (set tab j step.cursor)).bank≤xs.length+1+credit tab
    omega

theorem visits (xs : List (Command n)) (tab : Bank n) (j : Fin n) :
    select (run xs tab).visits j=(WarmCursor.replay (tab.get j) (select xs j)).sweep.visits := by
  induction xs generalizing tab with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i,d⟩ := p
    let step := WarmCursor.observe (tab.get i) d
    by_cases same : i=j
    · subst i
      have rest := ih (set tab j step.cursor)
      simp only [read_set] at rest
      simp [select,run,WarmCursor.replay,step] at rest ⊢
      exact rest
    · have rest := ih (set tab i step.cursor)
      simp only [read_set,ite_eq_right (Ne.symm same)] at rest
      simpa only [select,run,List.filterMap_cons,ite_eq_right same] using rest

theorem actual (widths : Vector Nat n) (registered actual : List (Command n))
    (same : registered.Perm actual) (bounded : ∀x∈registered,x.2≤widths.get x.1) (j : Fin n) :
    select (run actual (prepare widths registered)).visits j=(WarmDepths.run (select actual j)).visits := by
  rw [visits,prepared]
  have perm : (select registered j).Perm (select actual j) := same.filterMap _
  have fits (z) (mem : z∈select registered j) : z≤widths.get j := by
    obtain ⟨p,in_,atExit⟩ := List.mem_filterMap.mp mem
    by_cases on : p.1=j
    · simp [on] at atExit
      rw [←atExit,←on]
      exact bounded p in_
    · simp [on] at atExit
  exact congrArg WarmDepths.Sweep.visits (WarmCursor.registered_replay (widths.get j) _ _ fits perm).1

end UndirectedSSSP.NativeSoftBodyPathCursors
