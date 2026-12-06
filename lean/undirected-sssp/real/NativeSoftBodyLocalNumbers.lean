import NativeSoftBodyHomeDirectory

/-! Assign dense local addresses to the physical body rows of one root.
The reverse address page is threaded across roots. Each current entry
writes one local ordinal. Lookup validates the indexed slot against its
global ticket, so a value left by an earlier root cannot name a new ticket. -/

namespace UndirectedSSSP.NativeSoftBodyLocalNumbers
open NativeSoftBodyHomeCalendar (Event)
open NativeDonorBank (set read_set)
abbrev Rows (n b : Nat) := Vector (List (Event n)) b

structure Index (n : Nat) where
  ordinal : Vector Nat n
  writes : Nat

def initial (n : Nat) : Index n := ⟨Vector.replicate n 0,0⟩

abbrev Write (n : Nat) := Fin n × Nat

def words (tab : Rows n b) (j : Fin b) : List (Write n) :=
  (tab.get j).zipIdx.map fun entry => (entry.1.2,entry.2)

def entries (tab : Rows n b) := (List.finRange b).flatMap (words tab)

def applyOne (s : Index n) (w : Write n) : Index n := ⟨set s.ordinal w.1 w.2,s.writes+1⟩

def scatter (tab : Rows n b) (s : Index n) := (entries tab).foldl applyOne s

def pages (tab : Rows n b) := tab.map (fun xs => (xs.map Prod.snd).toArray)

def global (pages : Vector (Array (Fin n)) b) (j : Fin b) := (pages.get j).toVector

def local_ (pages : Vector (Array (Fin n)) b) (s : Index n) (j : Fin b) (x : Fin n) :
    Option (Fin (pages.get j).size) :=
  let k := s.ordinal.get x
  if h : k<(pages.get j).size then
    if (pages.get j)[k]=x then some ⟨k,h⟩ else none
  else none

theorem decodes (tab : Vector (Array (Fin n)) b) (s : Index n) (j : Fin b) (x : Fin n)
    (k : Fin (tab.get j).size) (hit : local_ tab s j x=some k) : (global tab j).get k=x := by
  unfold local_ at hit
  dsimp only at hit
  split at hit
  · split at hit
    · rename_i same
      cases hit
      exact same
    · contradiction
  · contradiction

private theorem atWord (tab : Rows n b) (x : Fin n) (k : Nat) (w : (x,k)∈entries tab) :
    ∃j e,(tab.get j)[k]?=some e ∧ e.2=x := by
  obtain ⟨j,_,inside⟩ := List.mem_flatMap.mp w
  obtain ⟨⟨e,t⟩,has,eq⟩ := List.mem_map.mp inside
  have found := List.mk_mem_zipIdx_iff_getElem?.mp has
  change (e.2,t)=(x,k) at eq
  cases eq
  exact ⟨j,e,found,rfl⟩

private theorem fold_found (P : Nat→Prop) (x : Fin n) (xs : List (Write n)) (s : Index n)
    (every : ∀k,(x,k)∈xs → P k) (start : P (s.ordinal.get x) ∨ ∃k,(x,k)∈xs) :
    P ((xs.foldl applyOne s).ordinal.get x) := by
  induction xs generalizing s with
  | nil => exact start.resolve_right (by simp)
  | cons w tail ih =>
    apply ih (applyOne s w) (fun k h => every k (List.mem_cons_of_mem w h))
    by_cases eq : x=w.1
    · apply Or.inl
      change P ((set s.ordinal w.1 w.2).get x)
      rw [read_set,if_pos eq]
      exact every _ (List.mem_cons.mpr (.inl (by cases w;subst x;rfl)))
    · rcases start with prior | ⟨k,h⟩
      · exact .inl (by change P ((set s.ordinal w.1 w.2).get x);rw [read_set,if_neg eq];exact prior)
      · exact .inr ⟨k,(List.mem_cons.mp h).resolve_left (fun bad => eq (congrArg Prod.fst bad))⟩

def Owned (owner : Fin n→Option (Fin b)) (tab : Rows n b) :=
  ∀j e,e∈tab.get j → owner e.2=some j

theorem registered (tab : Rows n b) (s : Index n) (owner : Fin n→Option (Fin b)) (owned : Owned owner tab)
    (j : Fin b) (e : Event n) (listed : e∈tab.get j) :
    ∃k,local_ (pages tab) (scatter tab s) j e.2=some k ∧ (global (pages tab) j).get k=e.2 := by
  let keys := pages tab
  let xs := (tab.get j).map Prod.snd
  have row : keys.get j=xs.toArray := Vector.getElem_map ..
  let P (k : Nat) := xs[k]?=some e.2
  have every (k : Nat) (w : (e.2,k)∈entries tab) : P k := by
    obtain ⟨i,f,found,same⟩ := atWord tab e.2 k w
    have belong := owned i f (List.mem_of_getElem? found)
    rw [same,owned j e listed] at belong
    obtain rfl := Option.some.inj belong
    simp only [P,xs,List.getElem?_map,found,Option.map_some,same]
  obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp listed
  have present : (e.2,i)∈entries tab := List.mem_flatMap.mpr ⟨j,List.mem_finRange _,
    List.mem_map.mpr ⟨(e,i),List.mk_mem_zipIdx_iff_getElem?.mpr found,rfl⟩⟩
  let ord := (scatter tab s).ordinal.get e.2
  have read : xs[ord]?=some e.2 := fold_found P e.2 (entries tab) s every (.inr ⟨i,present⟩)
  have actual : (keys.get j)[ord]?=some e.2 := by rw [row,List.getElem?_toArray];exact read
  by_cases room : ord<(keys.get j).size
  · have at_ : (keys.get j)[ord]=e.2 := Option.some.inj ((Array.getElem?_eq_getElem room).symm.trans actual)
    refine ⟨⟨ord,room⟩,?_,at_⟩
    change (if h : ord<(keys.get j).size then
      (if (keys.get j)[ord]=e.2 then some (⟨ord,h⟩ : Fin (keys.get j).size) else none)
      else none)=some (⟨ord,room⟩ : Fin (keys.get j).size)
    rw [dif_pos room,if_pos at_]
  · rw [Array.getElem?_eq_none (Nat.le_of_not_gt room)] at actual
    contradiction

theorem writes (tab : Rows n b) (s : Index n) :
    (scatter tab s).writes=s.writes+((List.finRange b).map (fun j => (tab.get j).length)).sum := by
  have fold (xs : List (Write n)) (old : Index n) : (xs.foldl applyOne old).writes=old.writes+xs.length := by
    induction xs generalizing old with
    | nil => simp
    | cons w ws ih => simp only [List.foldl_cons,ih,List.length_cons,applyOne];omega
  have length_ (xs : List (Fin b)) :
      (xs.flatMap (words tab)).length=(xs.map fun j => (tab.get j).length).sum := by
    induction xs with
    | nil => rfl
    | cons j js ih => simp [words,List.flatMap_cons,ih]
  exact (fold _ s).trans (congrArg (s.writes+·) (length_ _))

theorem wired (owner : Fin n→Option (Fin b)) (home : Fin n→Nat) (cur : Fin r)
    (dates : Vector (List (Event n)) r) :
    Owned owner (NativeSoftBodyHomeDirectory.rows owner home cur dates) :=
  fun j e seen => (NativeSoftBodyHomeDirectory.onlyToday owner home cur dates j e seen).2

end UndirectedSSSP.NativeSoftBodyLocalNumbers
