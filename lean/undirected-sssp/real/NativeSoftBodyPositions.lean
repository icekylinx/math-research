import NativeSoftBodyBusiness
import IndexedPassiveRetirement

/-! All soft bodies share one address table of local ticket positions.
A body's array is built from its own bucket once. A lookup checks the
stored owner before reading the shared positions for the queried ticket. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPositions
open scoped NNReal
open IndexedPassiveRetirement (Addressing TicketOrder)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open NativeSoftBodyBusiness (Index)
variable {T V I : Type} {G : Graph V ℝ≥0 I} {point : T→V}
variable {rows : GraphRows G point} {owner : T→Option (Fin b)}
variable (addr : Addressing T n) (index : Index rows owner)

def entries := (List.finRange b).flatMap (fun j => (index.bank.get j).zipIdx)

theorem volume :
    (entries index).length=((List.finRange b).map (fun j => (index.bank.get j).length)).sum := by
  simp [entries,List.length_flatMap]

private theorem member {t : T} {i : Nat} :
    (t,i)∈entries index ↔ ∃j,owner t=some j ∧ (index.bank.get j)[i]?=some t := by
  constructor
  · intro use
    obtain ⟨j,_,found⟩ := List.mem_flatMap.mp use
    have at_ := List.mk_mem_zipIdx_iff_getElem?.mp found
    have inside := List.mem_of_getElem? at_
    rw [index.order j] at inside
    exact ⟨j,of_decide_eq_true (List.mem_filter.mp inside).2,at_⟩
  · rintro ⟨j,_,at_⟩
    exact List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mk_mem_zipIdx_iff_getElem?.mpr at_⟩

structure Tables (T : Type) (b n : Nat) where
  tickets : Vector (Array T) b
  positions : Vector (List (T × Nat)) n

def build : Tables T b n :=
  ⟨index.bank.map List.toArray,BusinessIndex.bucketed (fun x => some (addr.slot x.1)) (entries index)⟩

def positions (tab : Tables T b n) (j : Fin b) (t : T) := if owner t=some j then (tab.positions.get (addr.slot t)).map Prod.snd else []

private theorem mapped (v : Vector X k) (f : X→Y) (i : Fin k) : (v.map f).get i=f (v.get i) := by
  change (v.map f)[i.val]=f v[i.val]
  exact Vector.getElem_map ..

theorem positions_exact (j : Fin b) (t : T) (i : Nat) :
    i∈positions (owner:=owner) addr (build addr index) j t ↔ ((build addr index).tickets.get j)[i]?=some t := by
  change _ ↔ ((index.bank.map List.toArray).get j)[i]?=some t
  rw [mapped,List.getElem?_toArray]
  by_cases here : owner t=some j
  · simp only [positions,here,↓reduceIte,build]
    let key := fun x : T × Nat => some (addr.slot x.1)
    rw [BusinessIndex.bucketed_at key (entries index) (addr.slot t)]
    constructor
    · rintro inside
      obtain ⟨⟨a,k⟩,used,rfl⟩ := List.mem_map.mp inside
      have eq : a=t := addr.slot_injective (Option.some.inj (of_decide_eq_true (List.mem_filter.mp used).2))
      subst a
      obtain ⟨s,own,at_⟩ := (member index).mp (List.mem_filter.mp used).1
      obtain rfl := Option.some.inj (own.symm.trans here)
      exact at_
    · intro found
      exact List.mem_map.mpr ⟨(t,i),List.mem_filter.mpr ⟨(member index).mpr ⟨j,here,found⟩,decide_eq_true rfl⟩,rfl⟩
  · simp only [positions,here,↓reduceIte,List.not_mem_nil,false_iff]
    intro at_
    have inside := List.mem_of_getElem? at_
    rw [index.order j] at inside
    exact here (of_decide_eq_true (List.mem_filter.mp inside).2)

def order (tab : Tables T b n) (built : tab=build addr index) (j : Fin b) : TicketOrder T :=
  ⟨tab.tickets.get j,positions (owner:=owner) addr tab j,fun t i => built ▸ positions_exact addr index j t i⟩

theorem order_entries (tab : Tables T b n) (built : tab=build addr index) (j : Fin b) :
    (order addr index tab built j).entries.toList=index.bank.get j := by
  subst tab;simp [order,build,mapped]

end UndirectedSSSP.NativeSoftBodyPositions
