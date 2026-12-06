import NativeWideRows
import NativeRadialSCC

/-! Finite names and SCC order of the literal ordinary wide planning rows.
The row predicate can select either strict or inclusive support thresholds. -/
noncomputable section
namespace UndirectedSSSP.NativeWideBlocks

open scoped NNReal
open LocalCopies (Copy Arc Mesh Phase)
open NativeRadialEnvelope (Link Directed)
open OriginalSSSP (Edges)
variable {n m : Nat}

def slot (p : Phase) (adj : Bool) : Nat :=
  match p,adj with
  | .inward,false => 0
  | .inward,true => 1
  | .outward,false => 2
  | .outward,true => 3

def index (c : Copy n) : Fin (4*n) :=
  ⟨4*c.site.val+slot c.phase c.adjacent, by
    have s : slot c.phase c.adjacent < 4 := by cases c.phase <;> cases c.adjacent <;> decide
    have h := c.site.isLt
    omega⟩

def decode (i : Fin (4*n)) : Copy n :=
  ⟨⟨i.val/4,by have h := i.isLt; omega⟩,
    if i.val%4<2 then .inward else .outward, decide (i.val%2=1)⟩

@[simp] theorem decode_index (c : Copy n) : decode (index c)=c := by
  obtain ⟨x,p,b⟩ := c
  cases p <;> cases b <;> simp [index,decode,slot,Fin.ext_iff] <;> (try constructor) <;> (first | omega | exact decide_eq_true (by omega))

@[simp] theorem index_decode (i : Fin (4*n)) : index (decode i)=i := by
  apply Fin.ext
  have a := Nat.mod_lt i.val (by decide : 0<4)
  simp only [decode,index]
  by_cases b : i.val%2=1 <;> simp [b] <;> split <;> simp [slot] <;> omega

def price (es : Edges n m) (a : Arc n m) : ℝ≥0 :=
  a.id.elim 0 (fun i => (es.get i).weight)

def reset (mac : Fin m → Bool) (a : Arc n m) : Bool := a.id.elim false mac

def link (es : Edges n m) (a : Arc n m) : Link (4*n) m :=
  ⟨index a.tail,index a.head,price es a,match a.id with
    | none => .host (index a.tail)
    | some i => .physical (i,decide (a.tail.site=(es.get i).right))⟩

def bank (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) : List (Arc n m) :=
  LocalCopies.rows es g mac ++ LocalCopies.switches g

def ordinary (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (keep : Arc n m → Bool) :=
  (bank es g mac).filter (fun a => !reset mac a && keep a)

def net (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (keep : Arc n m → Bool) :=
  (ordinary es g mac keep).map (link es)

variable (es : Edges n m) (g : Mesh n) (mac : Fin m → Bool) (keep : Arc n m → Bool)

def position (c : Copy n) : Fin (NativeRadialSCC.components (net es g mac keep)).1 :=
  ((NativeRadialSCC.components (net es g mac keep)).2.owner.get (index c)).rev

theorem ordered {a : Arc n m} (built : a∈bank es g mac) (radial : reset mac a=false)
    (kept : keep a=true) : position es g mac keep a.tail ≤ position es g mac keep a.head := by
  apply Fin.rev_le_rev.mpr
  apply (NativeRadialSCC.valid (net es g mac keep)).sinkFirst (link es a)
  exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨built,by simp [radial,kept]⟩,rfl⟩

def Step (x y : Copy n) : Prop := ∃ a∈ordinary es g mac keep,a.tail=x ∧ a.head=y

theorem step_iff (x y : Fin (4*n)) :
    Directed (net es g mac keep) x y ↔ Step es g mac keep (decode x) (decode y) := by
  constructor
  · rintro ⟨e,h,t,d⟩
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨a,mem,by rw [← t]; simp [link],by rw [← d]; simp [link]⟩
  · rintro ⟨a,mem,t,d⟩
    exact ⟨link es a,List.mem_map.mpr ⟨a,mem,rfl⟩,
      by change index a.tail=x; simp [t],by change index a.head=y; simp [d]⟩

private theorem map_path {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (step : ∀ {x y},r x y → s (f x) (f y)) {x y} (path : Bottleneck.Path r x y) :
    Bottleneck.Path s (f x) (f y) := by
  induction path with
  | nil => exact .nil _
  | cons first _ ih => exact .cons (step first) ih

theorem exact_classes (x y : Copy n) :
    position es g mac keep x=position es g mac keep y ↔
      Bottleneck.Path (Step es g mac keep) x y ∧ Bottleneck.Path (Step es g mac keep) y x := by
  unfold position
  rw [Fin.rev_inj,NativeRadialSCC.exact_classes]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨by simpa using map_path decode (fun h => (step_iff es g mac keep _ _).mp h) p,
      by simpa using map_path decode (fun h => (step_iff es g mac keep _ _).mp h) q⟩
  · rintro ⟨p,q⟩
    have into : ∀ {x y}, Step es g mac keep x y → Directed (net es g mac keep) (index x) (index y) :=
      fun h => (step_iff es g mac keep _ _).mpr (by simpa using h)
    exact ⟨map_path index into p,map_path index into q⟩

theorem switches_size : (LocalCopies.switches g : List (Arc n m)).length≤4*n := by
  unfold LocalCopies.switches
  rw [List.length_flatMap]
  calc
    _ ≤ ((List.finRange n).map (fun _ => 4)).sum := by
      apply List.sum_le_sum
      intro x _
      exact List.length_filterMap_le _ _
    _ = _ := by simp [Nat.mul_comm]

theorem counted : NativeRadialSCC.traversalWork (net es g mac keep) ≤ 16*m+32*n := by
  have total := NativeRadialSCC.traversalWork_le (net es g mac keep)
  have small := List.length_filter_le (fun a => !reset mac a && keep a) (bank es g mac)
  have rows := LocalCopies.rows_size es g mac
  have turns := switches_size (m:=m) g
  have net_len : (net es g mac keep).length ≤ (bank es g mac).length := by
    simpa only [net,List.length_map,ordinary] using small
  rw [show (bank es g mac).length=(LocalCopies.rows es g mac).length+
    (LocalCopies.switches g : List (Arc n m)).length from List.length_append] at net_len
  omega

end UndirectedSSSP.NativeWideBlocks
