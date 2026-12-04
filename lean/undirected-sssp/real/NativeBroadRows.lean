import NativeBroadSites

/-! An actual wide near row connects the compact names of the two positive
short trees. The row index and the orientation survive the quotient. The
near test reads the two cached site records and never constructs a new
shifted real price on an individual input row. -/
noncomputable section
namespace UndirectedSSSP.NativeBroadRows
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeBroadSites (Class codes packed)
open NativeRoundedWide (W)
open NativeRadialEnvelope (Link Directed)
open Bottleneck (Path)
variable {n m h : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "F" => (2:ℝ≥0)^NativeRoundedWide.exponent N
structure Row (v : Nat) where
  tail : Fin v
  head : Fin v
  mac : Bool
structure Cross (c h : Nat) where
  tail : Fin c
  head : Fin c
  row : Fin h

variable (bank : Vector (Row q.addresses.size) h)
def pass (data : Vector (ℝ≥0 × ℝ≥0) N) (a : Row N) := !a.mac && NativeRoundedWide.compare data a.tail a.head

def build (data : Vector (ℝ≥0 × ℝ≥0) N) (owner : Vector (Option (Class q)) N) (i : Fin h) : Option (Cross (packed q).size h) :=
  let a := bank.get i
  if pass q data a then do
    let x ← owner.get a.tail
    let y ← owner.get a.head
    return ⟨x,y,i⟩
  else none

def crossings :=
  let data := NativeRoundedWide.data q
  let owner := codes q
  (List.finRange h).filterMap (build q bank data owner)

theorem selected (e : Cross (packed q).size h) : e∈crossings q bank ↔
    let a := bank.get e.row
    a.mac=false ∧ NativeGrid.joined (W q) F a.tail a.head ∧
    (codes q).get a.tail=some e.tail ∧ (codes q).get a.head=some e.head := by
  have test (a : Row N) : pass q (NativeRoundedWide.data q) a=true ↔
      a.mac=false ∧ NativeGrid.joined (W q) F a.tail a.head := by
    simp only [pass,Bool.and_eq_true,Bool.not_eq_true',NativeRoundedWide.near]
  constructor
  · intro inside
    obtain ⟨i,_,read⟩ := List.mem_filterMap.mp inside
    unfold build at read
    dsimp only at read
    split at read <;> rename_i tick
    · cases ht : (codes q).get (bank.get i).tail with
      | none => simp [ht] at read
      | some x => cases hh : (codes q).get (bank.get i).head with
        | none => simp [ht,hh] at read
        | some y =>
          have eq : (⟨x,y,i⟩ : Cross _ _)=e := by simpa [ht,hh] using read
          subst e; exact ⟨(test _).mp tick |>.1,(test _).mp tick |>.2,ht,hh⟩
    · contradiction
  · rintro ⟨clear,close,ht,hh⟩
    exact List.mem_filterMap.mpr ⟨e.row,FiniteMetric.member_range _,by
      have passed := (test _).mpr ⟨clear,close⟩
      simp only [build,passed,ite_true,ht,hh]
      rfl⟩

def darts (e : Cross (packed q).size h) : List (Link (packed q).size h) :=
  [⟨e.tail,e.head,0,.physical (e.row,false)⟩,⟨e.head,e.tail,0,.physical (e.row,true)⟩]
def links := (crossings q bank).flatMap (darts q)

theorem visit_count : (crossings q bank).length≤h ∧ (links q bank).length=2*(crossings q bank).length := by
  refine ⟨(List.length_filterMap_le ..).trans_eq (List.length_finRange (n:=h)),?_⟩
  unfold links
  generalize crossings q bank = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.length_append,darts,List.length_cons,List.length_nil,Nat.zero_add] at *; omega

theorem directed (a b : Class q) : Directed (links q bank) a b ↔
    ∃e∈crossings q bank,(e.tail=a ∧ e.head=b) ∨ (e.tail=b ∧ e.head=a) := by
  constructor
  · rintro ⟨t,mem,src,dst⟩
    obtain ⟨e,kept,side⟩ := List.mem_flatMap.mp mem
    rcases List.mem_cons.mp side with rfl | rest
    · exact ⟨e,kept,.inl ⟨src,dst⟩⟩
    · obtain rfl := List.mem_singleton.mp rest
      exact ⟨e,kept,.inr ⟨dst,src⟩⟩
  · rintro ⟨e,kept,⟨x,y⟩|⟨x,y⟩⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨e,kept,List.mem_cons_self⟩,x,y⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨e,kept,List.mem_cons_of_mem _ List.mem_cons_self⟩,y,x⟩

theorem mirror {a b : Class q} (step : Directed (links q bank) a b) : Directed (links q bank) b a := by
  obtain ⟨e,keep,way⟩ := (directed q bank a b).mp step
  exact (directed q bank b a).mpr ⟨e,keep,way.symm⟩

abbrev parts := NativeRadialSCC.components (links q bank)
abbrev Block := Fin (parts q bank).1
abbrev block (x : Class q) := (parts q bank).2.owner.get x

theorem same (x y : Class q) : block q bank x=block q bank y ↔ Path (Directed (links q bank)) x y := by
  rw [NativeRadialSCC.exact_classes]
  exact ⟨And.left,fun path => ⟨path,Kruskal.reverse_path (mirror q bank) path⟩⟩

theorem actual {i : Fin h} (clear : (bank.get i).mac=false)
    (near : NativeGrid.joined (W q) F (bank.get i).tail (bank.get i).head) :
    ∃x y,(codes q).get (bank.get i).tail=some x ∧ (codes q).get (bank.get i).head=some y ∧ block q bank x=block q bank y := by
  obtain ⟨x,left,_⟩ := NativeBroadSites.packed_at q near.1
  obtain ⟨y,right,_⟩ := NativeBroadSites.packed_at q near.2.1
  let e : Cross (packed q).size h := ⟨x,y,i⟩
  have kept : e∈crossings q bank := (selected q bank e).mpr ⟨clear,near,left,right⟩
  exact ⟨x,y,left,right,(same q bank x y).mpr (.cons ((directed q bank x y).mpr ⟨e,kept,.inl ⟨rfl,rfl⟩⟩) (.nil _))⟩

theorem graph_work : NativeRadialSCC.traversalWork (links q bank)≤4*h+6*(packed q).size := by
  have v := visit_count q bank
  have cost := NativeRadialSCC.traversalWork_le (links q bank)
  omega

end UndirectedSSSP.NativeBroadRows
