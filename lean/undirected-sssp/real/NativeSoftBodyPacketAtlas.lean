import NativeSoftBodyPacketDescent
import NativeSoftBodyFusedProgram

/-! The callbacks of the actual run determine a unique origin and cap
at every original preorder packet. Distinct siblings have disjoint
ranges even when their frame visits interleave. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPacketAtlas
open scoped NNReal
open NativeClockGaps (Anchors)
open NativeColdProgram (Program)
open NativeColdBuild (Packet)
open NativeClockBlueprint (size)
open NativeSoftBodyPacketDescent (Call Stream children)
open NativeSoftBodyPacketLifetime (Stamp published)
open NativeSoftBodyFusedProgram (Matches childId)
open NativeColdGeometry (View)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open OriginalOutput (Graph)
variable {A T V I : Type} [DecidableEq A] {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (slots : Handles A h) (leaders : Array (Index h)) (business : NativeCappedKernel.Visitor A T full h)
variable (table : Array (Option (Packet G pts)))
abbrev Row := ℝ × Stamp

def Report : (k : Nat) → {t : MarkTree.Tree ℝ} → (p : Program G pts h k t) →
    Nat → List (Call k p T full) → Nat → Row → Prop
  | 0,_,_,_,_,_,_ | _+1,_,.inl _,_,_,_,_ => False
  | k+1,_,.inr g,id,xs,j,row =>
    (j=id ∧ row.1=g.width ∧ ∃a∈xs,published (k+1) (.inr g) a.call.window a.input a.call.before=some row.2) ∨
    ∃i,Report k (g.child i) (childId table id i.val) (xs.flatMap (children slots leaders business g i)) j row

def Exact (lo hi : Nat) (report : Nat → Row → Prop) :=
  (∀j row, report j row → lo≤j ∧ j<hi) ∧ ∀j a b,report j a → report j b → a=b

local notation "reported" => Report slots leaders business table

theorem checked (k : Nat) {t : MarkTree.Tree ℝ} (p : Program G pts h k t)
    {v : View A tag t} {id parent room : Nat} (ok : Matches table room k p v id parent)
    (xs : List (Call k p T full)) (chronology : Stream slots leaders business k p xs) :
    Exact id (id+size t) (reported k p id xs) := by
  induction k generalizing t tag id parent with
  | zero => exact ⟨fun _ _ h => False.elim h,fun _ _ _ h => False.elim h⟩
  | succ k ih =>
    cases p with
    | inl => exact ⟨fun _ _ h => False.elim h,fun _ _ _ h => False.elim h⟩
    | inr g =>
      let sub (i : Fin (g.count+1)) := reported k (g.child i) (childId table id i.val) (xs.flatMap (children slots leaders business g i))
      have facts (i : Fin (g.count+1)) : id<childId table id i.val ∧
          Exact (childId table id i.val) (childId table id i.val+size (g.target i)) (sub i) := by
        obtain ⟨head,number,below,_,valid⟩ := ok.children i
        rw [←number] at below valid
        exact ⟨below,ih (g.child i) valid _ (NativeSoftBodyPacketDescent.project slots leaders business g i xs chronology)⟩
      have extent : 0<size t := by cases t <;> simp [size]
      constructor
      · intro j row seen
        rcases seen with ⟨rfl,_,_⟩|⟨i,hit⟩
        · exact ⟨le_rfl,by omega⟩
        · obtain ⟨lo,hi⟩ := (facts i).2.1 j row hit
          exact ⟨(facts i).1.le.trans lo,hi.trans_le (ok.bounds i)⟩
      · intro j a b ha hb
        rcases ha with ⟨rfl,wa,x,hx,mx⟩|⟨i,ha⟩
        · rcases hb with ⟨_,wb,y,hy,my⟩|⟨i,hit⟩
          · obtain ⟨fixed,all⟩ := NativeSoftBodyPacketDescent.uniform slots leaders business (k+1) (.inr g) xs chronology
            exact Prod.ext (wa.trans wb.symm) (Option.some.inj ((all x hx _ mx).symm.trans (all y hy _ my)))
          · exact False.elim (not_lt_of_ge ((facts i).2.1 _ b hit).1 (facts i).1)
        · rcases hb with ⟨rfl,_,_⟩|⟨q,hb⟩
          · exact False.elim (not_lt_of_ge ((facts i).2.1 _ a ha).1 (facts i).1)
          · rcases lt_trichotomy i q with lt|rfl|gt
            · have upper := ((facts i).2.1 _ a ha).2.trans_le (ok.disjoint i q lt)
              exact False.elim (not_lt_of_ge ((facts q).2.1 _ b hb).1 upper)
            · exact (facts i).2.2 _ a b ha hb
            · have upper := ((facts q).2.1 _ b hb).2.trans_le (ok.disjoint q i gt)
              exact False.elim (not_lt_of_ge ((facts i).2.1 _ a ha).1 upper)

def bank (report : Nat → Row → Prop) (id : Nat) : Option Row := by
  classical
  exact if found : ∃r,report id r then some found.choose else none

theorem fromBank {report : Nat → Row → Prop} (found : bank report j=some r) : report j r := by
  classical
  unfold bank at found
  split at found
  · rename_i exists_
    exact Option.some.inj found ▸ exists_.choose_spec
  · contradiction

theorem read {report : Nat → Row → Prop} (h : Exact lo hi report) (found : report j r) : bank report j=some r := by
  classical
  unfold bank
  split
  · rename_i exists_
    exact congrArg some (h.2 j _ r exists_.choose_spec found)
  · exact False.elim (by apply ‹¬∃_,_›;exact ⟨r,found⟩)

end UndirectedSSSP.NativeSoftBodyPacketAtlas
