import NativeBareTreeCuts

/-! A DFS on a physical tree may see several parallel copies of a named
cut edge. A simple discovery path crosses a cut used by that path once,
so its bottleneck is a lower bound on every original route to the site. -/
noncomputable section
namespace UndirectedSSSP.NativeFundamentalPrices

open scoped NNReal
open OriginalSSSP (Edges)
open OriginalOutput (Incident OriginalWalk IsDistance)
open ReferenceFineMetrics (Entry Trail)
variable {n m : Nat} {E : Edges n m} {ids : List (Fin m)} {mark : Fin n → Bool}

structure Cut (E : Edges n m) (ids : List (Fin m)) (j : Fin m) where
  side : Fin n → Bool
  separates : side (E.get j).left≠side (E.get j).right
  same : ∀l∈ids,side (E.get l).left≠side (E.get l).right → E.get l=E.get j
  lower : ∀l,side (E.get l).left≠side (E.get l).right → (E.get j).weight≤(E.get l).weight

private theorem ends {x y i w} (e : Incident (OriginalSSSP.Graph E) i x w y) :
    (E.get i).weight=w ∧ (((E.get i).left=x ∧ (E.get i).right=y) ∨ ((E.get i).left=y ∧ (E.get i).right=x)) := by
  obtain ⟨row,read,price,ways⟩ := e
  obtain rfl := Option.some.inj read
  exact ⟨price,ways⟩

private theorem crosses {x y i w} {side : Fin n → Bool} (e : Incident (OriginalSSSP.Graph E) i x w y)
    (flip : side x≠side y) : side (E.get i).left≠side (E.get i).right := by
  rcases (ends e).2 with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;> first | exact flip | exact Ne.symm flip

private theorem pair {j x y i w} (cut : Cut E ids j) (keep : i∈ids) (e : Incident (OriginalSSSP.Graph E) i x w y)
    (flip : cut.side x≠cut.side y) :
    ((E.get j).left=x ∧ (E.get j).right=y) ∨ ((E.get j).left=y ∧ (E.get j).right=x) :=
  cut.same i keep (crosses e flip) ▸ (ends e).2

private theorem touches {r vs ds} (t : Trail E ids mark r vs ds) {j} (used : j∈ds) :
    (E.get j).left∈vs ∧ (E.get j).right∈vs := by
  induction t with
  | root => contradiction
  | @step p vs es x i old row kept _ ih =>
    rcases List.mem_cons.mp used with rfl | seen
    · obtain ⟨tail,head⟩ := old.head
      have here : p.item.record.site∈x::vs := List.mem_cons_of_mem _ (head ▸ List.mem_cons_self)
      rcases (ends row).2 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> simp_all
    · exact ⟨List.mem_cons_of_mem _ (ih seen).1,List.mem_cons_of_mem _ (ih seen).2⟩

private theorem avoids {r vs ds} (t : Trail E ids mark r vs ds) {j} (part : Cut E ids j) {v}
    (endpoint : v=(E.get j).left ∨ v=(E.get j).right) (absent : v∉vs) :
    part.side r.item.host=part.side r.item.record.site := by
  induction t with
  | root => rfl
  | @step p vs edges x i old row keep _ ih =>
    have tail : v∉vs := fun h => absent (List.mem_cons_of_mem _ h)
    apply (ih tail).trans
    by_contra different
    obtain ⟨as,head⟩ := old.head
    have earlier : p.item.record.site∈vs := head ▸ List.mem_cons_self
    rcases pair part keep row different with ⟨a,b⟩|⟨a,b⟩ <;> rcases endpoint with e|e <;>
      rcases e with rfl <;> first | exact tail (a ▸ earlier) | exact tail (b ▸ earlier) |
        exact absent (a ▸ List.mem_cons_self) | exact absent (b ▸ List.mem_cons_self)

theorem cut_used {r vs ds} (t : Trail E ids mark r vs ds) (unique : vs.Nodup)
    {j} (part : Cut E ids j) (used : j∈ds) : part.side r.item.host≠part.side r.item.record.site := by
  induction t with
  | root => contradiction
  | @step p vs edges x i old row keep _ ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    change part.side p.item.host≠part.side x
    rcases List.mem_cons.mp used with rfl | before
    · rcases (ends row).2 with ⟨a,b⟩|⟨a,b⟩
      · have stayed := avoids old part (Or.inr b.symm) fresh
        exact fun eq => part.separates (a ▸ b ▸ (stayed.symm.trans eq))
      · have stayed := avoids old part (Or.inl a.symm) fresh
        exact fun eq => part.separates (a ▸ b ▸ (stayed.symm.trans eq).symm)
    · have earlier := ih distinct before
      have both := touches old before
      have stays : part.side p.item.record.site=part.side x := by
        by_contra changed
        rcases pair part keep row changed with ⟨a,b⟩ | ⟨a,b⟩
        · exact fresh (b ▸ both.2)
        · exact fresh (a ▸ both.1)
      exact fun same => earlier (same.trans stays.symm)

theorem pay {a b : Fin n} {d : ℝ≥0} (path : OriginalWalk (OriginalSSSP.Graph E) a b d)
    {j} (part : Cut E ids j) (different : part.side a≠part.side b) : (E.get j).weight≤d := by
  induction path with
  | nil => contradiction
  | @snoc x y d w i _ row _ ih =>
    by_cases flip : part.side x=part.side y
    · exact (ih (fun eq => different (eq.trans flip))).trans (le_add_right le_rfl)
    · have amount := part.lower i (crosses row flip)
      rw [(ends row).1] at amount
      exact amount.trans (le_add_left le_rfl)

theorem distances {r vs ds} (path : Trail E ids mark r vs ds) (unique : vs.Nodup)
    (parts : ∀j∈ids,Nonempty (Cut E ids j)) {d : ℝ≥0}
    (best : IsDistance (OriginalSSSP.Graph E) r.item.host r.item.record.site d) : r.radius≤d ∧ d≤r.length := by
  refine ⟨path.radius_le ?_,best.2 _ path.walk⟩
  intro j seen
  obtain ⟨cut⟩ := parts j (path.all_edges seen).1
  exact pay best.1 cut (cut_used path unique cut seen)

end UndirectedSSSP.NativeFundamentalPrices
