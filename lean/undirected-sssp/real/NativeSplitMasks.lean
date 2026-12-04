import NativeSplitProxies
import NativeSplitPartition

/-! Lift one physical cut into the exact masks changed by its executed
block-boundary, first-interior, and repeated-interior branches. -/

noncomputable section
namespace UndirectedSSSP.NativeSplitMasks

open NativeSplitScopes (fragment broken upper)
open NativeSplitBlocks (Index Block Slot block slot embed next)

theorem named (b : Block h) (j : Slot h) (i : Index h) :
    embed b j=i ↔ b=block i ∧ j=slot i := by
  constructor
  · rintro rfl;simp
  · rintro ⟨rfl,rfl⟩;exact NativeSplitBlocks.embed_parts i

theorem fragment_new (cuts : Index h → Prop) (i : Index h) (b : Block h) (j : Slot h) :
    fragment (NativeSplitScopes.insert cuts i) b j ↔
      (0<(slot i).val ∧ b=block i ∧ j=slot i) ∨ fragment cuts b j := by
  unfold fragment NativeSplitScopes.insert
  rw [named]
  constructor
  · rintro ⟨p,⟨eq,at_⟩|old⟩
    · exact .inl ⟨at_ ▸ p,eq,at_⟩
    · exact .inr ⟨p,old⟩
  · rintro (⟨p,eq,at_⟩|⟨p,old⟩)
    · exact ⟨at_ ▸ p,.inl ⟨eq,at_⟩⟩
    · exact ⟨p,.inr old⟩

theorem fragment_old (cuts : Index h → Prop) (i : Index h) (b : Block h) (skip : (slot i).val=0 ∨ b≠block i) :
    fragment (NativeSplitScopes.insert cuts i) b=fragment cuts b := by
  funext j;apply propext;rw [fragment_new]
  rcases skip with zero|outside <;> simp [*]

theorem fragment_hit (cuts : Index h → Prop) (i : Index h) (positive : 0<(slot i).val) :
    fragment (NativeSplitScopes.insert cuts i) (block i)=NativeSplitScopes.insert (fragment cuts (block i)) (slot i) := by
  funext j;apply propext;rw [fragment_new];simp [positive,NativeSplitScopes.insert]

theorem broken_new (cuts : Index h → Prop) (i : Index h) (b : Block h) :
    broken (NativeSplitScopes.insert cuts i) b ↔ (0<(slot i).val ∧ b=block i) ∨ broken cuts b := by
  constructor
  · rintro ⟨j,used⟩
    rcases (fragment_new cuts i b j).mp used with hit|old
    · exact .inl ⟨hit.1,hit.2.1⟩
    · exact .inr ⟨j,old⟩
  · rintro (⟨pos,eq⟩|⟨j,was⟩)
    · exact ⟨slot i,(fragment_new ..).mpr (.inl ⟨pos,eq,rfl⟩)⟩
    · exact ⟨j,(fragment_new ..).mpr (.inr was)⟩

theorem upper_new (cuts : Index h → Prop) (i : Index h) (b : Block h) :
    upper (NativeSplitScopes.insert cuts i) b ↔
      (b=block i ∨ (0<(slot i).val ∧ (block i).val+1=b.val)) ∨ upper cuts b := by
  constructor
  · rintro ⟨j,(rfl|was),mark⟩
    · exact .inl (mark.imp Eq.symm id)
    · exact .inr ⟨j,was,mark⟩
  · rintro (mark|⟨j,was,mark⟩)
    · exact ⟨i,.inl rfl,mark.imp Eq.symm id⟩
    · exact ⟨j,.inr was,mark⟩

theorem upper_edge (cuts : Index h → Prop) (i : Index h) (edge : (slot i).val=0) :
    upper (NativeSplitScopes.insert cuts i)=NativeSplitScopes.insert (upper cuts) (block i) := by
  funext b;apply propext;rw [upper_new];simp [edge,NativeSplitScopes.insert]

theorem upper_spent (cuts : Index h → Prop) (i : Index h) (spent : broken cuts (block i)) :
    upper (NativeSplitScopes.insert cuts i)=upper cuts := by
  obtain ⟨j,pos,exists_⟩ := spent
  let c := embed (block i) j
  have major : block c=block i := NativeSplitBlocks.block_embed _ _
  have minor : 0<(slot c).val := by simpa [c] using pos
  funext b;apply propext;rw [upper_new]
  refine ⟨fun mark => mark.elim (fun where_ => ?_) id,Or.inr⟩
  refine ⟨c,exists_,?_⟩
  rcases where_ with eq|⟨_,at_⟩
  · exact .inl (major.trans eq.symm)
  · exact .inr ⟨minor,by rwa [major]⟩

theorem fence_matches {p : NativeSplitService.Pool (NativeSplitBlocks.outer h)} {cuts : Index h → Prop}
    (match_ : NativeSplitPartition.Matches p (upper cuts)) (i : Index h) (pos : 0<(slot i).val) :
    NativeSplitPartition.Matches (NativeSplitBank.fence p (block i)).state (upper (NativeSplitScopes.insert cuts i)) := by
  let b := block i
  have head := NativeSplitPartition.divided match_ b
  by_cases more : b.val+1<2^(NativeSplitBlocks.outer h)
  · let j : Block h := ⟨b.val+1,more⟩
    have tail := NativeSplitPartition.divided head j
    have eq : upper (NativeSplitScopes.insert cuts i)=NativeSplitScopes.insert (NativeSplitScopes.insert (upper cuts) b) j := by
      funext x;apply propext;rw [upper_new]
      have same : b.val+1=x.val ↔ x=j := ⟨fun z => Fin.ext z.symm,fun z => congrArg Fin.val z.symm⟩
      change (x=b ∨ (0<(slot i).val ∧ b.val+1=x.val)) ∨ upper cuts x ↔ _
      simp only [pos,true_and,same,NativeSplitScopes.insert];tauto
    rw [eq]
    simpa only [NativeSplitBank.fence,show next (block i)=some j from dite_eq_left more] using tail
  · have eq : upper (NativeSplitScopes.insert cuts i)=NativeSplitScopes.insert (upper cuts) b := by
      funext x;apply propext;rw [upper_new]
      have absent : (block i).val+1≠x.val := by change b.val+1≠x.val;have := x.isLt;omega
      simp [absent,NativeSplitScopes.insert,b]
    rw [eq]
    simpa only [NativeSplitBank.fence,show next (block i)=none from dite_eq_right more] using head

end UndirectedSSSP.NativeSplitMasks
