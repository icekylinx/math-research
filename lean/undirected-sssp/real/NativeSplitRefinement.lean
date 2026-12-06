import NativeSplitCut

/-! Recomputing the two maximal covers of an interval after a cut reuses
all previously contained pieces apart from the one straddling that cut.
Consequently the unchanged cached winners can be read directly. -/

namespace UndirectedSSSP.NativeSplitRefinement

open NativeSplitPieces (Piece cover)
open NativeSplitCut (shards)

def Good (lo hi : Nat) (p : Piece) := lo≤p.start ∧ p.stop≤hi

private theorem miss (lo hi : Nat) (p : Piece) (away : hi≤p.start ∨ p.stop≤lo) :
    (cover lo hi p).pieces=[] := by
  obtain ⟨a,h⟩ := p
  change hi≤a ∨ a+2^h≤lo at away
  rw [cover,NativeSplitPieces.scan.eq_def,ite_eq_left away]

private theorem contained (lo hi : Nat) (p : Piece) (yes : Good lo hi p) :
    (cover lo hi p).pieces=[p] := by
  obtain ⟨a,h⟩ := p
  change lo≤a ∧ a+2^h≤hi at yes
  have gt := Nat.two_pow_pos h
  have legal : ¬(hi≤a ∨ a+2^h≤lo) := by omega
  rw [cover,NativeSplitPieces.scan.eq_def,ite_eq_right legal,ite_eq_left yes]

/-- Two queries with the same clipped lower and upper coordinates make
the same list of maximal pieces. -/
theorem clip (lo hi u v : Nat) (p : Piece) (sameLo : max p.start lo=max p.start u)
    (sameHi : min p.stop hi=min p.stop v) : (cover lo hi p).pieces=(cover u v p).pieces := by
  obtain ⟨a,h⟩ := p
  induction h generalizing a with
  | zero =>
    simp only [Piece.stop,Piece.size,pow_zero] at sameHi
    change max a lo=max a u at sameLo
    simp only [cover,NativeSplitPieces.scan,pow_zero]
    split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega
  | succ h ih =>
    let l : Piece := ⟨a,h⟩
    let r : Piece := ⟨a+2^h,h⟩
    let p : Piece := ⟨a,h+1⟩
    have positive : p.start<p.stop := Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
    change max p.start lo=max p.start u at sameLo
    change min p.stop hi=min p.stop v at sameHi
    by_cases off : hi≤p.start ∨ p.stop≤lo
    · have dis : v≤p.start ∨ p.stop≤u := by omega
      rw [miss lo hi p off,miss u v p dis]
    have off' : ¬(v≤p.start ∨ p.stop≤u) := by omega
    by_cases all : Good lo hi p
    · have all' : Good u v p := by unfold Good at *;omega
      rw [contained lo hi p all,contained u v p all']
    have all' : ¬Good u v p := by unfold Good at *;omega
    rw [(NativeSplitPieces.children lo hi a h off all).1,(NativeSplitPieces.children u v a h off' all').1]
    have ends : p.stop=a+2^h+2^h := by
      change a+2^(h+1)=a+2^h+2^h
      rw [pow_succ];omega
    have bounds : a≤a+2^h ∧ a+2^h≤p.stop ∧ a+2^h+2^h=p.stop :=
      ⟨Nat.le_add_right ..,ends.symm ▸ Nat.le_add_right ..,ends.symm⟩
    change max a lo=max a u at sameLo
    have ll : max l.start lo=max l.start u := sameLo
    have rl : max r.start lo=max r.start u := by
      have joined := congrArg (max (a+2^h)) sameLo
      simpa only [←max_assoc,max_eq_left bounds.1] using joined
    have lh : min l.stop hi=min l.stop v := by
      change min (a+2^h) hi=min (a+2^h) v
      have joined := congrArg (min (a+2^h)) sameHi
      simpa only [←min_assoc,min_eq_left bounds.2.1] using joined
    have rh : min r.stop hi=min r.stop v := by
      change min (a+2^h+2^h) hi=min (a+2^h+2^h) v
      rwa [bounds.2.2]
    rw [ih _ ll lh,ih _ rl rh]

def Origin (old : List Piece) (k : Nat) (q : Piece) :=
  ∃p∈old,q=p ∨ p.start<k ∧ k<p.stop ∧ q∈shards p k

/-- A shared proof for the two sides, including cuts equal to an old
piece boundary and cuts at either end of the old interval. -/
theorem origin (lo k hi : Nat) (bounds : lo≤k ∧ k≤hi) (p : Piece) (q : Piece)
    (found : q∈(cover lo k p).pieces ∨ q∈(cover k hi p).pieces) : Origin (cover lo hi p).pieces k q := by
  obtain ⟨a,h⟩ := p
  induction h generalizing a with
  | zero =>
    let p : Piece := ⟨a,0⟩
    have original : Good lo hi p := by
      rcases found with l|r
      · obtain ⟨s,e,_,stop,height⟩ := (NativeSplitPieces.partition lo k p).1 q l
        obtain ⟨_,_,lower,_,_⟩ := (NativeSplitPieces.partition lo k p).1 q l
        change q.height≤0 at height
        have unit : q.height=0 := by omega
        dsimp [Good,Piece.stop,Piece.size,p] at *;simp only [unit,pow_zero] at *;omega
      · obtain ⟨s,e,lower,stop,height⟩ := (NativeSplitPieces.partition k hi p).1 q r
        change q.height≤0 at height
        have unit : q.height=0 := by omega
        dsimp [Good,Piece.stop,Piece.size,p] at *;simp only [unit,pow_zero] at *;omega
    have inside : p.start≤q.start ∧ q.stop≤p.stop ∧ q.height≤p.height := by
      rcases found with l|r
      · have h := (NativeSplitPieces.partition lo k p).1 q l;exact ⟨h.1,h.2.1,h.2.2.2.2⟩
      · have h := (NativeSplitPieces.partition k hi p).1 q r;exact ⟨h.1,h.2.1,h.2.2.2.2⟩
    have eq : q=p := by
      obtain ⟨b,d⟩ := q
      change a≤b ∧ b+2^d≤a+2^0 ∧ d≤0 at inside
      obtain rfl : d=0 := by omega
      have eq : b=a := by simp only [pow_zero,Nat.add_le_add_iff_right] at inside;omega
      rw [eq]
    exact ⟨p,(contained lo hi p original) ▸ List.mem_cons_self,.inl eq⟩
  | succ h ih =>
    let p : Piece := ⟨a,h+1⟩
    have included : ¬(hi≤p.start ∨ p.stop≤lo) := by
      rcases found with l|r
      · have data := (NativeSplitPieces.partition lo k p).1 q l
        have pos : q.start<q.stop := Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
        omega
      · have data := (NativeSplitPieces.partition k hi p).1 q r
        have pos : q.start<q.stop := Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
        omega
    by_cases full : Good lo hi p
    · refine ⟨p,(contained lo hi p full) ▸ List.mem_cons_self,?_⟩
      rcases found with left|right
      · by_cases complete : p.stop≤k
        · exact .inl (List.mem_singleton.mp (contained lo k p ⟨full.1,complete⟩ ▸ left))
        · have passed : p.start<k := lt_of_not_ge fun no => by rw [miss lo k p (.inl no)] at left;contradiction
          have equ := clip lo k p.start k p (by simp [full.1]) rfl
          exact .inr ⟨passed,lt_of_not_ge complete,List.mem_append_left _ (equ ▸ left)⟩
      · by_cases complete : k≤p.start
        · exact .inl (List.mem_singleton.mp (contained k hi p ⟨complete,full.2⟩ ▸ right))
        · have passed : k<p.stop := lt_of_not_ge fun no => by rw [miss k hi p (.inr no)] at right;contradiction
          have equ := clip k hi k p.stop p rfl (by simp [full.2])
          exact .inr ⟨lt_of_not_ge complete,passed,List.mem_append_right _ (equ ▸ right)⟩
    · rw [(NativeSplitPieces.children lo hi a h included full).1]
      have child {u v : Nat} (low : lo≤u) (high : v≤hi) (mem : q∈(cover u v p).pieces) :
          q∈(cover u v ⟨a,h⟩).pieces ∨ q∈(cover u v ⟨a+2^h,h⟩).pieces := by
        have touch : ¬(v≤p.start ∨ p.stop≤u) := fun no => by rw [miss u v p no] at mem;contradiction
        have partial_ : ¬Good u v p := fun yes => full ⟨low.trans yes.1,yes.2.trans high⟩
        rw [(NativeSplitPieces.children u v a h touch partial_).1] at mem
        exact List.mem_append.mp mem
      have take (side : q∈(cover lo k ⟨a,h⟩).pieces ∨ q∈(cover k hi ⟨a,h⟩).pieces) :
          Origin ((cover lo hi ⟨a,h⟩).pieces++(cover lo hi ⟨a+2^h,h⟩).pieces) k q := by
        obtain ⟨x,m,yes⟩ := ih a side
        exact ⟨x,List.mem_append_left _ m,yes⟩
      have skip (side : q∈(cover lo k ⟨a+2^h,h⟩).pieces ∨ q∈(cover k hi ⟨a+2^h,h⟩).pieces) :
          Origin ((cover lo hi ⟨a,h⟩).pieces++(cover lo hi ⟨a+2^h,h⟩).pieces) k q := by
        obtain ⟨x,m,yes⟩ := ih (a+2^h) side
        exact ⟨x,List.mem_append_right _ m,yes⟩
      rcases found with l|r
      · exact (child le_rfl bounds.2 l).elim (fun x => take (.inl x)) (fun x => skip (.inl x))
      · exact (child bounds.1 le_rfl r).elim (fun x => take (.inr x)) (fun x => skip (.inr x))

end UndirectedSSSP.NativeSplitRefinement
