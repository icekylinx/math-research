import NativeSoftBodyGridStream

/-! Transfer an ancestor boundary through the physical packet chain
to a descendant's permanent grid. The two endpoint inequalities
compose in opposite directions down the chain. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyClockTrail
open NativeSoftBodyPacketLifetime (Stamp)
open NativeSoftBodyPacketAtlas (Row)
open NativeSoftBodyGridMemo (Edge)
open NativeAlignment (OnGrid)
variable (lookup : Nat → Option Row)

inductive Trail (key : ℝ) : Option Row → List (Nat × ℝ) → Prop
  | nil (base : Option Row) : Trail key base []
  | cons {base id w} {m : Stamp} {rest : List (Nat×ℝ)} (stored : lookup id=some (w,m))
      (link : Edge base w m) (start : m.origin≤key) (end_ : key≤m.cap)
      (order : ∀p∈rest,id<p.1) (next : Trail key (some (w,m)) rest) : Trail key base ((id,w)::rest)

variable {lookup}
theorem read (tr : Trail lookup key base signs) {i : Nat} {w : ℝ} (seen : (i,w)∈signs) :
    ∃m,lookup i=some (w,m) ∧ m.origin≤key ∧ key≤m.cap := by
  induction tr with
  | nil => contradiction
  | @cons base id u m rest stored _ opened cap _ _ ih =>
    rcases List.mem_cons.mp seen with same|below
    · cases same;exact ⟨m,stored,opened,cap⟩
    · exact ih below

theorem inherited (tr : Trail lookup key base signs) (p : Row) (prior : base=some p)
    {i : Nat} {w : ℝ} (mem : (i,w)∈signs) {m : Stamp} (known : lookup i=some (w,m)) :
    p.2.origin≤m.origin ∧ m.cap≤p.2.cap ∧ ∀x,OnGrid p.2.origin p.1 x → m.origin≤x → x≤m.cap → OnGrid m.origin w x := by
  induction tr generalizing p with
  | nil => contradiction
  | @cons base id u s rest stored link _ _ _ _ ih =>
    obtain ⟨lo,hi,aligned⟩ := link p.1 p.2 prior
    rcases List.mem_cons.mp mem with same|below
    · cases same
      obtain rfl := congrArg Prod.snd (Option.some.inj (known.symm.trans stored))
      exact ⟨lo,hi,aligned⟩
    · obtain ⟨l,h,grid⟩ := ih (u,s) rfl below
      exact ⟨lo.trans l,h.trans hi,fun x on lower upper => grid x (aligned x on (l.trans lower) (upper.trans h)) lower upper⟩

theorem transfer (tr : Trail lookup key base signs) {i j : Nat} {v w : ℝ} {a b : Stamp}
    (ancestor : (i,v)∈signs) (descendant : (j,w)∈signs) (order : i≤j)
    (one : lookup i=some (v,a)) (two : lookup j=some (w,b)) :
    ∀z,OnGrid a.origin v z → b.origin≤z → z≤b.cap → OnGrid b.origin w z := by
  induction tr with
  | nil => contradiction
  | @cons base id u s rest stored _ _ _ after_ next ih =>
    rcases List.mem_cons.mp ancestor with ha|ha
    · cases ha
      obtain rfl := congrArg Prod.snd (Option.some.inj (one.symm.trans stored))
      rcases List.mem_cons.mp descendant with hb|hb
      · cases hb
        obtain rfl := congrArg Prod.snd (Option.some.inj (two.symm.trans stored))
        exact fun _ h _ _ => h
      · exact (inherited next _ rfl hb two).2.2
    · rcases List.mem_cons.mp descendant with hb|hb
      · cases hb
        exact False.elim ((not_lt_of_ge order) (after_ _ ha))
      · exact ih ha hb

end UndirectedSSSP.NativeSoftBodyClockTrail
