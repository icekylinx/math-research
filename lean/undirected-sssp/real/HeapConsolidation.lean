import HandledHeap

/-! Direct degree buckets for consolidation. Each collision removes one
occupied bucket and physically links the losing root below the other root.
The finite bucket array is reused across all input roots in the batch. -/
namespace UndirectedSSSP.HeapConsolidation

open HandledHeap
open Finset
open scoped BigOperators

variable {n b : Nat} {W : Type*}

abbrev Buckets (n b : Nat) := Vector (Option (Site n)) b

def occupied (slots : Buckets n b) : Nat :=
  ∑ i : Fin b, if (slots.get i).isSome then 1 else 0

def slot (slots : Buckets n b) (i : Fin b) (entry : Option (Site n)) : Buckets n b :=
  slots.set i.val entry i.isLt

@[simp] theorem slot_read (slots : Buckets n b) (i j : Fin b) (entry : Option (Site n)) :
    (slot slots i entry).get j = if i=j then entry else slots.get j := by
  by_cases same : i=j
  · subst j
    exact (Vector.getElem_set_self i.isLt).trans (by simp)
  · have ne : i.val≠j.val := fun e => same (Fin.ext e)
    rw [ite_eq_right same]
    exact Vector.getElem_set_ne i.isLt j.isLt ne

theorem occupied_set (slots : Buckets n b) (i : Fin b) (entry : Option (Site n)) :
    occupied (slot slots i entry) + (if (slots.get i).isSome then 1 else 0) =
      occupied slots + (if entry.isSome then 1 else 0) := by
  let count := fun a : Buckets n b => fun j => if (a.get j).isSome then 1 else 0
  have agreement : (∑ j ∈ (univ : Finset (Fin b)).erase i, count (slot slots i entry) j) =
      ∑ j ∈ (univ : Finset (Fin b)).erase i, count slots j := by
    apply Finset.sum_congr rfl
    intro j hj
    have ne : i≠j := (Finset.mem_erase.mp hj).1.symm
    simp [count,ne]
  change (∑ j, count (slot slots i entry) j) + count slots i =
    (∑ j, count slots j) + (if entry.isSome then 1 else 0)
  rw [←Finset.sum_erase_add univ (count (slot slots i entry)) (Finset.mem_univ i),
    ←Finset.sum_erase_add univ (count slots) (Finset.mem_univ i),agreement]
  simp [count,Nat.add_comm,Nat.add_left_comm]

theorem occupied_le (slots : Buckets n b) : occupied slots≤b := by
  calc
    _ ≤ ∑ _ : Fin b, 1 := Finset.sum_le_sum (fun _ _ => by split <;> omega)
    _ = b := by simp

structure State (n b : Nat) where
  forest : Forest n
  buckets : Buckets n b

structure Place (n b : Nat) where
  state : State n b
  extra : Option (Site n)
  links : Nat

section Order

variable [LinearOrder W]

/-- The first component is the winner. For a valid heap both keys exist. -/
def pair (keys : Vector (Option W) n) (x y : Site n) : Site n × Site n :=
  match keys.get x,keys.get y with
  | some a, some c => if a≤c then (x,y) else (y,x)
  | some _, none => (x,y)
  | none, _ => (y,x)

def NoLarger (keys : Vector (Option W) n) (u v : Site n) : Prop :=
  ∀ k, keys.get v=some k → ∃ l, keys.get u=some l ∧ l≤k

theorem NoLarger.refl (keys : Vector (Option W) n) (v : Site n) : NoLarger keys v v :=
  fun k read => ⟨k,read,le_rfl⟩

theorem NoLarger.trans {keys : Vector (Option W) n} {u v w : Site n}
    (uv : NoLarger keys u v) (vw : NoLarger keys v w) : NoLarger keys u w := by
  intro k hw
  obtain ⟨l, hv, le⟩ := vw k hw
  obtain ⟨j, hu, lower⟩ := uv l hv
  exact ⟨j,hu,lower.trans le⟩

theorem pair_origin (keys : Vector (Option W) n) (x y : Site n) :
    (pair keys x y).1=x ∨ (pair keys x y).1=y := by
  unfold pair
  split
  · split <;> simp
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pair_min (keys : Vector (Option W) n) (x y : Site n) :
    NoLarger keys (pair keys x y).1 x ∧ NoLarger keys (pair keys x y).1 y := by
  unfold pair
  split
  · rename_i a c ax cy
    split
    · rename_i lim
      exact ⟨NoLarger.refl keys x,by
        intro k row
        cases Option.some.inj (cy.symm.trans row)
        exact ⟨a,ax,lim⟩⟩
    · rename_i lim
      exact ⟨by
        intro k row
        cases Option.some.inj (ax.symm.trans row)
        exact ⟨c,cy,le_of_not_ge lim⟩,NoLarger.refl keys y⟩
  · rename_i a ax cy
    exact ⟨NoLarger.refl keys x,by simp [NoLarger,cy]⟩
  · rename_i cy ax
    exact ⟨by simp [NoLarger,ax],NoLarger.refl keys y⟩

/-- Try a degree slot. If it is occupied, link the two equal-degree roots
and retry with the winner. An explicit extra root reports a capacity miss. -/
def place (keys : Vector (Option W) n) (s : State n b) (x : Site n) : Nat → Place n b
  | 0 => ⟨s,some x,0⟩
  | fuel+1 =>
    let d := s.forest.degree.get x
    if fits : d<b then
      let i : Fin b := ⟨d,fits⟩
      match s.buckets.get i with
      | none => ⟨{s with buckets := slot s.buckets i (some x)},none,0⟩
      | some y =>
        let both := pair keys x y
        let next := ⟨linkRoots s.forest both.2 both.1,slot s.buckets i none⟩
        let tail := place keys next both.1 fuel
        {tail with links := tail.links+1}
    else ⟨s,some x,0⟩

theorem place_count (keys : Vector (Option W) n) (s : State n b) (x : Site n) (fuel : Nat) :
    let result := place keys s x fuel
    result.links + occupied result.state.buckets + (if result.extra.isSome then 1 else 0) =
      occupied s.buckets+1 := by
  induction fuel generalizing s x with
  | zero => simp [place]
  | succ fuel ih =>
    by_cases fits : s.forest.degree.get x<b
    · let i : Fin b := ⟨s.forest.degree.get x,fits⟩
      cases row : s.buckets.get i with
      | none =>
        have used := occupied_set s.buckets i (some x)
        simpa [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,row] using used
      | some y =>
        let pair := pair keys x y
        let next : State n b := ⟨linkRoots s.forest pair.2 pair.1,slot s.buckets i none⟩
        have used := occupied_set s.buckets i none
        simp [row] at used
        have after := ih next pair.1
        simp only [place,dite_eq_left fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,row]
        change (place keys next pair.1 fuel).links+1+occupied (place keys next pair.1 fuel).state.buckets+
            (if (place keys next pair.1 fuel).extra.isSome then 1 else 0)=occupied s.buckets+1
        change (place keys next pair.1 fuel).links + occupied (place keys next pair.1 fuel).state.buckets +
          (if (place keys next pair.1 fuel).extra.isSome then 1 else 0) = occupied (slot s.buckets i none)+1 at after
        omega
    · simp [place,fits]

def Present (slots : Buckets n b) (x : Site n) : Prop := ∃ i, slots.get i=some x

def Survives (p : Place n b) (x : Site n) : Prop := p.extra=some x ∨ Present p.state.buckets x

def Root (h : Forest n) (x : Site n) : Prop := h.live.get x=true ∧ h.parent.get x=none

def ValidBuckets (s : State n b) : Prop :=
  ∀ i x, s.buckets.get i=some x → Root s.forest x ∧ s.forest.degree.get x=i.val

private theorem pair_faces (keys : Vector (Option W) n) (x y : Site n) :
    pair keys x y=(x,y) ∨ pair keys x y=(y,x) := by
  unfold pair
  split
  · split <;> simp
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem after_collision (s : State n b) (i : Fin b) (x y winner loser : Site n)
    (valid : ValidBuckets s) (fresh : ¬Present s.buckets x) (root : Root s.forest x)
    (hit : s.buckets.get i=some y) (faces : (winner,loser)=(x,y) ∨ (winner,loser)=(y,x)) :
    let next : State n b := ⟨linkRoots s.forest loser winner,slot s.buckets i none⟩
    ValidBuckets next ∧ Root next.forest winner ∧ ¬Present next.buckets winner := by
  intro next
  obtain ⟨rootY,degreeY⟩ := valid i y hit
  have apart : x≠y := fun eq => fresh ⟨i,eq.symm ▸ hit⟩
  have handles : (winner=x ∧ loser=y) ∨ (winner=y ∧ loser=x) :=
    faces.imp Prod.mk.inj Prod.mk.inj
  have winnerRoot : Root s.forest winner := by
    rcases handles with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact root
    · exact rootY
  have separate : winner≠loser := by
    rcases handles with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact apart
    · exact apart.symm
  have unfilled (j : Fin b) (u : Site n) (row : next.buckets.get j=some u) :
      s.buckets.get j=some u ∧ u≠x ∧ u≠y := by
    have different : i≠j := by
      rintro rfl
      change (slot s.buckets i none).get i=some u at row
      simp at row
    have old : s.buckets.get j=some u := by simpa [next,different] using row
    refine ⟨old,fun e => fresh ⟨j,e ▸ old⟩,?_⟩
    intro e
    subst u
    exact different (Fin.ext (degreeY.symm.trans (valid j y old).2))
  have excludes (j : Fin b) (u : Site n) (row : next.buckets.get j=some u) :
      u≠winner ∧ u≠loser := by
    obtain ⟨_,a,c⟩ := unfilled j u row
    rcases handles with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨a,c⟩
    · exact ⟨c,a⟩
  refine ⟨?_,⟨winnerRoot.1,by simpa [next,separate] using winnerRoot.2⟩,?_⟩
  · intro j u row
    obtain ⟨notWinner,notLoser⟩ := excludes j u row
    obtain ⟨⟨live,parent⟩,degree⟩ := valid j u (unfilled j u row).1
    have afterDegree := (linkRoots_links s.forest loser winner u).2.2.2
    exact ⟨⟨live,by simpa [next,notLoser] using parent⟩,
      by simpa [next,notWinner,degree] using afterDegree⟩
  · rintro ⟨j,row⟩
    exact (excludes j winner row).1 rfl

/-- With a fresh live root as input, every occupied slot and any extra
candidate are still live roots. Occupied slots agree with physical degrees. -/
theorem place_roots (keys : Vector (Option W) n) (s : State n b) (x : Site n) (fuel : Nat)
    (valid : ValidBuckets s) (root : Root s.forest x) (fresh : ¬Present s.buckets x) :
    let result := place keys s x fuel
    ValidBuckets result.state ∧ ∀ u, result.extra=some u →
      Root result.state.forest u ∧ ¬Present result.state.buckets u := by
  induction fuel generalizing s x with
  | zero => simpa [place,eq_comm] using show ValidBuckets s ∧ Root s.forest x ∧ ¬Present s.buckets x from
      ⟨valid,root,fresh⟩
  | succ fuel ih =>
    by_cases fits : s.forest.degree.get x<b
    · let i : Fin b := ⟨s.forest.degree.get x,fits⟩
      cases row : s.buckets.get i with
      | none =>
        simp only [place,dite_eq_left fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,row]
        refine ⟨?_,by simp⟩
        intro j v hv
        by_cases same : i=j
        · subst j
          have eq : x=v := Option.some.inj (by simpa using hv)
          subst v
          exact ⟨root,rfl⟩
        · exact valid j v (by simpa [same] using hv)
      | some y =>
        let both := pair keys x y
        have faces : (both.1,both.2)=(x,y) ∨ (both.1,both.2)=(y,x) := by
          simpa [both] using pair_faces keys x y
        obtain ⟨good,isRoot,unused⟩ := after_collision s i x y both.1 both.2 valid fresh root row faces
        let next : State n b := ⟨linkRoots s.forest both.2 both.1,slot s.buckets i none⟩
        simpa [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,row,next,both]
          using ih next both.1 good isRoot unused
    · simpa [place,fits,eq_comm] using show ValidBuckets s ∧ Root s.forest x ∧ ¬Present s.buckets x from
        ⟨valid,root,fresh⟩

theorem slot_origin {slots : Buckets n b} {i : Fin b} {entry : Option (Site n)} {x : Site n}
    (present : Present (slot slots i entry) x) : entry=some x ∨ Present slots x := by
  obtain ⟨j,hj⟩ := present
  by_cases same : i=j
  · exact Or.inl (by simpa [same] using hj)
  · exact Or.inr ⟨j,by simpa [same] using hj⟩

theorem place_origin (keys : Vector (Option W) n) (s : State n b) (x z : Site n) (fuel : Nat)
    (survives : Survives (place keys s x fuel) z) : z=x ∨ Present s.buckets z := by
  induction fuel generalizing s x with
  | zero => simpa [Survives,place,eq_comm] using survives
  | succ fuel ih =>
    by_cases fits : s.forest.degree.get x<b
    · let i : Fin b := ⟨s.forest.degree.get x,fits⟩
      cases row : s.buckets.get i with
      | none =>
        have found : Present (slot s.buckets i (some x)) z := by
          simpa [Survives,place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,row] using survives
        simpa [eq_comm] using slot_origin found
      | some y =>
        let both := pair keys x y
        let next : State n b := ⟨linkRoots s.forest both.2 both.1,slot s.buckets i none⟩
        have tail : Survives (place keys next both.1 fuel) z := by
          simpa [Survives,place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,row,next,both]
            using survives
        rcases ih next both.1 tail with equal | old
        · rcases pair_origin keys x y with eq | eq
          · exact Or.inl (equal.trans eq)
          · exact Or.inr ⟨i,(equal.trans eq).symm ▸ row⟩
        · rcases slot_origin old with lost | kept
          · cases lost
          · exact Or.inr kept
    · simpa [Survives,place,fits,eq_comm] using survives

theorem place_untouched (keys : Vector (Option W) n) (s : State n b) (x z : Site n) (fuel : Nat)
    (outside : z≠x) (unused : ¬Present s.buckets z) :
    let result := place keys s x fuel
    result.state.forest.live.get z=s.forest.live.get z ∧
      result.state.forest.parent.get z=s.forest.parent.get z := by
  induction fuel generalizing s x with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    by_cases fits : s.forest.degree.get x<b
    · let i : Fin b := ⟨s.forest.degree.get x,fits⟩
      cases hit : s.buckets.get i with
      | none => simp [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,hit]
      | some y =>
        let both := pair keys x y
        let next : State n b := ⟨linkRoots s.forest both.2 both.1,slot s.buckets i none⟩
        have other : z≠y := fun eq => unused ⟨i,eq.symm ▸ hit⟩
        have quiet : z≠both.1 ∧ z≠both.2 := by
          change z≠(pair keys x y).1 ∧ z≠(pair keys x y).2
          rcases pair_faces keys x y with eq | eq
          · simpa [eq] using And.intro outside other
          · simpa [eq] using And.intro other outside
        have empty : ¬Present next.buckets z := by
          intro loc
          rcases slot_origin loc with absurd | old
          · cases absurd
          · exact unused old
        have read := ih next both.1 quiet.1 empty
        have active : (linkRoots s.forest both.2 both.1).live.get z=s.forest.live.get z := rfl
        simpa [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,hit,next,both,quiet.2,active]
          using read
    · simp [place,fits]

theorem place_min (keys : Vector (Option W) n) (s : State n b) (x z : Site n) (fuel : Nat)
    (present : z=x ∨ Present s.buckets z) :
    ∃ v, Survives (place keys s x fuel) v ∧ NoLarger keys v z := by
  induction fuel generalizing s x z with
  | zero =>
    refine ⟨z,?_,NoLarger.refl keys z⟩
    simpa [Survives,place,eq_comm] using present
  | succ fuel ih =>
    by_cases fits : s.forest.degree.get x<b
    · let i : Fin b := ⟨s.forest.degree.get x,fits⟩
      cases row : s.buckets.get i with
      | none =>
        refine ⟨z,?_,NoLarger.refl keys z⟩
        have found : Present (slot s.buckets i (some x)) z := by
          rcases present with rfl | ⟨j,hj⟩
          · exact ⟨i,by simp⟩
          · have ne : i≠j := by rintro rfl; simp_all
            exact ⟨j,by simpa [ne] using hj⟩
        simpa [Survives,place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,row] using found
      | some y =>
        let both := pair keys x y
        let next : State n b := ⟨linkRoots s.forest both.2 both.1,slot s.buckets i none⟩
        have carry : ∃ a, (a=both.1 ∨ Present next.buckets a) ∧ NoLarger keys a z := by
          rcases present with equal | ⟨j,hj⟩
          · exact ⟨both.1,Or.inl rfl,equal.symm ▸ (pair_min keys x y).1⟩
          · by_cases same : i=j
            · subst j
              have equal : y=z := Option.some.inj (row.symm.trans hj)
              exact ⟨both.1,Or.inl rfl,equal ▸ (pair_min keys x y).2⟩
            · exact ⟨z,Or.inr ⟨j,by simpa [next,same] using hj⟩,NoLarger.refl keys z⟩
        obtain ⟨a,loc,below⟩ := carry
        obtain ⟨v,stay,least⟩ := ih next both.1 a loc
        refine ⟨v,?_,least.trans below⟩
        simpa [Survives,place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,row,next,both]
          using stay
    · refine ⟨z,?_,NoLarger.refl keys z⟩
      simpa [Survives,place,fits,eq_comm] using present

/-- Starting with more fuel than occupied slots, an extra root signifies a
degree outside the array, never exhaustion in a collision chain. -/
theorem extra_degree (keys : Vector (Option W) n) (s : State n b) (x z : Site n) (fuel : Nat)
    (enough : occupied s.buckets<fuel) (extra : (place keys s x fuel).extra=some z) :
    b ≤ (place keys s x fuel).state.forest.degree.get z := by
  induction fuel generalizing s x with
  | zero => omega
  | succ fuel ih =>
    by_cases fits : s.forest.degree.get x<b
    · let i : Fin b := ⟨s.forest.degree.get x,fits⟩
      cases row : s.buckets.get i with
      | none => simp [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,row] at extra
      | some y =>
        let both := pair keys x y
        let next : State n b := ⟨linkRoots s.forest both.2 both.1,slot s.buckets i none⟩
        have used := occupied_set s.buckets i none
        simp [row] at used
        have fuelLeft : occupied next.buckets<fuel := by
          change occupied (slot s.buckets i none)<fuel
          omega
        have over : (place keys next both.1 fuel).extra=some z := by
          simpa [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,row,next,both] using extra
        simpa [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,row,next,both]
          using ih next both.1 fuelLeft over
    · have same : z=x := by simpa [place,fits,eq_comm] using extra
      subst z
      simpa [place,fits] using Nat.le_of_not_gt fits

structure Batch (n b : Nat) where
  state : State n b
  extra : List (Site n)
  links : Nat

/-- Scan each supplied root once. A collision loop continues only while an
actual link removes an occupied bucket. -/
def collect (keys : Vector (Option W) n) (s : State n b) : List (Site n) → Batch n b
  | [] => ⟨s,[],0⟩
  | x::xs =>
    let first := place keys s x (b+1)
    let tail := collect keys first.state xs
    ⟨tail.state,first.extra.toList++tail.extra,first.links+tail.links⟩

private theorem extra_length (o : Option (Site n)) : o.toList.length = (if o.isSome then 1 else 0) := by
  cases o <;> rfl

theorem collect_count (keys : Vector (Option W) n) (s : State n b) (roots : List (Site n)) :
    let result := collect keys s roots
    result.links + occupied result.state.buckets + result.extra.length =
      occupied s.buckets+roots.length := by
  induction roots generalizing s with
  | nil => simp [collect]
  | cons x xs ih =>
    have one := place_count keys s x (b+1)
    have rest := ih (place keys s x (b+1)).state
    simp only [collect,List.length_append,List.length_cons,extra_length]
    dsimp only at one rest
    omega

theorem collect_min (keys : Vector (Option W) n) (s : State n b) (roots : List (Site n)) (z : Site n)
    (present : z∈roots ∨ Present s.buckets z) :
    let result := collect keys s roots
    ∃ v, (v∈result.extra ∨ Present result.state.buckets v) ∧ NoLarger keys v z := by
  induction roots generalizing s z with
  | nil => exact ⟨z,by simpa [collect] using present,NoLarger.refl keys z⟩
  | cons x xs ih =>
    let first := place keys s x (b+1)
    by_cases later : z∈xs
    · obtain ⟨v,whereIn,lv⟩ := ih first.state z (Or.inl later)
      exact ⟨v,by simpa [collect,first,List.mem_append,or_assoc] using Or.inr whereIn,lv⟩
    · have prior : z=x ∨ Present s.buckets z := by simpa [later] using present
      obtain ⟨u,whereIn,lu⟩ := place_min keys s x z (b+1) prior
      rcases whereIn with extra | inside
      · refine ⟨u,Or.inl ?_,lu⟩
        simp [collect,extra]
      · obtain ⟨v,whereFinal,lv⟩ := ih first.state u (Or.inr inside)
        exact ⟨v,by simpa [collect,first,List.mem_append,or_assoc] using Or.inr whereFinal,lv.trans lu⟩

theorem collect_untouched (keys : Vector (Option W) n) (s : State n b) (roots : List (Site n)) (z : Site n)
    (outside : z∉roots) (unused : ¬Present s.buckets z) :
    let result := collect keys s roots
    result.state.forest.live.get z=s.forest.live.get z ∧
      result.state.forest.parent.get z=s.forest.parent.get z := by
  induction roots generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have other : z≠x := fun eq => outside (List.mem_cons.mpr (Or.inl eq))
    let first := place keys s x (b+1)
    have openSlot : ¬Present first.state.buckets z := by
      intro loc
      exact (place_origin keys s x z (b+1) (Or.inr loc)).elim other unused
    have read := place_untouched keys s x z (b+1) other unused
    have finish := ih first.state (fun mem => outside (List.mem_cons_of_mem x mem)) openSlot
    exact ⟨finish.1.trans read.1,finish.2.trans read.2⟩

theorem collect_roots (keys : Vector (Option W) n) (s : State n b) (roots : List (Site n))
    (valid : ValidBuckets s) (unique : roots.Nodup)
    (ready : ∀ x∈roots, Root s.forest x ∧ ¬Present s.buckets x) :
    let result := collect keys s roots
    ValidBuckets result.state ∧ ∀ v∈result.extra, Root result.state.forest v := by
  induction roots generalizing s with
  | nil => exact ⟨valid,by simp [collect]⟩
  | cons x xs ih =>
    obtain ⟨fresh,tailUnique⟩ := List.nodup_cons.mp unique
    obtain ⟨root,unused⟩ := ready x (by simp)
    let first := place keys s x (b+1)
    obtain ⟨buckets,extra⟩ := place_roots keys s x (b+1) valid root unused
    have later : ∀ y∈xs, Root first.state.forest y ∧ ¬Present first.state.buckets y := by
      intro y mem
      have diff : y≠x := fun eq => fresh (eq ▸ mem)
      obtain ⟨was,nope⟩ := ready y (List.mem_cons_of_mem x mem)
      have reads := place_untouched keys s x y (b+1) diff nope
      refine ⟨⟨reads.1.trans was.1,reads.2.trans was.2⟩,?_⟩
      intro found
      exact (place_origin keys s x y (b+1) (Or.inr found)).elim diff nope
    obtain ⟨finished,stillRoot⟩ := ih first.state buckets tailUnique later
    refine ⟨finished,?_⟩
    intro v mem
    have cases : v∈first.extra.toList ∨ v∈(collect keys first.state xs).extra := by
      simpa only [collect,first,List.mem_append] using mem
    rcases cases with early | next
    · have hit : first.extra=some v := by simpa using early
      obtain ⟨now,openSlot⟩ := extra v hit
      have outside : v∉xs := by
        intro inTail
        have diff : v≠x := fun eq => fresh (eq ▸ inTail)
        have old := (ready v (List.mem_cons_of_mem x inTail)).2
        exact (place_origin keys s x v (b+1) (Or.inl hit)).elim diff old
      have reads := collect_untouched keys first.state xs v outside openSlot
      exact ⟨reads.1.trans now.1,reads.2.trans now.2⟩
    · exact stillRoot v next

def consolidate (keys : Vector (Option W) n) (forest : Forest n) (capacity : Nat) : Batch n capacity :=
  collect keys ⟨forest,Vector.replicate capacity none⟩ (readRow forest forest.firstRoot n)

theorem consolidate_count (keys : Vector (Option W) n) (forest : Forest n) (capacity : Nat) :
    let result := consolidate keys forest capacity
    result.links + occupied result.state.buckets + result.extra.length =
      (readRow forest forest.firstRoot n).length := by
  have zero : occupied (Vector.replicate capacity none : Buckets n capacity)=0 := by
    simp [occupied,Vector.get]
  simpa only [consolidate,zero,Nat.zero_add] using
    collect_count keys ⟨forest,Vector.replicate capacity none⟩ (readRow forest forest.firstRoot n)

theorem consolidate_roots (keys : Vector (Option W) n) (forest : Forest n) (capacity : Nat)
    (unique : (readRow forest forest.firstRoot n).Nodup)
    (liveRoot : ∀ x∈readRow forest forest.firstRoot n, Root forest x) :
    let result := consolidate keys forest capacity
    ValidBuckets result.state ∧ ∀ v∈result.extra, Root result.state.forest v := by
  refine collect_roots keys ⟨forest,Vector.replicate capacity none⟩ _ ?_ unique ?_
  · intro i x row
    simp [Vector.get] at row
  · intro x mem
    refine ⟨liveRoot x mem,?_⟩
    rintro ⟨i,row⟩
    simp [Vector.get] at row

/-- The final scan examines only the degree slots and any reported extra
roots. It never scans all handle addresses. -/
def Batch.candidates (result : Batch n b) : List (Site n) :=
  result.extra ++ result.state.buckets.toList.filterMap id

theorem Batch.candidates_mem (result : Batch n b) (x : Site n) :
    x∈result.candidates ↔ x∈result.extra ∨ Present result.state.buckets x := by
  rw [Batch.candidates,List.mem_append]
  apply or_congr Iff.rfl
  constructor
  · intro h
    obtain ⟨entry,mem,eq⟩ := List.mem_filterMap.mp h
    change entry=some x at eq
    subst entry
    obtain ⟨i,hi,row⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp mem)
    exact ⟨⟨i,hi⟩,row⟩
  · rintro ⟨i,row⟩
    exact List.mem_filterMap.mpr ⟨some x,Vector.mem_toList_iff.mpr
      (Vector.mem_iff_getElem.mpr ⟨i.val,i.isLt,row⟩),rfl⟩

def best (keys : Vector (Option W) n) : List (Site n) → Option (Site n)
  | [] => none
  | x::xs =>
    match best keys xs with
    | none => some x
    | some y => some (pair keys x y).1

theorem best_spec (keys : Vector (Option W) n) (xs : List (Site n)) :
    match best keys xs with
    | none => xs=[]
    | some v => v∈xs ∧ ∀ x∈xs, NoLarger keys v x := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases pick : best keys xs with
    | none =>
      have empty : xs=[] := by simpa [pick] using ih
      subst xs
      simp [best,NoLarger.refl]
    | some y =>
      have tail : y∈xs ∧ ∀ x∈xs, NoLarger keys y x := by simpa [pick] using ih
      simp only [best,pick]
      refine ⟨?_,?_⟩
      · rcases pair_origin keys x y with left | right
        · exact List.mem_cons.mpr (Or.inl left)
        · exact List.mem_cons.mpr (Or.inr (right.symm ▸ tail.1))
      · intro u mem
        rcases List.mem_cons.mp mem with eq | loc
        · exact eq.symm ▸ (pair_min keys x y).1
        · exact (pair_min keys x y).2.trans (tail.2 u loc)

def Batch.minimum (keys : Vector (Option W) n) (result : Batch n b) : Option (Site n) :=
  best keys result.candidates

theorem consolidate_minimum (keys : Vector (Option W) n) (forest : Forest n) (capacity : Nat)
    (unique : (readRow forest forest.firstRoot n).Nodup)
    (liveRoot : ∀ x∈readRow forest forest.firstRoot n, Root forest x)
    (x : Site n) (mem : x∈readRow forest forest.firstRoot n) :
    let result := consolidate keys forest capacity
    ∃ v, result.minimum keys=some v ∧ Root result.state.forest v ∧ NoLarger keys v x := by
  intro result
  obtain ⟨candidate,found,lower⟩ := collect_min keys ⟨forest,Vector.replicate capacity none⟩ _ x (Or.inl mem)
  have inList : candidate∈result.candidates := (result.candidates_mem candidate).mpr found
  have roots := consolidate_roots keys forest capacity unique liveRoot
  have checked := best_spec keys result.candidates
  cases picked : best keys result.candidates with
  | none =>
    have noneFound : result.candidates=[] := by simpa [picked] using checked
    simp [noneFound] at inList
  | some y =>
    have good : y∈result.candidates ∧ ∀ v∈result.candidates, NoLarger keys y v := by
      simpa [picked] using checked
    refine ⟨y,picked,?_,(good.2 candidate inList).trans lower⟩
    rcases (result.candidates_mem y).mp good.1 with extra | ⟨i,row⟩
    · exact roots.2 y extra
    · exact (roots.1 i y row).1

end Order

end UndirectedSSSP.HeapConsolidation
