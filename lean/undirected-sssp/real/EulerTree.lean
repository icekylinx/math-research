import MSTTreeBuilder
import RMQSize

/-! Euler visits on the actual numbered rooted tree. The join appends a child
subtree at the root of the left tree. The materializer uses a difference list
and computes the physical root handle once at each join. -/
namespace UndirectedSSSP.EulerTree
open MSTTreeBuilder (Named Good)
variable {n m : Nat}
abbrev V (n : Nat) := Fin n
abbrev Entry (n : Nat) := V n × Int

def extent : Named n m → Nat
  | .vertex _ => 1
  | .join l _ r => extent l+extent r+1

@[simp] theorem extent_pos (t : Named n m) : 0<extent t := by cases t <;> simp [extent]

def visit : Named n m → Int → Nat → Entry n
  | .vertex v,h,_ => (v,h)
  | .join l _ r,h,i => if i<extent l then visit l h i else
    if i<extent l+extent r then visit r (h+1) (i-extent l) else (l.root,h)

def entries : Named n m → Int → List (Entry n)
  | .vertex v,h => [(v,h)]
  | .join l _ r,h => entries l h ++ entries r (h+1) ++ [(l.root,h)]

def compile : Named n m → Int → V n × (List (Entry n) → List (Entry n))
  | .vertex v,h => (v,fun tail => (v,h)::tail)
  | .join l _ r,h =>
    let left := compile l h
    let right := compile r (h+1)
    (left.1,fun tail => left.2 (right.2 ((left.1,h)::tail)))

theorem materializes (t : Named n m) (h : Int) :
    (compile t h).1=t.root ∧ ∀ tail, (compile t h).2 tail=entries t h++tail := by
  induction t generalizing h with
  | vertex v => simp [compile,Named.root,entries]
  | join l d r il ir => simp [compile,(il h).1,(il h).2,(ir (h+1)).2,Named.root,entries,List.append_assoc]

@[simp] theorem length (t : Named n m) (h : Int) : (entries t h).length=extent t := by
  induction t generalizing h with
  | vertex v => simp [extent,entries]
  | join l d r il ir => simp [extent,entries,il,ir,Nat.add_assoc]

theorem at_index (t : Named n m) (h : Int) (i : Nat) (ok : i<extent t) :
    (entries t h)[i]'(by simpa using ok) = visit t h i := by
  induction t generalizing h i with
  | vertex v =>
    have : i=0 := by simpa [extent] using ok
    subst i; rfl
  | join l d r il ir =>
    simp only [entries,List.append_assoc,visit]
    by_cases a : i<extent l
    · rw [if_pos a,List.getElem_append_left (by simpa using a),il _ _ a]
    · rw [if_neg a,List.getElem_append_right (by simp;omega)]
      simp only [length]
      by_cases b : i<extent l+extent r
      · rw [if_pos b,List.getElem_append_left (by simp;omega),ir _ _ (by omega)]
      · rw [if_neg b,List.getElem_append_right (by simp;omega)]
        simp only [length]
        have ix : i-extent l-extent r=0 := by simp only [extent] at ok;omega
        simp [ix]

theorem first (t : Named n m) (h : Int) : visit t h 0=(t.root,h) := by
  induction t generalizing h with
  | vertex => rfl
  | join l d r il ir => simp [visit,Named.root,il]

theorem last (t : Named n m) (h : Int) : visit t h (extent t-1)=(t.root,h) := by
  cases t with
  | vertex => rfl
  | join l d r => simp [visit,extent,Named.root]

theorem inside (t : Named n m) (h : Int) (i : Nat) :
    (visit t h i).1∈t.sites ∧ h≤(visit t h i).2 ∧ ((visit t h i).2=h → (visit t h i).1=t.root) := by
  induction t generalizing h i with
  | vertex v => simp [visit,Named.sites,Named.root]
  | join l d r il ir =>
    simp only [visit,Named.sites,Named.root]
    split
    · obtain ⟨whereAt,low,atRoot⟩ := il h i
      exact ⟨Finset.mem_union_left _ whereAt,low,atRoot⟩
    · split
      · obtain ⟨whereAt,low,_⟩ := ir (h+1) (i-extent l)
        exact ⟨Finset.mem_union_right _ whereAt,by omega,by omega⟩
      · exact ⟨Finset.mem_union_left _ (MSTTreeBuilder.root_mem l),by rfl,fun _ => rfl⟩

theorem unit (t : Named n m) (h : Int) : SignBlocks.UnitSteps (fun i => (visit t h i).2) (extent t) := by
  induction t generalizing h with
  | vertex v => intro i lim; simp [extent] at lim
  | join l d r il ir =>
    intro i lim
    simp only [extent] at lim
    by_cases small : i+1<extent l
    · simpa [visit,small,show i<extent l by omega] using il h i small
    by_cases seam : i+1=extent l
    · have a := extent_pos l
      have b := extent_pos r
      have prev : i=extent l-1 := by omega
      simp [visit,show i<extent l by omega,seam,show extent l<extent l+extent r by omega,
        first,prev,last,show extent l-1+1=extent l by omega]
    by_cases within : i+1<extent l+extent r
    · have now : extent l≤i := by omega
      have yes : i<extent l+extent r := by omega
      have z := ir (h+1) (i-extent l) (by omega)
      simpa only [visit,if_neg small,if_neg (show ¬i<extent l by omega),if_pos within,if_pos yes,
        show i+1-extent l=(i-extent l)+1 by omega] using z
    · have a := extent_pos r
      have now : extent l≤i := by omega
      have old : i<extent l+extent r := by omega
      simp [visit,show ¬i<extent l by omega,small,within,old,show i-extent l=extent r-1 by omega,last]

end UndirectedSSSP.EulerTree
