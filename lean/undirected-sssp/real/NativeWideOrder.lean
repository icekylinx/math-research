import NativeWideBlocks
import LocalPlacement

/-! Ordinary planning rows that preserve the physical shell bottom can be
traversed backwards in the same memory state at the very same edge price. -/
noncomputable section
namespace UndirectedSSSP.NativeWideOrder
open LocalCopies
open scoped NNReal
open OriginalSSSP (Edges)
variable {n m : Nat} (g : Mesh n)

def bottom (x : Fin n) (t : Nat) : ℝ := g.bottom (g.component x)*g.factor^t

def score (c : Copy n) : ℝ :=
  if g.radius c.site = 0 then 0 else bottom g c.site (memory g c)

theorem fits_self (c : Copy n) : fits g c.phase c.site (memory g c) := by
  obtain ⟨x,p,b⟩ := c
  cases p <;> cases b <;> simp [memory,fits]
  omega

theorem addr_self (c : Copy n) (valid : legal g c) :
    address g c.phase c.site (memory g c)=c := by
  obtain ⟨x,p,b⟩ := c
  cases p <;> cases b <;> simp_all [legal,address,memory]
  omega

private theorem positive (x : Fin n) (t : Nat) : 0< bottom g x t :=
  mul_pos (g.basePositive _) (pow_pos (zero_lt_one.trans_le g.one) _)

private theorem monotone (x : Fin n) : Monotone (bottom g x) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.one h) (g.basePositive _).le

private theorem strict (one : 1<g.factor) (x : Fin n) : StrictMono (bottom g x) :=
  fun _ _ h => mul_lt_mul_of_pos_left (pow_lt_pow_right₀ one h) (g.basePositive _)

private theorem next_bottom (x : Fin n) (t : Nat) :
    bottom g x (t+1)=bottom g x t*g.factor := by simp [bottom,pow_succ,mul_assoc]

private theorem native_bounds (x : Fin n) (pos : 0<g.radius x) :
    bottom g x (g.level x)≤g.radius x ∧ g.radius x < bottom g x (g.level x)*g.factor :=
  ⟨g.lower x pos,by rw [←next_bottom]; exact g.upper x pos⟩

private theorem memory_bounds (c : Copy n) (pos : 0<g.radius c.site) :
    g.radius c.site < score g c*g.factor^2 ∧ score g c ≤ g.radius c.site*g.factor := by
  have f := fits_self g c
  have tight := native_bounds g c.site pos
  have left : g.level c.site ≤ memory g c+1 := by cases h : c.phase <;> simp [fits,h] at f <;> omega
  have right : memory g c ≤ g.level c.site+1 := by cases h : c.phase <;> simp [fits,h] at f <;> omega
  have hk := zero_lt_one.trans_le g.one
  rw [score,ite_eq_right (ne_of_gt pos)]
  constructor
  · apply tight.2.trans_le
    calc
      _ ≤ bottom g c.site (memory g c+1)*g.factor :=
        mul_le_mul_of_nonneg_right (monotone g c.site left) hk.le
      _ = _ := by rw [next_bottom]; ring
  · exact (monotone g c.site right).trans (by rw [next_bottom]; gcongr; exact tight.1)

theorem near_symm {x y : Fin n} (h : near g x y) : near g y x :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩

theorem advance_spec {c d : Copy n} {y : Fin n} (h : advance g false c y=some d) :
    legal g c ∧ direction g c.phase c.site y ∧ fits g c.phase y (nextMemory g c y) ∧
      d=address g c.phase y (nextMemory g c y) := by
  unfold advance at h
  split at h
  · simp only [Bool.false_eq_true,ite_false] at h
    split at h
    · rename_i test
      exact ⟨by assumption,test.1,test.2,(Option.some.inj h).symm⟩
    · contradiction
  · contradiction

private theorem native_zero {c : Copy n} (valid : legal g c) (z : g.radius c.site=0) :
    c=native c.site c.phase := by
  have noAdj : c.adjacent=false := valid.elim id (fun h => False.elim ((ne_of_gt h.1) z))
  obtain ⟨x,p,b⟩ := c
  cases b <;> simp_all [native]

private theorem reverse_near {c d : Copy n} {y : Fin n} (a : advance g false c y=some d)
    (close : near g c.site y) (same : memory g c=memory g d) :
    advance g false d c.site=some c := by
  obtain ⟨legalC,_,fit,rfl⟩ := advance_spec g a
  let t := nextMemory g c y
  have targetLegal : legal g (address g c.phase y t) :=
    address_legal g fit (fun z => False.elim ((ne_of_gt close.2.1) z))
  have mem : memory g (address g c.phase y t)=memory g c := same.symm
  have old := fits_self g c
  have merged : merge c.phase (memory g c) (g.level c.site)=memory g c := by
    cases p : c.phase <;> simp only [p,fits] at old <;> simp [merge,old.1]
  have next : nextMemory g (address g c.phase y t) c.site=memory g c := by
    unfold nextMemory
    change (if near g y c.site then merge c.phase (memory g (address g c.phase y t)) (g.level c.site) else _) = _
    rw [ite_eq_left (near_symm g close),mem]
    exact merged
  have dir : direction g (address g c.phase y t).phase y c.site := .inl (near_symm g close)
  change advance g false (address g c.phase y t) c.site=some c
  simp only [advance,ite_eq_left targetLegal,Bool.false_eq_true,ite_false,next]
  rw [ite_eq_left ⟨dir,old⟩]
  exact congrArg some (addr_self g c legalC)

private theorem far_down {es : Edges n m} {mac : Fin m → Bool} (names : LocalPlacement.NamesNear es g mac)
    {x y : Fin n} {i : Fin m} (edge : LocalArms.Uses es x i y) (radial : mac i=false)
    (far : ¬near g x y) (desc : g.radius y≤g.radius x) :
    (g.radius x=0 ∧ g.radius y=0) ∨ g.factor^2*g.radius y<g.radius x := by
  have nonneg := g.nonnegative y
  by_cases low : g.radius y=0
  · by_cases high : g.radius x=0
    · exact .inl ⟨high,low⟩
    · exact .inr (by rw [low,mul_zero]; exact lt_of_le_of_ne (g.nonnegative x) (Ne.symm high))
  · right
    by_contra! bad
    have p := lt_of_le_of_ne nonneg (Ne.symm low)
    have p' := p.trans_le desc
    have factor : 1 ≤ g.factor^2 := one_le_pow₀ g.one
    have other := desc.trans (le_mul_of_one_le_left p'.le factor)
    exact far ⟨p',p,names edge radial p' p bad other,bad,other⟩

private theorem down_price {c : Copy n} {y : Fin n}
    (gap : g.factor^2*g.radius y<g.radius c.site) :
    score g (native y .inward)<score g c := by
  have xp := (mul_nonneg (sq_nonneg _) (g.nonnegative _)).trans_lt gap
  by_cases z : g.radius y=0
  · simpa [score,native,z,xp.ne'] using positive g c.site (memory g c)
  · have yp := lt_of_le_of_ne (g.nonnegative _) (Ne.symm z)
    have coef := pow_pos (zero_lt_one.trans_le g.one) 2
    have cmp := gap.trans (memory_bounds g c xp).1
    have lt : g.radius y < score g c := by
      apply (mul_lt_mul_iff_left₀ coef).mp
      simpa only [mul_comm (g.radius y)] using cmp
    exact (by simpa [score,native,z,memory] using (native_bounds g y yp).1 :
      score g (native y .inward) ≤ g.radius y) |>.trans_lt lt

private theorem up_price {c : Copy n} {y : Fin n}
    (gap : g.factor^2*g.radius c.site<g.radius y) :
    score g c<score g (native y .outward) := by
  have yp := (mul_nonneg (sq_nonneg _) (g.nonnegative _)).trans_lt gap
  have hk := zero_lt_one.trans_le g.one
  have upper := (native_bounds g y yp).2
  by_cases z : g.radius c.site=0
  · simpa [score,native,memory,z,yp.ne'] using positive g y (g.level y)
  · have xp := lt_of_le_of_ne (g.nonnegative _) (Ne.symm z)
    have cmp : score g c*g.factor < bottom g y (g.level y)*g.factor := calc
      _ ≤ (g.radius c.site*g.factor)*g.factor := mul_le_mul_of_nonneg_right (memory_bounds g c xp).2 hk.le
      _ = g.factor^2*g.radius c.site := by ring
      _ < _ := gap.trans upper
    have lt := (mul_lt_mul_iff_left₀ hk).mp cmp
    simpa only [score,native,memory,yp.ne',ite_false,Bool.false_eq_true] using lt

private theorem reverse_zero {c d : Copy n} {y : Fin n} (a : advance g false c y=some d)
    (zx : g.radius c.site=0) (zy : g.radius y=0) : advance g false d c.site=some c := by
  obtain ⟨valid,_,_,rfl⟩ := advance_spec g a
  have far : ¬near g c.site y := fun h => (ne_of_gt h.1) zx
  have back : ¬near g y c.site := fun h => (ne_of_gt h.1) zy
  have dir : direction g c.phase y c.site := by
    right
    cases c.phase <;> simp [zx,zy]
  have fit : fits g c.phase c.site (g.level c.site) := by cases c.phase <;> simp [fits]
  have old := native_zero g valid zx
  have dest : address g c.phase y (nextMemory g c y)=native y c.phase := by
    simp [nextMemory,far,address,native]
  rw [dest]
  have ok := native_legal g y c.phase
  simp only [advance,ite_eq_left ok,Bool.false_eq_true,ite_false]
  change (if direction g c.phase y c.site ∧ fits g c.phase c.site (nextMemory g (native y c.phase) c.site)
    then some (address g c.phase c.site (nextMemory g (native y c.phase) c.site)) else none)=some c
  simp [nextMemory,native,back,dir,fit,address]
  exact old.symm

def rank (c : Copy n) : Lex (Nat × ℝ) :=
  match c.phase with
  | .inward => toLex (0,-score g c)
  | .outward => toLex (1,score g c)

private theorem phase (c : Copy n) (y : Fin n) {d : Copy n} (step : advance g false c y=some d) :
    d.phase=c.phase ∧ d.site=y := by
  rw [(advance_spec g step).2.2.2]
  exact ⟨rfl,rfl⟩

/-- Strict progress in a phase, or an equal-rank step that admits the
geometric reverse with exactly the same numbered incidence. -/
theorem ordinary {es : Edges n m} {mac : Fin m → Bool} (names : LocalPlacement.NamesNear es g mac)
    (one : 1<g.factor) {c d : Copy n} {y : Fin n} {i : Fin m}
    (edge : LocalArms.Uses es c.site i y) (radial : mac i=false)
    (step : advance g false c y=some d) :
    rank g c < rank g d ∨ (rank g c=rank g d ∧ advance g false d c.site=some c) := by
  have hd := phase g c y step
  obtain ⟨_,dir,fit,dest⟩ := advance_spec g step
  have remembered : memory g d=nextMemory g c y := by rw [dest]; exact address_exact g fit
  by_cases close : near g c.site y
  · have costC : score g c=bottom g c.site (memory g c) := by simp [score,close.1.ne']
    have costD : score g d=bottom g c.site (memory g d) := by
      simp [score,hd.2,close.2.1.ne',bottom,close.2.2.1]
    by_cases eq : memory g c=memory g d
    · right
      exact ⟨by simp [rank,hd.1,costC,costD,eq],reverse_near g step close eq⟩
    · left
      cases mode : c.phase
      · have le : memory g d ≤ memory g c := by
          rw [remembered,nextMemory,ite_eq_left close,mode]; exact min_le_left _ _
        have cheaper := strict g one c.site (lt_of_le_of_ne le (Ne.symm eq))
        simp only [rank,mode,hd.1,costC,costD]
        exact Prod.Lex.right _ (neg_lt_neg cheaper)
      · have le : memory g c ≤ memory g d := by
          rw [remembered,nextMemory,ite_eq_left close,mode]; exact le_max_left _ _
        simp only [rank,mode,hd.1,costC,costD]
        exact Prod.Lex.right _ (strict g one c.site (lt_of_le_of_ne le eq))
  · have nativeD : d=native y c.phase := by rw [dest]; simp [nextMemory,close,address,native]
    have zeroCase (zx : g.radius c.site=0) (zy : g.radius y=0) :
        rank g c=rank g d ∧ advance g false d c.site=some c := by
      exact ⟨by simp [rank,hd.1,score,hd.2,zx,zy],reverse_zero g step zx zy⟩
    cases mode : c.phase
    · have desc : g.radius y≤g.radius c.site := by simpa [direction,mode,close] using dir
      rcases far_down g names edge radial close desc with ⟨zx,zy⟩ | gap
      · exact .inr (zeroCase zx zy)
      · left
        have cheap := down_price g gap
        simp only [rank,mode,nativeD]
        exact Prod.Lex.right _ (neg_lt_neg cheap)
    · have asc : g.radius c.site≤g.radius y := by simpa [direction,mode,close] using dir
      rcases far_down g names edge.reverse radial (fun r => close (near_symm g r)) asc with ⟨zy,zx⟩ | gap
      · exact .inr (zeroCase zx zy)
      · left
        have cheap := up_price g gap
        simp only [rank,mode,nativeD]
        exact Prod.Lex.right _ cheap


variable {es : Edges n m} {mac : Fin m → Bool}

private theorem scatter_shape {i : Fin m} {x y : Fin n} {a : Arc n m} (found : a∈scatter g mac i x y) :
    a.id=some i ∧ a.tail.site=x ∧ advance g (mac i) a.tail y=some a.head := by
  obtain ⟨z,member,h⟩ := List.mem_filterMap.mp found
  cases eq : advance g (mac i) z y with
  | none => simp [eq] at h
  | some d =>
    simp [eq] at h
    subst a
    exact ⟨rfl,(copies_mem _ _).mp member,eq⟩

private theorem turn_rank {a : Arc n m} (found : a∈switches g) : rank g a.tail<rank g a.head := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp found
  obtain ⟨z,_,eq⟩ := List.mem_filterMap.mp h
  split at eq
  · rename_i test
    cases eq
    simp only [rank,test.1,native]
    exact Prod.Lex.left _ _ (by decide : (0:Nat)<1)
  · contradiction

def reverse (a : Arc n m) : Arc n m := ⟨a.head,a.id,a.tail⟩

theorem row_order (names : LocalPlacement.NamesNear es g mac) (one : 1<g.factor)
    {a : Arc n m} (found : a∈NativeWideBlocks.bank es g mac) (radial : NativeWideBlocks.reset mac a=false) :
    rank g a.tail<rank g a.head ∨
      (rank g a.tail=rank g a.head ∧ reverse a∈NativeWideBlocks.bank es g mac) := by
  rcases List.mem_append.mp found with row | turn
  · obtain ⟨i,_,sc⟩ := List.mem_flatMap.mp row
    have fromScatter {x y : Fin n} (inc : LocalArms.Uses es x i y)
        (got : a∈scatter g mac i x y) :
        rank g a.tail<rank g a.head ∨
          (rank g a.tail=rank g a.head ∧ reverse a∈NativeWideBlocks.bank es g mac) := by
      obtain ⟨id,src,step⟩ := scatter_shape g got
      have cheap : mac i=false := by simpa [NativeWideBlocks.reset,id] using radial
      rw [cheap] at step
      have head := (phase g _ _ step).2
      obtain strict | ⟨equal,back⟩ := ordinary g names one (src ▸ inc) cheap step
      · exact .inl strict
      · right
        refine ⟨equal,List.mem_append_left _ ?_⟩
        change ⟨a.head,a.id,a.tail⟩ ∈ rows es g mac
        rw [id]
        apply original_row (y:=a.tail.site)
        · rw [head,src]; exact inc.reverse
        · rwa [cheap]
    rcases List.mem_append.mp sc with f | r
    · exact fromScatter ⟨es.get i,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩ f
    · exact fromScatter ⟨es.get i,rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩ r
  · exact .inl (turn_rank g turn)

variable (es mac) (admit : ℝ≥0 → Bool)

abbrev filtered := NativeWideBlocks.ordinary es g mac (fun a => admit (NativeWideBlocks.price es a))
abbrev Step := NativeWideBlocks.Step es g mac (fun a => admit (NativeWideBlocks.price es a))

/-- A symmetric step retains the original number, including at a tied price. -/
def Both (x y : Copy n) : Prop :=
  ∃ a∈filtered g es mac admit,a.tail=x ∧ a.head=y ∧ reverse a∈filtered g es mac admit

variable {es mac admit}

theorem paid_order (names : LocalPlacement.NamesNear es g mac) (one : 1<g.factor)
    {x y : Copy n} (step : Step g es mac admit x y) :
    rank g x < rank g y ∨ (rank g x=rank g y ∧ Both g es mac admit x y) := by
  obtain ⟨a,h,rfl,rfl⟩ := step
  obtain ⟨built,test⟩ := List.mem_filter.mp h
  obtain ⟨keep,price⟩ := Bool.and_eq_true_iff.mp test
  have radial := Bool.not_eq_true' _ |>.mp keep
  rcases row_order g names one built radial with s | ⟨eq,back⟩
  · exact .inl s
  · exact .inr ⟨eq,a,h,rfl,rfl,List.mem_filter.mpr ⟨back,by exact test⟩⟩

private theorem path_le (names : LocalPlacement.NamesNear es g mac) (one : 1<g.factor)
    {x y : Copy n} (p : Bottleneck.Path (Step g es mac admit) x y) : rank g x≤rank g y := by
  induction p with
  | nil => rfl
  | cons first _ ih =>
    rcases paid_order g names one first with s | ⟨eq,_⟩
    · exact s.le.trans ih
    · exact eq.le.trans ih

private theorem same_path (names : LocalPlacement.NamesNear es g mac) (one : 1<g.factor)
    {x y : Copy n} (p : Bottleneck.Path (Step g es mac admit) x y) (eq : rank g x=rank g y) :
    Bottleneck.Path (Both g es mac admit) x y := by
  induction p with
  | nil => exact .nil _
  | cons first rest ih =>
    have le := path_le g names one rest
    rcases paid_order g names one first with s | ⟨tie,back⟩
    · exact False.elim ((ne_of_lt (s.trans_le le)) eq)
    · exact .cons back (ih (tie.symm.trans eq))

/-- At any threshold, the actual macro-free SCC is connected using only
reversible individual rows. This also applies at price zero. -/
theorem block_iff (names : LocalPlacement.NamesNear es g mac) (one : 1<g.factor) (x y : Copy n) :
    NativeWideBlocks.position es g mac (fun a => admit (NativeWideBlocks.price es a)) x =
    NativeWideBlocks.position es g mac (fun a => admit (NativeWideBlocks.price es a)) y ↔
      Bottleneck.Path (Both g es mac admit) x y := by
  rw [NativeWideBlocks.exact_classes]
  constructor
  · rintro ⟨p,q⟩
    exact same_path g names one p (le_antisymm (path_le g names one p) (path_le g names one q))
  · intro p
    induction p with
    | nil => exact ⟨.nil _,.nil _⟩
    | cons first _ ih =>
      obtain ⟨a,mem,src,dst,rev⟩ := first
      exact ⟨.cons ⟨a,mem,src,dst⟩ ih.1,ih.2.append (.cons ⟨reverse a,rev,dst,src⟩ (.nil _))⟩


/-- One whole-bank SCC extraction suffices to mark the reversible rows
before processing any individual numerical thresholds. -/
theorem inside_iff (names : LocalPlacement.NamesNear es g mac) (one : 1<g.factor)
    {a : Arc n m} (found : a∈NativeWideBlocks.ordinary es g mac (fun _ => true)) :
    NativeWideBlocks.position es g mac (fun _ => true) a.tail =
      NativeWideBlocks.position es g mac (fun _ => true) a.head ↔
      reverse a∈NativeWideBlocks.ordinary es g mac (fun _ => true) := by
  have first : NativeWideBlocks.Step es g mac (fun _ => true) a.tail a.head := ⟨a,found,rfl,rfl⟩
  rw [NativeWideBlocks.exact_classes]
  constructor
  · rintro ⟨_,back⟩
    have order := path_le g (admit:=fun _ => true) names one back
    obtain ⟨built,test⟩ := List.mem_filter.mp found
    have cheap : NativeWideBlocks.reset mac a=false := by simpa using test
    rcases row_order g names one built cheap with strict | ⟨_,rev⟩
    · exact False.elim ((not_lt_of_ge order) strict)
    · exact List.mem_filter.mpr ⟨rev,test⟩
  · intro rev
    exact ⟨.cons first (.nil _),.cons ⟨reverse a,rev,rfl,rfl⟩ (.nil _)⟩

end UndirectedSSSP.NativeWideOrder
