import HeapDeleteMin

/-! Heap rows are represented by exact predecessor and successor links.
Removing a handle merges its two adjacent links. Prepending that handle to
another row splits the first link there. All other links keep their endpoints. -/
namespace UndirectedSSSP.HeapReadiness
open HandledHeap

variable {n : Nat}

abbrev Row (n : Nat) := Option (Site n)
abbrev Gap (n : Nat) := Option (Site n) × Option (Site n)

def rowHead (h : Forest n) : Row n → Option (Site n)
  | none => h.firstRoot
  | some x => h.firstChild.get x

def forward (h : Forest n) (row : Row n) : Option (Site n) → Option (Site n)
  | none => rowHead h row
  | some x => h.right.get x

def Reads (h : Forest n) (row : Row n) (edge : Gap n) : Prop :=
  forward h row edge.1=edge.2 ∧ ∀ y, edge.2=some y → h.left.get y=edge.1

def gaps (prev : Option (Site n)) : List (Site n) → List (Gap n)
  | [] => [(prev,none)]
  | x::xs => (prev,some x)::gaps (some x) xs

private def openGaps (prev : Option (Site n)) : List (Site n) → List (Gap n)
  | [] => []
  | x::xs => (prev,some x)::openGaps (some x) xs

private def last (prev : Option (Site n)) : List (Site n) → Option (Site n)
  | [] => prev
  | x::xs => last (some x) xs

private def afterFirst : List (Site n) → List (Gap n)
  | [] => []
  | x::xs => gaps (some x) xs

private theorem gaps_first (prev : Option (Site n)) (xs : List (Site n)) :
    gaps prev xs=(prev,xs.head?)::afterFirst xs := by
  cases xs <;> rfl

private theorem gaps_append (prev : Option (Site n)) (xs ys : List (Site n)) :
    gaps prev (xs++ys)=openGaps prev xs ++ gaps (last prev xs) ys := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [gaps,openGaps,last,ih]

private theorem detach_before (xs ys : List (Site n)) (x : Site n) :
    gaps none (xs++x::ys)=openGaps none xs ++
      (last none xs,some x)::(some x,ys.head?)::afterFirst ys := by
  rw [gaps_append]
  congr 1
  exact congrArg (List.cons (last none xs,some x)) (gaps_first (some x) ys)

private theorem detach_after (xs ys : List (Site n)) :
    gaps none (xs++ys)=openGaps none xs ++ (last none xs,ys.head?)::afterFirst ys := by
  rw [gaps_append,gaps_first]

private theorem gap_sources (prev : Option (Site n)) (xs : List (Site n)) :
    (gaps prev xs).map Prod.fst = prev::xs.map some := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [gaps,ih]

private theorem gap_targets (prev : Option (Site n)) (xs : List (Site n)) :
    (gaps prev xs).map Prod.snd = xs.map some ++ [none] := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [gaps,ih]

private theorem source_mem {xs : List (Site n)} {e : Gap n} (inRow : e∈gaps none xs)
    {x : Site n} (atSource : e.1=some x) : x∈xs := by
  have maps := List.mem_map.mpr ⟨e,inRow,atSource⟩
  simpa [gap_sources] using (maps : some x ∈ (gaps none xs).map Prod.fst)

private theorem target_mem {xs : List (Site n)} {e : Gap n} (inRow : e∈gaps none xs)
    {x : Site n} (atTarget : e.2=some x) : x∈xs := by
  have maps := List.mem_map.mpr ⟨e,inRow,atTarget⟩
  simpa [gap_targets] using (maps : some x ∈ (gaps none xs).map Prod.snd)

private theorem unique_sources {xs : List (Site n)} (unique : xs.Nodup) :
    ((gaps none xs).map Prod.fst).Nodup := by
  rw [gap_sources]
  exact List.nodup_cons.mpr ⟨by simp,unique.map (fun _ _ same => Option.some.inj same)⟩

private theorem unique_targets {xs : List (Site n)} (unique : xs.Nodup) :
    ((gaps none xs).map Prod.snd).Nodup := by
  rw [gap_targets]
  refine (unique.map (fun _ _ same => Option.some.inj same)).append (by simp) ?_
  intro x inMap inEnd
  have same : x=none := by simpa using inEnd
  simp [same] at inMap

private theorem outside_pair {A : Type*} {a b c : A} {xs ys : List A}
    (unique : (xs++b::c::ys).Nodup) (inRest : a∈xs++ys) : a≠b ∧ a≠c := by
  rcases List.mem_append.mp inRest with before | after
  · exact ⟨fun eq => unique.disjoint before (eq ▸ (by simp : b∈b::c::ys)),
      fun eq => unique.disjoint before (eq ▸ (by simp : c∈b::c::ys))⟩
  · have tail := unique.of_append_right
    exact ⟨fun eq => (List.nodup_cons.mp tail).1 (List.mem_cons_of_mem _ (eq ▸ after)),
      fun eq => (List.nodup_cons.mp (List.nodup_cons.mp tail).2).1 (eq ▸ after)⟩

/-- A concrete representation of every sibling row. Membership is equivalent
to a live handle with that parent; stored degrees are the exact row lengths. -/
structure Rows (h : Forest n) where
  row : Row n → List (Site n)
  unique : ∀ label, (row label).Nodup
  owns : ∀ label x, x∈row label ↔ h.live.get x=true ∧ h.parent.get x=label
  reads : ∀ label e, e∈gaps none (row label) → Reads h label e
  degree : ∀ p, h.degree.get p=(row (some p)).length

private def newHead (h : Forest n) (src dst : Row n) (x : Site n) (label : Row n) : Option (Site n) :=
  if label=dst then some x else if label=src ∧ h.left.get x=none then h.right.get x else rowHead h label

private def newNext (h : Forest n) (dst : Row n) (x a : Site n) : Option (Site n) :=
  if a=x then rowHead h dst else if h.left.get x=some a then h.right.get x else h.right.get a

private def newPrev (h : Forest n) (dst : Row n) (x y : Site n) : Option (Site n) :=
  if y=x then none else if rowHead h dst=some y then some x
    else if h.right.get x=some y then h.left.get x else h.left.get y

private structure Move (h h' : Forest n) (src dst : Row n) (x : Site n) : Prop where
  heads : ∀ label, rowHead h' label=newHead h src dst x label
  next : ∀ a, h'.right.get a=newNext h dst x a
  prev : ∀ y, h'.left.get y=newPrev h dst x y
  live : h'.live=h.live
  parent : ∀ y, h'.parent.get y=if y=x then dst else h.parent.get y
  degree : ∀ p, h'.degree.get p = if some p=src then h.degree.get p-1
    else if some p=dst then h.degree.get p+1 else h.degree.get p

private theorem cut_move (h : Forest n) (x p : Site n) : Move h (cut h x p) (some p) none x := by
  refine ⟨?_,?_,?_,rfl,cut_parent h x p,?_⟩
  · intro label
    cases label with
    | none => simp [rowHead,newHead,cut]
    | some a =>
      have read := (cut_links h x p a).2.2.1
      cases prev : h.left.get x <;> simpa [rowHead,newHead,prev] using read
  · intro a; exact (cut_links h x p a).2.1
  · intro y; exact (cut_links h x p y).1
  · intro a
    by_cases same : a=p
    · subst a; simpa using (cut_links h x p p).2.2.2
    · simpa [same] using (cut_links h x p a).2.2.2

private theorem link_move (h : Forest n) (x p : Site n) : Move h (linkRoots h x p) none (some p) x := by
  refine ⟨?_,?_,?_,rfl,linkRoots_parent h x p,?_⟩
  · intro label
    cases label with
    | none => cases prev : h.left.get x <;> simp [rowHead,newHead,linkRoots,prev]
    | some a => simpa [rowHead,newHead] using (linkRoots_links h x p a).2.2.1
  · intro a; exact (linkRoots_links h x p a).2.1
  · intro y; exact (linkRoots_links h x p y).1
  · intro a
    by_cases same : a=p
    · subst a; simpa using (linkRoots_links h x p p).2.2.2
    · simpa [same] using (linkRoots_links h x p a).2.2.2

private theorem old_gap {h h' : Forest n} {src dst label : Row n} {x : Site n} {e : Gap n}
    (m : Move h h' src dst x) (seen : Reads h label e)
    (header : e.1=none → label≠dst ∧ (label≠src ∨ h.left.get x≠none))
    (nonSource : ∀ a, e.1=some a → a≠x ∧ h.left.get x≠some a)
    (nonTarget : ∀ y, e.2=some y → y≠x ∧ rowHead h dst≠some y ∧ h.right.get x≠some y) :
    Reads h' label e := by
  refine ⟨?_,?_⟩
  · cases endp : e.1 with
    | none =>
      obtain ⟨dest,rest⟩ := header endp
      have untouched : ¬(label=src ∧ h.left.get x=none) := by tauto
      simpa [endp,forward,m.heads,newHead,dest,untouched] using seen.1
    | some a =>
      obtain ⟨skip,noPrev⟩ := nonSource a endp
      simpa [endp,forward,m.next,newNext,skip,noPrev] using seen.1
  · intro y atY
    obtain ⟨was,notRoot,notNext⟩ := nonTarget y atY
    simpa [m.prev,newPrev,was,notRoot,notNext] using seen.2 y atY

private theorem row_separate {h : Forest n} (r : Rows h) {a b : Row n} {v : Site n}
    (first : v∈r.row a) (second : v∈r.row b) : a=b :=
  ((r.owns a v).mp first).2.symm.trans ((r.owns b v).mp second).2

private theorem mapped_outside_pair {U : Type*} {f : Gap n → U}
    {pre post : List (Gap n)} {e taken neighbor : Gap n}
    (unique : ((pre++taken::neighbor::post).map f).Nodup) (remains : e∈pre++post) :
    f e≠f taken ∧ f e≠f neighbor := by
  have mem : f e∈(pre++post).map f := List.mem_map.mpr ⟨e,remains,rfl⟩
  rw [List.map_append] at mem
  simp only [List.map_append,List.map_cons] at unique
  exact outside_pair unique mem

private theorem move_rows {h h' : Forest n} {src dst : Row n} {x : Site n}
    (r : Rows h) (m : Move h h' src dst x) (diff : src≠dst)
    (active : h.live.get x=true) (start : h.parent.get x=src) :
    ∃ next : Rows h', next.row src=(r.row src).erase x ∧ next.row dst=x::r.row dst ∧
      ∀ label, label≠src → label≠dst → next.row label=r.row label := by
  have inSrc : x∈r.row src := (r.owns src x).mpr ⟨active,start⟩
  obtain ⟨before,after,old⟩ := List.mem_iff_append.mp inSrc
  let updated := fun label => if label=src then before++after else if label=dst then x::r.row dst else r.row label
  have without : (x::(before++after)).Nodup := List.nodup_middle.mp (old ▸ r.unique src)
  obtain ⟨missing,remainingUnique⟩ := List.nodup_cons.mp without
  have outside : x∉r.row dst := fun seen => diff (row_separate r inSrc seen)
  let pred := last none before
  let succ := after.head?
  let first := (r.row dst).head?
  let frontGaps := openGaps none before
  let suffix := afterFirst after
  let sourceGap : Gap n := (pred,some x)
  let targetGap : Gap n := (some x,succ)
  have splitSrc : gaps none (r.row src)=frontGaps++sourceGap::targetGap::suffix := by
    rw [old,detach_before]
  have splitDst : gaps none (r.row dst)=(none,first)::afterFirst (r.row dst) := gaps_first _ _
  have hasSource : sourceGap∈gaps none (r.row src) := by simp [splitSrc]
  have hasTarget : targetGap∈gaps none (r.row src) := by simp [splitSrc]
  have hasFirst : (none,first)∈gaps none (r.row dst) := by simp [splitDst]
  have oldPrev : h.left.get x=pred := (r.reads src sourceGap hasSource).2 x rfl
  have oldNext : h.right.get x=succ := (r.reads src targetGap hasTarget).1
  have oldHead : rowHead h dst=first := (r.reads dst _ hasFirst).1
  have predLoc (v : Site n) (eq : pred=some v) : v∈r.row src := source_mem hasSource eq
  have succLoc (v : Site n) (eq : succ=some v) : v∈r.row src := target_mem hasTarget eq
  have firstLoc (v : Site n) (eq : first=some v) : v∈r.row dst := target_mem hasFirst eq
  have uniqueSrcSources := unique_sources (r.unique src)
  have uniqueSrcTargets := unique_targets (r.unique src)
  rw [splitSrc] at uniqueSrcSources uniqueSrcTargets
  have differentPred : pred≠some x := by
    simp only [List.map_append,List.map_cons] at uniqueSrcSources
    have tail := List.nodup_cons.mp uniqueSrcSources.of_append_right
    intro eq
    apply tail.1
    simp [sourceGap,targetGap,eq]
  have differentSucc : succ≠some x := by
    simp only [List.map_append,List.map_cons] at uniqueSrcTargets
    have tail := List.nodup_cons.mp uniqueSrcTargets.of_append_right
    intro eq
    apply tail.1
    simp [sourceGap,targetGap,eq]
  have differentFirst : first≠some x := fun same => outside (firstLoc x same)
  have detached : Reads h' src (pred,succ) := by
    constructor
    · cases predVal : pred with
      | none => simp [forward,predVal,m.heads,newHead,diff,oldPrev,oldNext]
      | some a =>
        have different : a≠x := fun eq => differentPred (predVal.trans (congrArg some eq))
        simp [forward,predVal,m.next,newNext,different,oldPrev,oldNext]
    · intro v atEnd
      change succ=some v at atEnd
      have notX : v≠x := fun eq => differentSucc (eq ▸ atEnd)
      have notFirst : first≠some v := fun eq => diff (row_separate r (succLoc v atEnd) (firstLoc v eq))
      simp [m.prev,newPrev,notX,oldHead,notFirst,oldNext,atEnd,oldPrev]
  have leading : Reads h' dst (none,some x) := by
    refine ⟨?_,?_⟩
    · simp [forward,m.heads,newHead]
    · intro v eq
      have same : x=v := Option.some.inj eq
      subst v
      simp [m.prev,newPrev]
  have following : Reads h' dst (some x,first) := by
    refine ⟨?_,?_⟩
    · simp [forward,m.next,newNext,oldHead]
    · intro v eq
      change first=some v at eq
      have notX : v≠x := fun same => differentFirst (same ▸ eq)
      simp [m.prev,newPrev,notX,oldHead,eq]
  have srcFrame (e : Gap n) (mem : e∈frontGaps++suffix) : Reads h' src e := by
    have seen : e∈gaps none (r.row src) := by
      rw [splitSrc]
      simp only [List.mem_append,List.mem_cons] at mem ⊢
      tauto
    have outsLeft := mapped_outside_pair uniqueSrcSources mem
    have outsRight := mapped_outside_pair uniqueSrcTargets mem
    change e.1≠pred ∧ e.1≠some x at outsLeft
    change e.2≠some x ∧ e.2≠succ at outsRight
    refine old_gap m (r.reads src e seen) ?_ ?_ ?_
    · exact fun header => ⟨diff,Or.inr (fun pe => outsLeft.1 (header.trans (oldPrev.symm.trans pe).symm))⟩
    · intro a point
      refine ⟨fun eq => outsLeft.2 (eq ▸ point),fun eq => outsLeft.1 (point.trans (oldPrev.symm.trans eq).symm)⟩
    · intro v point
      have notX : v≠x := fun eq => outsRight.1 (eq ▸ point)
      have notDest : rowHead h dst≠some v := fun eq =>
        diff (row_separate r (target_mem seen point) (firstLoc v (oldHead.symm.trans eq)))
      exact ⟨notX,notDest,fun eq => outsRight.2 (point.trans (oldNext.symm.trans eq).symm)⟩
  have awayFrame (label : Row n) (e : Gap n) (seen : e∈gaps none (r.row label))
      (away : label≠src) (notHead : e.1=none → label≠dst)
      (notLead : ∀ v, e.2=some v → rowHead h dst≠some v) : Reads h' label e := by
    refine old_gap m (r.reads label e seen) (fun eq => ⟨notHead eq,Or.inl away⟩) ?_ ?_
    · intro a point
      have inHere := source_mem seen point
      exact ⟨fun eq => away (row_separate r inHere (eq.symm ▸ inSrc)),fun eq =>
        away (row_separate r inHere (predLoc a (oldPrev.symm.trans eq)))⟩
    · intro v point
      have inHere := target_mem seen point
      exact ⟨fun eq => away (row_separate r inHere (eq.symm ▸ inSrc)),notLead v point,fun eq =>
        away (row_separate r inHere (succLoc v (oldNext.symm.trans eq)))⟩
  have dstFrame (e : Gap n) (mem : e∈afterFirst (r.row dst)) : Reads h' dst e := by
    have seen : e∈gaps none (r.row dst) := by simp [splitDst,mem]
    have srcUnique := unique_sources (r.unique dst)
    have dstUnique := unique_targets (r.unique dst)
    rw [splitDst,List.map_cons] at srcUnique dstUnique
    have noNil : e.1≠none := fun eq => (List.nodup_cons.mp srcUnique).1 (List.mem_map.mpr ⟨e,mem,eq⟩)
    have noFirst : e.2≠first := fun eq => (List.nodup_cons.mp dstUnique).1 (List.mem_map.mpr ⟨e,mem,eq⟩)
    exact awayFrame dst e seen diff.symm (fun eq => (noNil eq).elim)
      (fun v atV eq => noFirst (atV.trans (oldHead.symm.trans eq).symm))
  refine ⟨⟨updated,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro label
    by_cases isSrc : label=src
    · simpa [updated,isSrc] using remainingUnique
    · by_cases isDst : label=dst
      · subst label; simp [updated,isSrc,outside,r.unique]
      · simpa [updated,isSrc,isDst] using r.unique label
  · intro label v
    have srcMem : v∈before++after ↔ v∈r.row src ∧ v≠x := by
      by_cases eq : v=x
      · subst v; simp [missing]
      · simp [old,List.mem_append,List.mem_cons,eq]
    by_cases isSrc : label=src
    · subst label
      by_cases eq : v=x
      · subst v; simp [updated,missing,m.parent,diff.symm]
      · simp [updated,srcMem,eq,m.parent,m.live,r.owns]
    · by_cases isDst : label=dst
      · subst label
        by_cases eq : v=x
        · subst v; simp [updated,isSrc,m.live,active,m.parent]
        · simp [updated,isSrc,eq,m.parent,m.live,r.owns]
      · by_cases eq : v=x
        · subst v
          have absent : x∉r.row label := fun seen => isSrc (row_separate r seen inSrc)
          simp [updated,isSrc,isDst,m.parent,Ne.symm isDst,absent]
        · simp [updated,isSrc,isDst,eq,m.parent,m.live,r.owns]
  · intro label e seen
    by_cases isSrc : label=src
    · subst label
      have opened : e∈frontGaps++(pred,succ)::suffix := by simpa [updated,detach_after] using seen
      rcases List.mem_append.mp opened with pre | tail
      · exact srcFrame _ (List.mem_append.mpr (Or.inl pre))
      · rcases List.mem_cons.mp tail with rfl | post
        · exact detached
        · exact srcFrame _ (List.mem_append.mpr (Or.inr post))
    · by_cases isDst : label=dst
      · subst label
        have attached : e∈(none,some x)::(some x,first)::afterFirst (r.row dst) := by
          have step : updated dst=x::r.row dst := by simp [updated,isSrc]
          rw [step] at seen
          change e∈(none,some x)::gaps (some x) (r.row dst) at seen
          rwa [gaps_first (some x)] at seen
        rcases List.mem_cons.mp attached with rfl | here
        · exact leading
        · rcases List.mem_cons.mp here with rfl | old
          · exact following
          · exact dstFrame _ old
      · have there : e∈gaps none (r.row label) := by simpa [updated,isSrc,isDst] using seen
        exact awayFrame label e there isSrc (fun _ => isDst) (fun v point eq =>
          isDst (row_separate r (target_mem there point) (firstLoc v (oldHead.symm.trans eq))))
  · intro p
    rw [m.degree]
    by_cases got : some p=src
    · have same : h.degree.get p=(before++x::after).length := by rw [r.degree,got,old]
      simp [updated,got,same]
    · by_cases went : some p=dst
      · simp [updated,went,Ne.symm diff,r.degree,Nat.add_comm]
      · simp [updated,got,went,r.degree]
  · have notBefore : x∉before := fun hx => missing (List.mem_append.mpr (Or.inl hx))
    simp [updated,old,List.erase_append_right _ notBefore]
  · simp [updated,Ne.symm diff]
  · intro label left right
    simp [updated,left,right]

theorem cut_rows {h : Forest n} (r : Rows h) (x p : Site n)
    (live : h.live.get x=true) (parent : h.parent.get x=some p) :
    ∃ next : Rows (cut h x p), next.row (some p)=(r.row (some p)).erase x ∧
      next.row none=x::r.row none ∧
      ∀ label, label≠some p → label≠none → next.row label=r.row label :=
  move_rows r (cut_move h x p) (by simp) live parent

theorem link_rows {h : Forest n} (r : Rows h) (x p : Site n)
    (live : h.live.get x=true) (root : h.parent.get x=none) :
    ∃ next : Rows (linkRoots h x p), next.row none=(r.row none).erase x ∧
      next.row (some p)=x::r.row (some p) ∧
      ∀ label, label≠none → label≠some p → next.row label=r.row label :=
  move_rows r (link_move h x p) (by simp) live root

def empty_rows (n : Nat) : Rows (empty n) := by
  refine ⟨fun _ => [],by simp,?_,?_,?_⟩
  · simp [empty,Vector.get]
  · intro label e member
    have edge : e=(none,none) := by simpa [gaps] using member
    subst e
    cases label <;> simp [Reads,forward,rowHead,empty,Vector.get]
  · simp [empty,Vector.get]

private theorem replacement (t : Vector A n) (x y : Site n) (a : A) :
    (t.set x.val a x.isLt).get y=if y=x then a else t.get y := by
  by_cases same : y=x
  · subst y; exact (Vector.getElem_set_self x.isLt).trans (by simp)
  · have different : x.val≠y.val := fun eq => same (Fin.ext eq.symm)
    rw [ite_eq_right same]
    exact Vector.getElem_set_ne x.isLt y.isLt different

private theorem inserted_left (h : Forest n) (x y : Site n) :
    (insertRoot h x).left.get y=if y=x then none else
      if h.firstRoot=some y then some x else h.left.get y := by
  unfold insertRoot
  cases first : h.firstRoot with
  | none =>
    change (h.left.set x.val none x.isLt).get y=if y=x then none else
      if none=some y then some x else h.left.get y
    simp [replacement]
  | some p =>
    change ((h.left.set p.val (some x) p.isLt).set x.val none x.isLt).get y=if y=x then none else
      if some p=some y then some x else h.left.get y
    simp [replacement,eq_comm]

/-- A fresh handle has no row occurrences and no children. Prepending it
to the root row preserves the exact bidirectional layout. -/
theorem insert_rows {h : Forest n} (r : Rows h) (x : Site n) (parents : Parents h)
    (fresh : h.live.get x=false) :
    ∃ next : Rows (insertRoot h x), next.row none=x::r.row none ∧
      ∀ p, next.row (some p)=r.row (some p) := by
  let next := fun label => if label=none then x::r.row none else r.row label
  have absent (label : Row n) : x∉r.row label := fun mem => by
    have live := ((r.owns label x).mp mem).1
    simp [fresh] at live
  have noChild : r.row (some x)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y entered
    obtain ⟨alive,parent⟩ := (r.owns _ _).mp entered
    have on := parents.liveParent y x alive parent
    simp [fresh] at on
  have linkHead : (none,(r.row none).head?)∈gaps none (r.row none) := by
    rw [gaps_first]; exact List.mem_cons_self
  have rootRead : h.firstRoot=(r.row none).head? := (r.reads none _ linkHead).1
  have rootLoc (v : Site n) (atRoot : h.firstRoot=some v) : v∈r.row none :=
    target_mem linkHead (rootRead.symm.trans atRoot)
  have newLive (v : Site n) : (insertRoot h x).live.get v=if v=x then true else h.live.get v :=
    replacement h.live x v true
  have newParent (v : Site n) : (insertRoot h x).parent.get v=if v=x then none else h.parent.get v :=
    replacement h.parent x v none
  have newNext (v : Site n) : (insertRoot h x).right.get v=if v=x then h.firstRoot else h.right.get v :=
    replacement h.right x v h.firstRoot
  have childHead (p : Site n) : (insertRoot h x).firstChild.get p=if p=x then none else h.firstChild.get p :=
    replacement h.firstChild x p none
  have count (p : Site n) : (insertRoot h x).degree.get p=if p=x then 0 else h.degree.get p :=
    replacement h.degree x p 0
  have preserved (label : Row n) (e : Gap n) (he : e∈gaps none (r.row label))
      (noHeader : e.1=none → label≠none) (noDest : ∀ v, e.2=some v → h.firstRoot≠some v) :
      Reads (insertRoot h x) label e := by
    have read := r.reads label e he
    refine ⟨?_,?_⟩
    · cases fromSide : e.1 with
      | none =>
        cases label with
        | none => exact (noHeader fromSide rfl).elim
        | some p =>
          by_cases same : p=x
          · subst p
            simp only [noChild,gaps,List.mem_singleton] at he
            subst e
            simp [forward,rowHead,childHead]
          · simpa [forward,rowHead,fromSide,childHead,same] using read.1
      | some v =>
        have ne : v≠x := fun eq => absent label (eq ▸ source_mem he fromSide)
        simpa [forward,fromSide,newNext,ne] using read.1
    · intro v atV
      have ne : v≠x := fun eq => absent label (eq ▸ target_mem he atV)
      simpa [inserted_left,ne,noDest v atV] using read.2 v atV
  refine ⟨⟨next,?_,?_,?_,?_⟩,by simp [next],?_⟩
  · intro label
    cases label with
    | none => simp [next,absent,r.unique]
    | some p => simpa [next] using r.unique (some p)
  · intro label y
    by_cases same : y=x
    · subst y; cases label <;> simp [next,newLive,newParent,absent]
    · cases label <;> simp [next,newLive,newParent,same,r.owns]
  · intro label e he
    cases label with
    | none =>
      have packed : e∈(none,some x)::(some x,(r.row none).head?)::afterFirst (r.row none) := by
        have row : next none=x::r.row none := by simp [next]
        rw [row] at he
        change e∈(none,some x)::gaps (some x) (r.row none) at he
        rwa [gaps_first (some x)] at he
      rcases List.mem_cons.mp packed with rfl | later
      · exact ⟨rfl,fun v he => by
          have same := Option.some.inj he
          subst v
          simp [inserted_left]⟩
      · rcases List.mem_cons.mp later with rfl | rest
        · refine ⟨by simp [forward,newNext,rootRead],?_⟩
          intro v atV
          change (r.row none).head?=some v at atV
          have different : v≠x := fun same => absent none (same ▸ List.mem_of_head? atV)
          simp [inserted_left,different,rootRead,atV]
        · have was : e∈gaps none (r.row none) := by
            rw [gaps_first none]; exact List.mem_cons_of_mem _ rest
          have uniques := unique_sources (r.unique none)
          have dsts := unique_targets (r.unique none)
          rw [gaps_first none,List.map_cons] at uniques dsts
          exact preserved none e was (fun fromSide =>
              ((List.nodup_cons.mp uniques).1 (List.mem_map.mpr ⟨e,rest,fromSide⟩)).elim)
            (fun v point eq => (List.nodup_cons.mp dsts).1
              (List.mem_map.mpr ⟨e,rest,point.trans (rootRead.symm.trans eq).symm⟩))
    | some p =>
      have was : e∈gaps none (r.row (some p)) := by simpa [next] using he
      exact preserved (some p) e was (fun _ => by simp) (fun v point eq => by
        have clash := row_separate r (target_mem was point) (rootLoc v eq)
        cases clash)
  · intro p
    by_cases same : p=x
    · subst p; simp [count,next,noChild]
    · simp [count,next,same,r.degree]
  · intro p; simp [next]

private def mark_rows {h : Forest n} (r : Rows h) (x : Site n) : Rows (setMark h x) :=
  ⟨r.row,r.unique,r.owns,r.reads,r.degree⟩

theorem cascade_rows {h : Forest n} (r : Rows h) (p : Site n) (fuel : Nat)
    (parents : Parents h) (live : h.live.get p=true) : Nonempty (Rows (cascade h p fuel).forest) := by
  induction fuel generalizing h p with
  | zero => exact ⟨r⟩
  | succ fuel ih =>
    cases owner : h.parent.get p with
    | none => simpa [cascade,owner] using (show Nonempty (Rows h) from ⟨r⟩)
    | some v =>
      cases marked : h.marked.get p with
      | false => simpa [cascade,owner,marked] using (show Nonempty (Rows (setMark h p)) from ⟨mark_rows r p⟩)
      | true =>
        obtain ⟨changed,_⟩ := cut_rows r p v live owner
        have alive : (cut h p v).live.get v=true := parents.liveParent p v live owner
        simpa [cascade,owner,marked] using ih changed v (cut_parents parents p v) alive

theorem cutCascade_rows {h : Forest n} (r : Rows h) (x p : Site n)
    (parents : Parents h) (live : h.live.get x=true) (owner : h.parent.get x=some p) :
    Nonempty (Rows (cutCascade h x p).forest) := by
  obtain ⟨changed,_⟩ := cut_rows r x p live owner
  exact cascade_rows changed p n (cut_parents parents x p) (parents.liveParent x p live owner)

private theorem follows_from {h : Forest n} {label : Row n} {prev : Option (Site n)} {xs : List (Site n)}
    (valid : ∀ e∈gaps prev xs, Reads h label e) :
    Follows h (forward h label prev) xs := by
  induction xs generalizing prev with
  | nil =>
    have last := (valid (prev,none) (by simp [gaps])).1
    change forward h label prev=none at last
    rw [last]
    exact .nil
  | cons x xs ih =>
    have first := (valid (prev,some x) (by simp [gaps])).1
    change forward h label prev=some x at first
    rw [first]
    exact .cons x (ih (fun e mem => valid e (List.mem_cons_of_mem _ mem)))

theorem Rows.follows {h : Forest n} (r : Rows h) (label : Row n) : Follows h (rowHead h label) (r.row label) :=
  follows_from (r.reads label)

theorem Rows.read_roots {h : Forest n} (r : Rows h) : readRow h h.firstRoot n=r.row none := by
  have bound : (r.row none).length≤n := by
    rw [←List.toFinset_card_of_nodup (r.unique none)]
    simpa using Finset.card_le_univ (r.row none).toFinset
  exact readRow_exact (r.follows none) n bound

theorem Rows.read_children {h : Forest n} (r : Rows h) (p : Site n) : readChildren h p=r.row (some p) :=
  readRow_exact (r.follows (some p)) _ (r.degree p).ge

/-- Feed the derived row exactness, uniqueness and stored degrees to
delete-min. Acyclic parent links and ordered, live keys are the other inputs. -/
theorem Rows.delete_ready {W : Type*} [LinearOrder W] {q : Queue n W} (r : Rows q.forest)
    (p : Site n) (root : HeapConsolidation.Root q.forest p) (parents : Parents q.forest)
    (ordered : HeapOrdered q) (keys : ∀ v, q.forest.live.get v=true ↔ ∃ k, q.key.get v=some k) :
    HeapDeleteMin.Ready q p := by
  refine ⟨root,parents,ordered,keys,?_,?_,?_,?_,?_⟩
  · intro v; rw [r.read_roots]; exact r.owns none v
  · simpa [r.read_roots] using r.unique none
  · intro v; rw [r.read_children]; exact r.owns (some p) v
  · simpa [r.read_children] using r.unique (some p)
  · rw [r.read_children,r.degree]

private theorem removed_left (h : Forest n) (x y : Site n) :
    (HeapDeleteMin.removeRoot h x).left.get y=if y=x then none else
      if h.right.get x=some y then h.left.get x else h.left.get y := by
  unfold HeapDeleteMin.removeRoot
  cases child : h.right.get x with
  | none =>
    change (h.left.set x.val none x.isLt).get y=if y=x then none else
      if none=some y then h.left.get x else h.left.get y
    simp [replacement]
  | some p =>
    change ((h.left.set p.val (h.left.get x) p.isLt).set x.val none x.isLt).get y=if y=x then none else
      if some p=some y then h.left.get x else h.left.get y
    simp [replacement,eq_comm]

private theorem removed_right (h : Forest n) (x y : Site n) :
    (HeapDeleteMin.removeRoot h x).right.get y=if y=x then none else
      if h.left.get x=some y then h.right.get x else h.right.get y := by
  unfold HeapDeleteMin.removeRoot
  cases prev : h.left.get x with
  | none =>
    change (h.right.set x.val none x.isLt).get y=if y=x then none else
      if none=some y then h.right.get x else h.right.get y
    simp [replacement]
  | some p =>
    change ((h.right.set p.val (h.right.get x) p.isLt).set x.val none x.isLt).get y=if y=x then none else
      if some p=some y then h.right.get x else h.right.get y
    simp [replacement,eq_comm]

theorem remove_rows {h : Forest n} (r : Rows h) (x : Site n) (root : HeapConsolidation.Root h x) :
    ∃ next : Rows (HeapDeleteMin.removeRoot h x), next.row none=(r.row none).erase x ∧
      ∀ p, next.row (some p)=r.row (some p) := by
  have inRoots := (r.owns none x).mpr root
  obtain ⟨before,after,old⟩ := List.mem_iff_append.mp inRoots
  let pred := last none before
  let succ := after.head?
  let earlier := openGaps none before
  let later := afterFirst after
  let firstGap : Gap n := (pred,some x)
  let lastGap : Gap n := (some x,succ)
  have split : gaps none (r.row none)=earlier++firstGap::lastGap::later :=
    (congrArg (gaps none) old).trans (detach_before before after x)
  have beforeMem : firstGap∈gaps none (r.row none) := by simp [split]
  have afterMem : lastGap∈gaps none (r.row none) := by simp [split]
  have beforeRead : h.left.get x=pred := (r.reads none firstGap beforeMem).2 x rfl
  have afterRead : h.right.get x=succ := (r.reads none lastGap afterMem).1
  have predLoc (p : Site n) (eq : pred=some p) := source_mem beforeMem eq
  have succLoc (p : Site n) (eq : succ=some p) := target_mem afterMem eq
  have sourceUnique := unique_sources (r.unique none)
  have targetUnique := unique_targets (r.unique none)
  rw [split] at sourceUnique targetUnique
  have differentPred : pred≠some x := by
    simp only [List.map_append,List.map_cons] at sourceUnique
    have after := List.nodup_cons.mp sourceUnique.of_append_right
    intro eq
    apply after.1
    simp [firstGap,lastGap,eq]
  have differentSucc : succ≠some x := by
    simp only [List.map_append,List.map_cons] at targetUnique
    have after := List.nodup_cons.mp targetUnique.of_append_right
    intro eq
    apply after.1
    simp [firstGap,lastGap,eq]
  have crossed : Reads (HeapDeleteMin.removeRoot h x) none (pred,succ) := by
    constructor
    · cases vertex : pred with
      | none => simp [forward,rowHead,HeapDeleteMin.removeRoot,beforeRead,afterRead,vertex]
      | some a =>
        have notX : a≠x := fun eq => differentPred (vertex.trans (congrArg some eq))
        simp [forward,vertex,removed_right,notX,beforeRead,afterRead]
    · intro v atV
      change succ=some v at atV
      have ne : v≠x := fun eq => differentSucc (eq ▸ atV)
      simp [removed_left,ne,beforeRead,afterRead,atV]
  have keep (label : Row n) (e : Gap n) (was : Reads h label e)
      (header : e.1=none → label≠none ∨ pred≠none)
      (left : ∀ v, e.1=some v → v≠x ∧ pred≠some v)
      (right : ∀ v, e.2=some v → v≠x ∧ succ≠some v) : Reads (HeapDeleteMin.removeRoot h x) label e := by
    refine ⟨?_,?_⟩
    · cases source : e.1 with
      | none =>
        cases label with
        | none =>
          have ne := (header source).resolve_left (not_not_intro rfl)
          cases l : pred with
          | none => exact (ne l).elim
          | some _ => simpa [forward,rowHead,source,HeapDeleteMin.removeRoot,beforeRead,l] using was.1
        | some p => simpa [source,forward,rowHead,HeapDeleteMin.removeRoot] using was.1
      | some a =>
        obtain ⟨noX,noPred⟩ := left a source
        simpa [forward,source,removed_right,noX,beforeRead,noPred] using was.1
    · intro v eq
      obtain ⟨noX,noSucc⟩ := right v eq
      simpa [removed_left,noX,afterRead,noSucc] using was.2 v eq
  have sameRoots (e : Gap n) (mem : e∈earlier++later) : Reads (HeapDeleteMin.removeRoot h x) none e := by
    have seen : e∈gaps none (r.row none) := by
      rw [split]
      simp only [List.mem_append,List.mem_cons] at mem ⊢
      tauto
    have a := mapped_outside_pair sourceUnique mem
    have b := mapped_outside_pair targetUnique mem
    change e.1≠pred ∧ e.1≠some x at a
    change e.2≠some x ∧ e.2≠succ at b
    refine keep none e (r.reads none e seen) ?_ ?_ ?_
    · exact fun he => Or.inr (fun hp => a.1 (he.trans hp.symm))
    · intro v point
      exact ⟨fun eq => a.2 (eq ▸ point),fun eq => a.1 (point.trans eq.symm)⟩
    · intro v point
      exact ⟨fun eq => b.1 (eq ▸ point),fun eq => b.2 (point.trans eq.symm)⟩
  let updated := fun label => if label=none then before++after else r.row label
  have without := List.nodup_cons.mp (List.nodup_middle.mp (old ▸ r.unique none))
  have remLive (v : Site n) : (HeapDeleteMin.removeRoot h x).live.get v=if v=x then false else h.live.get v :=
    replacement h.live x v false
  have parent (v : Site n) : (HeapDeleteMin.removeRoot h x).parent.get v=h.parent.get v := rfl
  refine ⟨⟨updated,?_,?_,?_,?_⟩,?_,?_⟩
  · intro label
    cases label with
    | none => simpa [updated] using without.2
    | some p => simpa [updated] using r.unique (some p)
  · intro label v
    cases label with
    | none =>
      by_cases same : v=x
      · subst v; simp [updated,remLive,without.1]
      · have mem : v∈before++after ↔ v∈r.row none := by simp [old,List.mem_append,same]
        simp [updated,mem,remLive,parent,same,r.owns]
    | some p =>
      by_cases same : v=x
      · subst v
        have absent : x∉r.row (some p) := fun there => by
          have conflict := row_separate r inRoots there
          cases conflict
        simp [updated,remLive,absent]
      · simp [updated,remLive,parent,same,r.owns]
  · intro label e seen
    cases label with
    | none =>
      have splitNew : e∈earlier++(pred,succ)::later := by simpa [updated,detach_after] using seen
      rcases List.mem_append.mp splitNew with early | tail
      · exact sameRoots e (List.mem_append.mpr (Or.inl early))
      · rcases List.mem_cons.mp tail with rfl | later
        · exact crossed
        · exact sameRoots e (List.mem_append.mpr (Or.inr later))
    | some p =>
      have old : e∈gaps none (r.row (some p)) := by simpa [updated] using seen
      refine keep (some p) e (r.reads (some p) e old) (fun _ => Or.inl (by simp)) ?_ ?_
      · intro v loc
        have here := source_mem old loc
        exact ⟨fun eq => (by simp : some p≠none) (row_separate r here (eq.symm ▸ inRoots)),
          fun eq => (by simp : some p≠none) (row_separate r here (predLoc v eq))⟩
      · intro v loc
        have here := target_mem old loc
        exact ⟨fun eq => (by simp : some p≠none) (row_separate r here (eq.symm ▸ inRoots)),
          fun eq => (by simp : some p≠none) (row_separate r here (succLoc v eq))⟩
  · intro p
    exact r.degree p
  · have notBefore : x∉before := fun hx => without.1 (List.mem_append.mpr (Or.inl hx))
    simp [updated,old,List.erase_append_right _ notBefore]
  · intro p; simp [updated]

theorem promote_rows {h : Forest n} (r : Rows h) (p : Site n) (children : List (Site n))
    (unique : children.Nodup) (all : ∀ x∈children, h.live.get x=true ∧ h.parent.get x=some p) :
    Nonempty (Rows (HeapDeleteMin.promote h p children)) := by
  induction children generalizing h with
  | nil => exact ⟨r⟩
  | cons x xs ih =>
    obtain ⟨fresh,uniqueTail⟩ := List.nodup_cons.mp unique
    obtain ⟨alive,owner⟩ := all x (by simp)
    obtain ⟨next,_⟩ := cut_rows r x p alive owner
    have tail : ∀ y∈xs, (cut h x p).live.get y=true ∧ (cut h x p).parent.get y=some p := by
      intro y mem
      have different : y≠x := fun eq => fresh (eq ▸ mem)
      obtain ⟨old,owned⟩ := all y (List.mem_cons_of_mem x mem)
      exact ⟨old,by simpa [different] using owned⟩
    exact ih next uniqueTail tail

theorem afterPromotion_rows {h : Forest n} (r : Rows h) (x : Site n) (root : HeapConsolidation.Root h x) :
    Nonempty (Rows (HeapDeleteMin.afterPromotion h x)) := by
  obtain ⟨removed,_,children⟩ := remove_rows r x root
  apply promote_rows removed x (readChildren h x)
  · rw [r.read_children]; exact r.unique (some x)
  · intro y loc
    apply (removed.owns (some x) y).mp
    rw [children,←r.read_children]
    exact loc

private def rootOf (h : Forest n) (height : Site n → Nat)
    (ordered : ∀ v p, h.parent.get v=some p → height p<height v) (v : Site n) : Site n :=
  match _parent : h.parent.get v with
  | none => v
  | some p => rootOf h height ordered p
termination_by height v
decreasing_by exact ordered v p _parent

private theorem compress_rank (score : Site n → Nat) :
    ∃ rank : Site n → Nat, (∀ x, rank x<n) ∧ ∀ x y, score x<score y → rank x<rank y := by
  let lower := fun x => (Finset.univ : Finset (Site n)).filter (fun y => score y<score x)
  refine ⟨fun x => (lower x).card,?_,?_⟩
  · intro x
    have absent : x∉lower x := by simp [lower]
    have lt : lower x ⊂ (Finset.univ : Finset (Site n)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun e => absent (e.symm ▸ Finset.mem_univ x)⟩
    simpa using Finset.card_lt_card lt
  · intro x y lt
    have subset : lower x ⊆ lower y := by
      intro v mem
      have less := (Finset.mem_filter.mp mem).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,less.trans lt⟩
    have neq : lower x ≠ lower y := by
      intro eq
      have upper : x∈lower y := by simp [lower,lt]
      have lower : x∈lower x := eq.symm ▸ upper
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp lower).2
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset,neq⟩)

/-- Linking two different roots preserves the finite ranking. All old edges
remain within their old root families. Put the losing family after the
other roots, then compress the ranking to the number of handles. -/
theorem link_parents {h : Forest n} (good : Parents h) (loser winner : Site n)
    (different : loser≠winner) (oldLoser : h.parent.get loser=none)
    (oldWinner : h.parent.get winner=none) (liveWinner : h.live.get winner=true) :
    Parents (linkRoots h loser winner) := by
  obtain ⟨height,small,ordered⟩ := good.ranking
  let root := rootOf h height ordered
  let score := fun x => if root x=loser then n+height x else height x
  have strict (x p : Site n) (edge : (linkRoots h loser winner).parent.get x=some p) : score p<score x := by
    by_cases replaced : x=loser
    · subst x
      have eq : winner=p := Option.some.inj (by simpa using edge)
      subst p
      have same : root loser=loser := by
        change rootOf h height ordered loser=loser
        rw [rootOf,oldLoser]
      have other : root winner=winner := by
        change rootOf h height ordered winner=winner
        rw [rootOf,oldWinner]
      simp [score,same,other,Ne.symm different]
      have h := small winner
      omega
    · have previous : h.parent.get x=some p := by simpa [replaced] using edge
      have equal : root x=root p := by
        change rootOf h height ordered x=rootOf h height ordered p
        rw [rootOf,previous]
      have prior := ordered x p previous
      change (if root p=loser then n+height p else height p) <
        (if root x=loser then n+height x else height x)
      rw [equal]
      split <;> omega
  obtain ⟨rank,bound,step⟩ := compress_rank score
  refine ⟨?_,⟨rank,bound,fun x p e => step p x (strict x p e)⟩⟩
  intro x p live edge
  by_cases replaced : x=loser
  · subst x
    have eq : winner=p := Option.some.inj (by simpa using edge)
    exact eq ▸ liveWinner
  · have old : h.parent.get x=some p := by simpa [replaced] using edge
    exact good.liveParent x p live old


section Consolidation

variable {W : Type*} [LinearOrder W] {b : Nat}

private theorem losing_root (keys : Vector (Option W) n) (h : Forest n) (x y : Site n)
    (first : HeapConsolidation.Root h x) (second : HeapConsolidation.Root h y) :
    HeapConsolidation.Root h (HeapConsolidation.pair keys x y).2 := by
  unfold HeapConsolidation.pair
  split
  · split <;> assumption
  · exact second
  · exact first

theorem place_rows (keys : Vector (Option W) n) (s : HeapConsolidation.State n b) (x : Site n) (fuel : Nat)
    (r : Rows s.forest) (valid : HeapConsolidation.ValidBuckets s) (root : HeapConsolidation.Root s.forest x)
    (fresh : ¬HeapConsolidation.Present s.buckets x) :
    Nonempty (Rows (HeapConsolidation.place keys s x fuel).state.forest) := by
  induction fuel generalizing s x with
  | zero => exact ⟨r⟩
  | succ fuel ih =>
    by_cases fits : s.forest.degree.get x<b
    · let i : Fin b := ⟨s.forest.degree.get x,fits⟩
      cases got : s.buckets.get i with
      | none =>
        simpa [HeapConsolidation.place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,got] using
          (show Nonempty (Rows s.forest) from ⟨r⟩)
      | some y =>
        let both := HeapConsolidation.pair keys x y
        let next : HeapConsolidation.State n b := ⟨linkRoots s.forest both.2 both.1,HeapConsolidation.slot s.buckets i none⟩
        have lose := losing_root keys s.forest x y root (valid i y got).1
        obtain ⟨rows,_⟩ := link_rows r both.2 both.1 lose.1 lose.2
        have direct := HeapConsolidation.place_roots keys s x 1 valid root fresh
        have after : HeapConsolidation.ValidBuckets next ∧ HeapConsolidation.Root next.forest both.1 ∧
            ¬HeapConsolidation.Present next.buckets both.1 := by
          simpa [HeapConsolidation.place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,got,next,both]
            using direct
        simpa [HeapConsolidation.place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,got,next,both] using
          ih next both.1 rows after.1 after.2.1 after.2.2
    · simpa [HeapConsolidation.place,fits] using (show Nonempty (Rows s.forest) from ⟨r⟩)

theorem collect_rows (keys : Vector (Option W) n) (s : HeapConsolidation.State n b) (roots : List (Site n))
    (r : Rows s.forest) (valid : HeapConsolidation.ValidBuckets s) (unique : roots.Nodup)
    (ready : ∀ v∈roots, HeapConsolidation.Root s.forest v ∧ ¬HeapConsolidation.Present s.buckets v) :
    Nonempty (Rows (HeapConsolidation.collect keys s roots).state.forest) := by
  induction roots generalizing s with
  | nil => exact ⟨r⟩
  | cons x xs ih =>
    obtain ⟨fresh,uniqueTail⟩ := List.nodup_cons.mp unique
    obtain ⟨now,unused⟩ := ready x (by simp)
    let first := HeapConsolidation.place keys s x (b+1)
    obtain ⟨siblingRows⟩ := place_rows keys s x (b+1) r valid now unused
    have nextValid := (HeapConsolidation.place_roots keys s x (b+1) valid now unused).1
    have later : ∀ v∈xs, HeapConsolidation.Root first.state.forest v ∧
        ¬HeapConsolidation.Present first.state.buckets v := by
      intro v mem
      have different : v≠x := fun eq => fresh (eq ▸ mem)
      obtain ⟨old,absent⟩ := ready v (List.mem_cons_of_mem x mem)
      have unchanged := HeapConsolidation.place_untouched keys s x v (b+1) different absent
      refine ⟨⟨unchanged.1.trans old.1,unchanged.2.trans old.2⟩,?_⟩
      intro seen
      exact (HeapConsolidation.place_origin keys s x v (b+1) (Or.inr seen)).elim different absent
    exact ih first.state siblingRows nextValid uniqueTail later

theorem finish_rows {q : Queue n W} (r : Rows q.forest) (x : Site n) (capacity : Nat)
    (ready : HeapDeleteMin.Ready q x) : Nonempty (Rows (HeapDeleteMin.finish q x capacity).forest) := by
  obtain ⟨promoted⟩ := afterPromotion_rows r x ready.root
  refine collect_rows (HeapDeleteMin.remainingKeys q x)
    ⟨HeapDeleteMin.afterPromotion q.forest x,Vector.replicate capacity none⟩ (HeapDeleteMin.inputs q.forest x)
    promoted ?_ (HeapDeleteMin.inputs_unique ready) ?_
  · intro i y row
    simp [Vector.get] at row
  · intro y mem
    refine ⟨(HeapDeleteMin.input_iff ready y).mp mem,?_⟩
    rintro ⟨i,row⟩
    simp [Vector.get] at row

private def keysOrdered (keys : Vector (Option W) n) (f : Forest n) : Prop :=
  HeapOrdered (⟨f,keys,none⟩ : Queue n W)

private theorem link_keysOrdered {keys : Vector (Option W) n} {f : Forest n} (old : keysOrdered keys f)
    (loser winner : Site n) (smaller : HeapConsolidation.NoLarger keys winner loser) :
    keysOrdered keys (linkRoots f loser winner) := by
  intro x p u v edge keyX keyP
  change (linkRoots f loser winner).parent.get x=some p at edge
  change keys.get x=some u at keyX
  change keys.get p=some v at keyP
  by_cases changed : x=loser
  · subst x
    have eq : winner=p := Option.some.inj (by simpa using edge)
    subst p
    obtain ⟨k,read,least⟩ := smaller u keyX
    exact Option.some.inj (read.symm.trans keyP) ▸ least
  · exact old x p u v (by simpa [changed] using edge) keyX keyP

private theorem pairEnds (keys : Vector (Option W) n) (x y : Site n) :
    HeapConsolidation.pair keys x y=(x,y) ∨ HeapConsolidation.pair keys x y=(y,x) := by
  unfold HeapConsolidation.pair
  split
  · split <;> simp
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem place_order (keys : Vector (Option W) n) (s : HeapConsolidation.State n b) (x : Site n)
    (fuel : Nat) (parents : Parents s.forest) (sorted : keysOrdered keys s.forest)
    (valid : HeapConsolidation.ValidBuckets s) (root : HeapConsolidation.Root s.forest x)
    (fresh : ¬HeapConsolidation.Present s.buckets x) :
    let result := HeapConsolidation.place keys s x fuel
    Parents result.state.forest ∧ keysOrdered keys result.state.forest := by
  induction fuel generalizing s x with
  | zero => exact ⟨parents,sorted⟩
  | succ fuel ih =>
    by_cases fits : s.forest.degree.get x<b
    · let i : Fin b := ⟨s.forest.degree.get x,fits⟩
      cases got : s.buckets.get i with
      | none =>
        simpa [HeapConsolidation.place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,got] using
          And.intro parents sorted
      | some y =>
        let both := HeapConsolidation.pair keys x y
        let next : HeapConsolidation.State n b := ⟨linkRoots s.forest both.2 both.1,HeapConsolidation.slot s.buckets i none⟩
        have yRoot := (valid i y got).1
        have distinct : x≠y := fun same => fresh ⟨i,same.symm ▸ got⟩
        have lose := losing_root keys s.forest x y root yRoot
        have wins : HeapConsolidation.Root s.forest both.1 := by
          rcases HeapConsolidation.pair_origin keys x y with eq | eq
          · simpa [both,eq] using root
          · simpa [both,eq] using yRoot
        have apart : both.2≠both.1 := by
          rcases pairEnds keys x y with eq | eq
          · simpa [both,eq] using Ne.symm distinct
          · simpa [both,eq] using distinct
        have choice : HeapConsolidation.NoLarger keys both.1 both.2 := by
          have good := HeapConsolidation.pair_min keys x y
          rcases pairEnds keys x y with eq | eq
          · simpa [both,eq] using good.2
          · simpa [both,eq] using good.1
        have parent := link_parents parents both.2 both.1 apart lose.2 wins.2 wins.1
        have order := link_keysOrdered sorted both.2 both.1 choice
        have direct := HeapConsolidation.place_roots keys s x 1 valid root fresh
        have after : HeapConsolidation.ValidBuckets next ∧ HeapConsolidation.Root next.forest both.1 ∧
            ¬HeapConsolidation.Present next.buckets both.1 := by
          simpa [HeapConsolidation.place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,got,next,both]
            using direct
        simpa [HeapConsolidation.place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b)=i from rfl,got,next,both] using
          ih next both.1 parent order after.1 after.2.1 after.2.2
    · simpa [HeapConsolidation.place,fits] using And.intro parents sorted

private theorem collect_order (keys : Vector (Option W) n) (s : HeapConsolidation.State n b) (roots : List (Site n))
    (parents : Parents s.forest) (sorted : keysOrdered keys s.forest)
    (valid : HeapConsolidation.ValidBuckets s) (unique : roots.Nodup)
    (ready : ∀ v∈roots, HeapConsolidation.Root s.forest v ∧ ¬HeapConsolidation.Present s.buckets v) :
    let result := HeapConsolidation.collect keys s roots
    Parents result.state.forest ∧ keysOrdered keys result.state.forest := by
  induction roots generalizing s with
  | nil => exact ⟨parents,sorted⟩
  | cons x xs ih =>
    obtain ⟨fresh,uniqueTail⟩ := List.nodup_cons.mp unique
    obtain ⟨now,unused⟩ := ready x (by simp)
    let first := HeapConsolidation.place keys s x (b+1)
    obtain ⟨parent,ordered⟩ := place_order keys s x (b+1) parents sorted valid now unused
    have nextValid := (HeapConsolidation.place_roots keys s x (b+1) valid now unused).1
    have later : ∀ v∈xs, HeapConsolidation.Root first.state.forest v ∧
        ¬HeapConsolidation.Present first.state.buckets v := by
      intro v mem
      have different : v≠x := fun eq => fresh (eq ▸ mem)
      obtain ⟨old,absent⟩ := ready v (List.mem_cons_of_mem x mem)
      have unchanged := HeapConsolidation.place_untouched keys s x v (b+1) different absent
      refine ⟨⟨unchanged.1.trans old.1,unchanged.2.trans old.2⟩,?_⟩
      intro seen
      exact (HeapConsolidation.place_origin keys s x v (b+1) (Or.inr seen)).elim different absent
    exact ih first.state parent ordered nextValid uniqueTail later

private theorem promotion_order {q : Queue n W} {x : Site n} (ready : HeapDeleteMin.Ready q x) :
    keysOrdered (HeapDeleteMin.remainingKeys q x) (HeapDeleteMin.afterPromotion q.forest x) := by
  intro a b u v owner ku kv
  change (HeapDeleteMin.afterPromotion q.forest x).parent.get a=some b at owner
  change (HeapDeleteMin.remainingKeys q x).get a=some u at ku
  change (HeapDeleteMin.remainingKeys q x).get b=some v at kv
  have old : q.forest.parent.get a=some b := by
    rw [HeapDeleteMin.promotionParent] at owner
    by_cases was : a∈readChildren q.forest x <;> simp_all
  have source : a≠x := by intro eq; simp [eq] at ku
  have target : b≠x := by intro eq; simp [eq] at kv
  exact ready.ordered a b u v old (by simpa [source] using ku) (by simpa [target] using kv)

theorem finish_order {q : Queue n W} {x : Site n} (ready : HeapDeleteMin.Ready q x) (capacity : Nat) :
    Parents (HeapDeleteMin.finish q x capacity).forest ∧ HeapOrdered (HeapDeleteMin.finish q x capacity) := by
  refine collect_order (HeapDeleteMin.remainingKeys q x)
    ⟨HeapDeleteMin.afterPromotion q.forest x,Vector.replicate capacity none⟩ (HeapDeleteMin.inputs q.forest x)
    (HeapDeleteMin.afterPromotion_parents ready) (promotion_order ready) ?_ (HeapDeleteMin.inputs_unique ready) ?_
  · intro i y row
    simp [Vector.get] at row
  · intro y mem
    refine ⟨(HeapDeleteMin.input_iff ready y).mp mem,?_⟩
    rintro ⟨i,row⟩
    simp [Vector.get] at row

theorem finish_key_live {q : Queue n W} {x : Site n} (ready : HeapDeleteMin.Ready q x) (b : Nat) (v : Site n) :
    (HeapDeleteMin.finish q x b).forest.live.get v=true ↔ ∃ k, (HeapDeleteMin.finish q x b).key.get v=some k := by
  change (HeapDeleteMin.plan q x b).state.forest.live.get v=true ↔ ∃ k, (HeapDeleteMin.remainingKeys q x).get v=some k
  rw [HeapDeleteMin.plan_live]
  by_cases eq : v=x <;> simp [eq,ready.keyLive]

/-- The actual delete-min supplies all structural premises needed for the
next delete-min on its returned minimum. -/
theorem finish_ready {q : Queue n W} {x : Site n} (r : Rows q.forest) (ready : HeapDeleteMin.Ready q x)
    (capacity : Nat) (v : Site n) (smallest : (HeapDeleteMin.finish q x capacity).minimum=some v) :
    HeapDeleteMin.Ready (HeapDeleteMin.finish q x capacity) v := by
  obtain ⟨next⟩ := finish_rows r x capacity ready
  obtain ⟨parents,ordered⟩ := finish_order ready capacity
  let batch := HeapDeleteMin.plan q x capacity
  have scan := HeapConsolidation.best_spec (HeapDeleteMin.remainingKeys q x) batch.candidates
  change HeapConsolidation.best (HeapDeleteMin.remainingKeys q x) batch.candidates=some v at smallest
  rw [smallest] at scan
  have root := (HeapDeleteMin.plan_roots ready capacity).2 v scan.1
  exact next.delete_ready v root parents ordered (finish_key_live ready capacity)

end Consolidation

end UndirectedSSSP.HeapReadiness
