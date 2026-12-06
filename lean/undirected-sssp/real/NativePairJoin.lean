import NativePairGroups

/-! A linear sparse batch join. Each occupied integer-pair run is read
once to find its binding and once to answer its requests. Parallel
requests retain their own original IDs. -/
noncomputable section
namespace UndirectedSSSP.NativePairJoin
open BodyRootVolume (Run)
variable {h n : Nat} {A Q : Type*}

structure Entry (h n : Nat) (A Q : Type*) where
  key : Fin h × Fin n
  payload : Sum A Q

def pick : List (Entry h n A Q) → Option A × Nat
  | [] => (none,0)
  | e::es => match e.payload with
    | .inl a => (some a,1)
    | .inr _ => let next := pick es; (next.1,next.2+1)

theorem pick_work (es : List (Entry h n A Q)) : (pick es).2≤es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases tag : e.payload with
    | inl a => simp [pick,tag]
    | inr q => simp only [pick,tag,List.length_cons];omega

theorem pick_origin (es : List (Entry h n A Q)) (a : A) (selected : (pick es).1=some a) :
    ∃e∈es,e.payload=.inl a := by
  induction es with
  | nil => cases selected
  | cons e es ih =>
    cases tag : e.payload with
    | inl b =>
      have same : b=a := by simpa [pick,tag] using selected
      exact ⟨e,List.mem_cons_self,by simpa [same] using tag⟩
    | inr q =>
      obtain ⟨f,seen,payload⟩ := ih (by simpa [pick,tag] using selected)
      exact ⟨f,List.mem_cons_of_mem _ seen,payload⟩

theorem pick_value (es : List (Entry h n A Q)) (a : A)
    (present : ∃e∈es,e.payload=.inl a)
    (consistent : ∀e∈es,∀v,e.payload=.inl v → v=a) : (pick es).1=some a := by
  induction es with
  | nil => obtain ⟨_,seen,_⟩ := present;contradiction
  | cons e es ih =>
    cases tag : e.payload with
    | inl v => simp [pick,tag,consistent e List.mem_cons_self v tag]
    | inr q =>
      simp only [pick,tag]
      apply ih
      · obtain ⟨f,seen,value⟩ := present
        rcases List.mem_cons.mp seen with rfl|old
        · simp [tag] at value
        · exact ⟨f,old,value⟩
      · exact fun f seen v value => consistent f (List.mem_cons_of_mem _ seen) v value

def answer (a : A) (e : Entry h n A Q) : Option (Q × A) :=
  match e.payload with
  | .inl _ => none
  | .inr q => some (q,a)

theorem answer_iff (a : A) (e : Entry h n A Q) (q : Q) (v : A) :
    answer a e=some (q,v) ↔ e.payload=.inr q ∧ a=v := by
  cases tag : e.payload <;> simp [answer,tag]

def finish (g : Run (Entry h n A Q)) : List (Q × A) × Nat :=
  let first := pick g.members
  match first.1 with
  | none => ([],first.2)
  | some a => (g.members.filterMap (answer a),first.2+g.members.length)

theorem finish_work (g : Run (Entry h n A Q)) : (finish g).2≤2*g.members.length := by
  have bound := pick_work g.members
  dsimp only [finish]
  split <;> omega

theorem finish_origin (g : Run (Entry h n A Q)) (q : Q) (a : A) (seen : (q,a)∈(finish g).1) :
    (∃e∈g.members,e.payload=.inr q) ∧ (∃e∈g.members,e.payload=.inl a) := by
  dsimp only [finish] at seen
  split at seen
  · contradiction
  · rename_i value chosen
    obtain ⟨e,present,eq⟩ := List.mem_filterMap.mp seen
    obtain ⟨tag,same⟩ := (answer_iff value e q a).mp eq
    subst value
    exact ⟨⟨e,present,tag⟩,pick_origin _ a chosen⟩

def Consistent (es : List (Entry h n A Q)) :=
  ∀e∈es,∀f∈es,∀a v,e.payload=.inl a → f.payload=.inl v → e.key=f.key → a=v

theorem finish_hit (es : List (Entry h n A Q)) (coherent : Consistent es)
    (g : Run (Entry h n A Q)) (listed : g∈NativePairGroups.groups Entry.key es)
    (req : Entry h n A Q) (present : req∈g.members) (q : Q) (tag : req.payload=.inr q)
    (binding : Entry h n A Q) (bound : binding∈es) (a : A) (value : binding.payload=.inl a)
    (same : req.key=binding.key) : (q,a)∈(finish g).1 := by
  have atBinding : binding∈g.members := (NativePairGroups.member Entry.key es g listed binding bound).mpr
    (same.symm.trans (NativePairGroups.homogeneous Entry.key es g listed req present))
  have chosen : (pick g.members).1=some a := by
    apply pick_value _ a ⟨binding,atBinding,value⟩
    intro e seen v got
    exact coherent e (NativePairGroups.origin Entry.key es g listed e seen) binding bound v a got value
      ((NativePairGroups.homogeneous Entry.key es g listed e seen).trans
        (NativePairGroups.homogeneous Entry.key es g listed binding atBinding).symm)
  simp only [finish,chosen]
  exact List.mem_filterMap.mpr ⟨req,present,(answer_iff a req q a).mpr ⟨tag,rfl⟩⟩

def run (es : List (Entry h n A Q)) : List (Q × A) × Nat :=
  let done_ := (NativePairGroups.groups Entry.key es).map finish
  (done_.flatMap Prod.fst,(done_.map Prod.snd).sum)

theorem origin (es : List (Entry h n A Q)) (q : Q) (a : A) (seen : (q,a)∈(run es).1) :
    ∃req∈es,req.payload=.inr q ∧ ∃binding∈es,binding.payload=.inl a ∧ req.key=binding.key := by
  simp only [run,List.flatMap_map] at seen
  obtain ⟨g,listed,found⟩ := List.mem_flatMap.mp seen
  obtain ⟨⟨req,atReq,request⟩,⟨binding,atBinding,value⟩⟩ := finish_origin g q a found
  exact ⟨req,NativePairGroups.origin Entry.key es g listed req atReq,request,
    binding,NativePairGroups.origin Entry.key es g listed binding atBinding,value,
    (NativePairGroups.homogeneous Entry.key es g listed req atReq).trans
      (NativePairGroups.homogeneous Entry.key es g listed binding atBinding).symm⟩

theorem hit (es : List (Entry h n A Q)) (coherent : Consistent es)
    (req : Entry h n A Q) (present : req∈es) (q : Q) (tag : req.payload=.inr q)
    (binding : Entry h n A Q) (bound : binding∈es) (a : A) (value : binding.payload=.inl a)
    (same : req.key=binding.key) : (q,a)∈(run es).1 := by
  obtain ⟨g,listed,inside⟩ := NativePairGroups.contains Entry.key es req present
  simp only [run,List.flatMap_map]
  exact List.mem_flatMap.mpr ⟨g,listed,finish_hit es coherent g listed req inside q tag binding bound a value same⟩

theorem work (es : List (Entry h n A Q)) : (run es).2≤2*es.length := by
  have sumBound (gs : List (Run (Entry h n A Q))) :
      (gs.map (fun g => (finish g).2)).sum≤2*(gs.map (fun g => g.members.length)).sum := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have one := finish_work g
      simp only [List.map_cons,List.sum_cons]
      omega
  simpa only [run,List.map_map,Function.comp_def,NativePairGroups.volume] using sumBound (NativePairGroups.groups Entry.key es)

end UndirectedSSSP.NativePairJoin
