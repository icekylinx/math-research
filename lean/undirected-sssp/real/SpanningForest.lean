import ForestCuts
import MSTCutReplacement

/-! A four-pass minimum spanning forest for arbitrary disconnected original
request graphs. A single auxiliary star joins the components. Its physical
weight is above every original weight, including in the presence of ties. -/
namespace UndirectedSSSP.SpanningForest
open scoped NNReal
open Finset TruncatedPrim
open OriginalSSSP (Edges)
variable {n m : Nat}
noncomputable section

def cap (es : Edges n m) : ℝ≥0 := (∑ i : Fin m, (es.get i).weight)+1

theorem heavier (es : Edges n m) (i : Fin m) : (es.get i).weight<cap es := by
  have sumBound := Finset.single_le_sum (f:=fun j : Fin m => (es.get j).weight) (fun j _ => zero_le) (mem_univ i)
  exact lt_of_le_of_lt sumBound (lt_add_one _)

def extend (es : Edges n m) (i : Fin (m+n)) : Kruskal.Edge (Fin (n+1)) ℝ≥0 :=
  Fin.addCases (fun e => ⟨(es.get e).left.castSucc,(es.get e).weight,(es.get e).right.castSucc⟩)
    (fun x => ⟨Fin.last n,cap es,x.castSucc⟩) i

def graph (es : Edges n m) := tagged (extend es)
def embed (d : Dart m) : Dart (m+n) := (Fin.castAdd n d.1,d.2)

theorem ends (es : Edges n m) (d : Dart m) :
    tail (graph es) (embed (n:=n) d)=(tail (PermanentBands.tagged es) d).castSucc ∧
    head (graph es) (embed (n:=n) d)=(head (PermanentBands.tagged es) d).castSucc := by
  obtain ⟨i,b⟩ := d;cases b <;> simp [graph,embed,tagged,extend,tail,head,PermanentBands.tagged,PermanentBands.record]

theorem compare (es : Edges n m) (d f : Dart m) :
    price (graph es) (embed (n:=n) d)≤price (graph es) (embed (n:=n) f) ↔
      price (PermanentBands.tagged es) d≤price (PermanentBands.tagged es) f := by
  simp only [graph,embed,tagged,extend,price,PermanentBands.tagged,PermanentBands.record,Prod.Lex.toLex_le_toLex,Fin.addCases_left]
  rfl

theorem connected (es : Edges n m) : Connected (graph es) := by
  intro S nonempty missing
  by_cases root : Fin.last n∈S
  · have outsideExists : ∃ v, v∉S := by
      by_contra! all
      exact missing (Finset.eq_univ_of_forall all)
    obtain ⟨v,outside⟩ := outsideExists
    obtain ⟨x,rfl⟩ | eq := Fin.eq_castSucc_or_eq_last v
    · exact ⟨(Fin.natAdd m x,false),by simpa [eligible,tail,head,graph,tagged,extend] using And.intro root outside⟩
    · exact False.elim (outside (eq ▸ root))
  · obtain ⟨v,within⟩ := nonempty
    obtain ⟨x,rfl⟩ | eq := Fin.eq_castSucc_or_eq_last v
    · exact ⟨(Fin.natAdd m x,true),by simpa [eligible,tail,head,graph,tagged,extend] using And.intro within root⟩
    · exact False.elim (root (eq ▸ within))

def rawIds (es : Edges n m) := (four (graph es) (connected es)).kept
def ids (es : Edges n m) : List (Fin m) :=
  (rawIds es).filterMap (Fin.addCases (motive := fun _ => Option (Fin m)) some (fun _ => none))

theorem projected (es : Edges n m) (i : Fin m) :
    i∈ids es ↔ Fin.castAdd n i∈rawIds es := by
  constructor
  · intro hi
    obtain ⟨j,kept,name⟩ := List.mem_filterMap.mp hi
    induction j using Fin.addCases with
    | left k => have eq : k=i := by simpa using name
                exact eq ▸ kept
    | right k => simp at name
  · intro hi
    exact List.mem_filterMap.mpr ⟨_,hi,by simp⟩

def side (S : Finset (Fin (n+1))) := (univ : Finset (Fin n)).filter (fun x => x.castSucc∈S)

theorem cross (es : Edges n m) (S : Finset (Fin (n+1))) (d : Dart m) :
    eligible (graph es) S (embed (n:=n) d) ↔ eligible (PermanentBands.tagged es) (side S) d := by
  simp [eligible,side,(ends es d).1,(ends es d).2]

theorem safe (es : Edges n m) (i : Fin m) (kept : i∈ids es) :
    (PermanentBands.tagged es).edge i∈Kruskal.forest (input (PermanentBands.tagged es)) := by
  obtain ⟨S,p,edge,eligible,low⟩ := (four (graph es) (connected es)).witnessed _ ((projected es i).mp kept)
  obtain ⟨j,dir⟩ := p
  change j=Fin.castAdd n i at edge
  subst j
  let d : Dart m := (i,dir)
  change TruncatedPrim.eligible (graph es) S (embed (n:=n) d) at eligible
  apply safe_minimum (PermanentBands.tagged es) (side S) d ((cross es S d).mp eligible)
  exact fun f fh => (compare es d f).mp (low _ ((cross es S f).mpr fh))

def collapse (fallback : Fin n) : Fin (n+1) → Fin n := Fin.lastCases fallback id

theorem light (es : Edges n m) (e : Fin m) {d : Dart (m+n)} (kept : d.1∈rawIds es)
    (cheap : price (graph es) d≤price (graph es) (embed (n:=n) (e,false))) :
    ∃ f : Dart m, d=embed (n:=n) f ∧ f.1∈ids es := by
  obtain ⟨j,dir⟩ := d
  induction j using Fin.addCases with
  | left i => exact ⟨(i,dir),rfl,(projected es i).mpr kept⟩
  | right x =>
    have w := Prod.Lex.monotone_fst_ofLex cheap
    have impossible : cap es≤(es.get e).weight := by simpa [price,graph,extend,tagged,embed] using w
    exact False.elim ((not_le_of_gt (heavier es e)) impossible)

theorem covers (es : Edges n m) (e : Fin m) :
    Walk (PermanentBands.tagged es) (ids es) ((es.get e).left) ((es.get e).right) := by
  let g := graph es
  let v := Fin.castAdd n e
  let all := (rawIds es).toFinset
  have reach := (four_passes g (connected es) (Nat.zero_lt_succ n)).2.1 (g.edge v).x (g.edge v).y
  have lifted : MSTCutReplacement.Reach g all (g.edge v).x (g.edge v).y :=
    reach.mono fun ⟨d,mem,u,w⟩ => ⟨d,List.mem_toFinset.mpr mem,u,w⟩
  have ok (i : Fin (m+n)) (mem : i∈all) : CutWitness g i :=
    (four g (connected es)).witnessed i (List.mem_toFinset.mp mem)
  have bounded := MSTCutReplacement.replacement g all v ok lifted
  let c := collapse (es.get e).left
  have project {x y : Fin (n+1)} (p : MSTCutReplacement.Reach g
      (all.filter (fun i => (g.edge i).cost≤(g.edge v).cost)) x y) :
      Walk (PermanentBands.tagged es) (ids es) (c x) (c y) := by
    induction p with
    | nil => exact .nil _
    | cons arc rest ih =>
      obtain ⟨d,hit,rfl,rfl⟩ := arc
      obtain ⟨mem,cheap⟩ := Finset.mem_filter.mp hit
      obtain ⟨f,rfl,keep⟩ := light es e (List.mem_toFinset.mp mem) cheap
      apply Bottleneck.Path.cons _ ih
      exact ⟨f,keep,by simp [c,g,(ends es f).1,collapse],by simp [c,g,(ends es f).2,collapse]⟩
  simpa [c,g,v,extend,graph,tagged,collapse] using project bounded

theorem exact_forest (es : Edges n m) :
    (ids es).toFinset=(PermanentBands.handles es).toFinset ∧
      (four (graph es) (connected es)).work≤40*((m+n)+(n+1)*Accounting.L (n+1)) := by
  refine ⟨?_,(four_passes (graph es) (connected es) (by omega)).2.2⟩
  ext i
  rw [List.mem_toFinset,List.mem_toFinset,ForestCuts.fixed _ _ (safe es) (covers es)]
  constructor
  · intro h; exact List.mem_map.mpr ⟨_,h,rfl⟩
  · intro h
    obtain ⟨f,mem,named⟩ := List.mem_map.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (Kruskal.forest_in_input _ mem)
    subst i; exact mem
end
end UndirectedSSSP.SpanningForest
