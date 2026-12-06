import EulerAncestors

/-! Any Euler-interval minimum is the lowest common ancestor of its endpoint
visits, including repeated visits and ties. -/
namespace UndirectedSSSP.EulerLCA
open MSTTreeBuilder (Named)
open EulerTree (V visit extent)
open EulerAncestors (Proper Lowest)
variable {n m : Nat}

theorem interval {t : Named n m} (good : Proper t) (h : Int) (i j x : Nat) (stop : j<extent t)
    (minimum : RangeMin.Attains (fun k => (visit t h k).2) i (j+1) x) :
    Lowest t (visit t h x).1 (visit t h i).1 (visit t h j).1 := by
  induction good generalizing h i j x with
  | leaf v =>
    simpa only [visit, Named.root] using
      EulerAncestors.root_last (MSTTreeBuilder.root_mem (.vertex (m:=m) v))
  | @join l r d gl gr sep il ir =>
    obtain ⟨ix,xj,best⟩ := minimum
    let t := Named.join l d r
    let a := extent l
    let b := extent l+extent r
    have ap : 0<a := EulerTree.extent_pos _
    have bp : 0<extent r := EulerTree.extent_pos _
    change j<b+1 at stop
    change ∀ k, i≤k → k<j+1 → (visit t h x).2≤(visit t h k).2 at best
    have L (k : Nat) (ok : k<a) : visit t h k=visit l h k := if_pos ok
    have R (k : Nat) (lo : a≤k) (hi : k<b) : visit t h k=visit r (h+1) (k-a) := by
      change (if k<a then _ else if k<b then _ else _)=_
      rw [if_neg (by omega),if_pos hi]
    have End : visit t h b=(l.root,h) := by
      change (if b<a then _ else if b<b then _ else _)=_
      have ab : a≤b := Nat.le_add_right _ _
      rw [if_neg (by omega),if_neg (by omega)]
    have atLow (k : Nat) (ki : i≤k) (kj : k<j+1) (low : (visit t h k).2=h) :
        (visit t h x).1=l.root := by
      obtain ⟨_,above,atRoot⟩ := EulerTree.inside t h x
      have atMost := best k ki kj
      exact atRoot (by omega)
    change Lowest t (visit t h x).1 (visit t h i).1 (visit t h j).1
    by_cases last : j=b
    · have eq := atLow b (by omega) (by omega) (congrArg Prod.snd End)
      rw [eq,last,End]
      exact EulerAncestors.root_last (EulerTree.inside t h i).1
    by_cases left : j<a
    · have xi := L x (by omega)
      have ii := L i (by omega)
      have jj := L j left
      rw [xi,ii,jj]
      apply EulerAncestors.on_left sep
      refine il h i j x left ⟨ix,xj,fun k ki kj => ?_⟩
      have opt := best k ki kj
      rwa [xi,L k (by omega)] at opt
    by_cases right : a≤i
    · have xi := R x (by omega) (by omega)
      have ii := R i right (by omega)
      have jj := R j (by omega) (by omega)
      rw [xi,ii,jj]
      apply EulerAncestors.on_right sep
      have endR : j-a<extent r := by dsimp [a,b] at *;omega
      refine ir (h+1) (i-a) (j-a) (x-a) endR ⟨by omega,by omega,fun k ki kj => ?_⟩
      have opt := best (k+a) (by omega) (by omega)
      rwa [xi,R (k+a) (by omega) (by omega),Nat.add_sub_cancel] at opt
    · have e := L (a-1) (by omega)
      have endL : visit t h (a-1)=(l.root,h) := e.trans (EulerTree.last l h)
      have eq := atLow (a-1) (by omega) (by omega) (congrArg Prod.snd endL)
      rw [eq,L i (by omega),R j (by omega) (by omega)]
      exact EulerAncestors.crosses sep (EulerTree.inside l h i).1 (EulerTree.inside r (h+1) (j-a)).1

def walkArray (t : Named n m) := ((EulerTree.compile t 0).2 []).toArray
def entry (t : Named n m) (v : Array (EulerTree.Entry n)) (i : Nat) := if h : i<v.size then v[i] else (t.root,0)

theorem array_correct (t : Named n m) (i : Nat) (hi : i<extent t) :
    entry t (walkArray t) i=visit t 0 i := by
  simp [entry,walkArray,(EulerTree.materializes t 0).2,List.getElem?_eq_getElem,hi,EulerTree.at_index,
    show i<(EulerTree.entries t 0).length by simpa using hi]

def depth (a : Array (EulerTree.Entry n)) (i : Nat) : Int := (a[i]?).elim 0 Prod.snd

theorem array_depth (t : Named n m) (i : Nat) (ok : i<extent t) :
    depth (walkArray t) i=(visit t 0 i).2 := by
  have qi : i<(walkArray t).size := by simpa [walkArray,(EulerTree.materializes t 0).2] using ok
  have q := congrArg Prod.snd (array_correct t i ok)
  simpa [depth,entry,qi,Array.getElem?_eq_getElem] using q

structure Oracle (n m : Nat) where
  walk : Array (EulerTree.Entry n)
  idx : EulerRMQ.Index walk.size (RMQSize.size walk.size)

def prepare (t : Named n m) : Oracle n m :=
  let a := walkArray t
  ⟨a,EulerRMQ.build (depth a) a.size (RMQSize.size a.size)⟩

def lookup (t : Named n m) (q : Oracle n m) (i j : Nat) :=
  entry t q.walk (EulerRMQ.query (depth q.walk) q.idx i j)

theorem lookup_correct {t : Named n m} (proper : Proper t) (i j : Nat) (ij : i≤j) (ok : j<extent t) :
    Lowest t (lookup t (prepare t) i j).1 (visit t 0 i).1 (visit t 0 j).1 ∧
      RMQSize.setupCells (walkArray t).size≤40*(extent t+1) := by
  let a := walkArray t
  have len : a.size=extent t := by simp [a,walkArray,(EulerTree.materializes t 0).2]
  have unit : SignBlocks.UnitSteps (depth a) a.size := by
    intro k valid
    have k1 : k+1<extent t := by omega
    rw [array_depth t _ k1,array_depth t _ (by omega)]
    exact EulerTree.unit t 0 k k1
  let x := EulerRMQ.query (depth a) (EulerRMQ.build (depth a) a.size (RMQSize.size a.size)) i j
  have ⟨best,work⟩ := RMQSize.index (depth a) a.size i j unit ij (by omega)
  change RangeMin.Attains (depth a) i (j+1) x at best
  have xx : x<extent t := by have := best.2.1;omega
  have reg : RangeMin.Attains (fun k => (visit t 0 k).2) i (j+1) x := by
    refine ⟨best.1,best.2.1,fun k ki kj => ?_⟩
    have q := best.2.2 k ki kj
    rwa [array_depth t _ xx,array_depth t _ (by omega)] at q
  have result := interval proper 0 i j x ok reg
  change Lowest t (entry t a x).1 _ _ ∧ _
  rw [array_correct t x xx]
  exact ⟨result,by simpa only [←len] using work⟩

end UndirectedSSSP.EulerLCA
