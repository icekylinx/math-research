import NativePhysicalExtremes
import NativeColdLeaves

/-! Compile all fixed-leaf ranks from the actual input and output trees
of a placement pass. Front and rear groups are traversed once for their
size, while each native leaf emits one output offset. The physical run
never rebuilds the semantic frame to answer a handle query. -/
namespace UndirectedSSSP.NativeAssignedFixedProjection
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (site fixed)
open NativeColdLeaves (listed)
open OrderedCuts (rank)
open MarkTree (Site)

structure Size where
  width : Nat
  work : Nat

def volume : ClockTree→Size
  | .vertex _ => ⟨1,1⟩
  | .join l _ r => let L:=volume l;let R:=volume r;⟨L.width+R.width,L.work+R.work+1⟩

theorem counted (t : ClockTree) : (volume t).width=rank.lpack t ∧ (volume t).work+1=2*rank.lpack t := by
  induction t with
  | vertex => exact ⟨rfl,rfl⟩
  | join l w r il ir => simp only [volume,rank.lpack,il.1,ir.1,true_and];omega

structure Pass where
  next : Nat
  words : List Nat
  visits : Nat
  writes : Nat

def walk : ClockTree→ClockTree→Nat→List Nat→Pass
  | .join l _ r,.join a _ (.join (.join L _ R) _ b),off,acc =>
    let first:=volume a
    let low:=walk l L (off+first.width) acc
    let high:=walk r R low.next low.words
    let last:=volume b
    ⟨high.next+last.width,high.words,first.work+low.visits+high.visits+last.work+3,low.writes+high.writes⟩
  | _,u,off,acc => let sz:=volume u;⟨off+sz.width,off::acc,sz.work,1⟩

def build (old physical : ClockTree) := ((walk old physical 0 []).words.reverse).toArray
def read (ranks : Array Nat) (i : Nat) := (ranks[i]?).getD 0

theorem parsed {t : ClockTree} (f : Frame t) (off : Nat) (acc : List Nat) :
    (walk t f.tree off acc).next=off+rank.lpack f.tree ∧
      (walk t f.tree off acc).words=(listed t (fun x=>off+rank (site f (fixed x)))).reverse++acc ∧
      (walk t f.tree off acc).visits+1=2*rank.lpack f.tree ∧ (walk t f.tree off acc).writes=rank.lpack t := by
  induction f generalizing off acc with
  | leaf => exact ⟨rfl,rfl,rfl,rfl⟩
  | @fork l r w first last L R il ir =>
    let f:=Frame.fork w first last L R
    let a:=off+(volume first.tree).width
    let low:=walk l L.tree a acc
    let b:=low.next
    have one:=il a acc
    change low.next=_ ∧ low.words=_ ∧ low.visits+1=_ ∧ low.writes=_ at one
    have two:=ir b low.words
    have hr (x : Site l) : rank (site f (fixed (Site.left x)))=
        rank.lpack first.tree+rank (site L (fixed x)) := by
      change rank (site f (.left (fixed x)))=_
      generalize fixed x=z
      cases z <;> rfl
    have hs (x : Site r) : rank (site f (fixed (Site.right x)))=
        rank.lpack first.tree+(rank.lpack L.tree+rank (site R (fixed x))) := by
      change rank (site f (.right (fixed x)))=_
      generalize fixed x=z
      cases z <;> rfl
    have startL : a=off+rank.lpack first.tree := congrArg (off+·) (counted first.tree).1
    have startR : b=a+rank.lpack L.tree := one.1
    have left : (fun x : Site l=>off+rank (site f (fixed (Site.left x))))=
        fun x=>a+rank (site L (fixed x)) := by funext x;rw [hr,startL];omega
    have right : (fun x : Site r=>off+rank (site f (fixed (Site.right x))))=
        fun x=>b+rank (site R (fixed x)) := by funext x;rw [hs,startR,startL];omega
    change (walk r R.tree b low.words).next+(volume last.tree).width=_ ∧
      (walk r R.tree b low.words).words=(listed (.join l w r) (fun x=>off+rank (site f (fixed x)))).reverse++acc ∧
      (volume first.tree).work+low.visits+(walk r R.tree b low.words).visits+(volume last.tree).work+3+1=_ ∧
      low.writes+(walk r R.tree b low.words).writes=_
    refine ⟨?_,?_,?_,?_⟩
    · rw [two.1,(counted last.tree).1,startR,startL]
      simp only [Frame.tree,rank.lpack];omega
    · rw [two.2.1,one.2.1]
      simp only [listed,Function.comp_def,left,right,List.reverse_append,List.append_assoc]
    · have firstSize:=(counted first.tree).2
      have lastSize:=(counted last.tree).2
      have lowSize:=one.2.2.1
      have highSize:=two.2.2.1
      simp only [Frame.tree,rank.lpack]
      omega
    · exact congrArg₂ (·+·) one.2.2.2 two.2.2.2

theorem exact_rank {t : ClockTree} (f : Frame t) (x : Site t) :
    read (build t f.tree) (rank x)=rank (site f (fixed x)) := by
  have atX := NativeColdLeaves.reads t (fun z=>rank (site f (fixed z))) x
  have spec := (parsed f 0 []).2.1
  simp only [Nat.zero_add,List.append_nil] at spec
  simp only [read,build,spec,List.reverse_reverse,List.getElem?_toArray]
  rw [List.getElem?_eq_getElem (by rw [NativeColdLeaves.size];exact OrderedCuts.rank_lt x),atX] <;> rfl

theorem work {t : ClockTree} (f : Frame t) :
    let p:=walk t f.tree 0 []
    p.visits+3*p.writes≤2*rank.lpack f.tree+3*rank.lpack t := by
  have bill:=(parsed f 0 []).2.2
  dsimp only
  omega

end UndirectedSSSP.NativeAssignedFixedProjection
