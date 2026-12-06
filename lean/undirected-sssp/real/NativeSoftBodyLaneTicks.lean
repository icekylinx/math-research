import NativeSoftBodyEulerWords
import NativeLaneAnchors

/-! Translate old placement ticks into the fixed sixteen-lane tree. An
old branch contributes two endpoint words. The middle word at an old
leaf adds the requested lane's four-level port offset. -/
namespace UndirectedSSSP.NativeSoftBodyLaneTicks
open NativeSoftBodyEulerWords (Layout prepare interval tour)
open NativePhysicalExtremes (Position)
open NativeFiberRefinement (packet port)
open NativeCappedForest (ClockTree)
open AffordablePlacement (span oldSlot)
open NativeLaneAnchors (tree lift)
open OrderedCuts (rank)
open MarkTree (Site)

private theorem span_size (g : ClockTree) : span g=NativeClockLCA.size g+rank.lpack g := by
  induction g with
  | vertex => rfl
  | join l w r il ir => simp only [span,NativeClockLCA.size,rank.lpack,il,ir];omega

private def expanded (x : Layout t) := interval x+75*(interval x-tour x)

theorem expanded_exact (g : ClockTree) (ν : ℝ) : expanded (prepare g)=span (tree ν g) := by
  have width : span (tree ν g)=span g+75*rank.lpack g := by
    induction g generalizing ν with
    | vertex => rfl
    | join l w r il ir => simp only [tree,span,rank.lpack,il,ir,Nat.mul_add];omega
  simp only [expanded,NativeSoftBodyEulerWords.interval_exact,NativeSoftBodyEulerWords.tour_exact,width]
  rw [span_size];omega

def packetSpan : Nat → Nat
  | 0 => 2
  | d+1 => 2*packetSpan d+3

private theorem shape (ν : ℝ) (d : Nat) : span (packet ν d)=packetSpan d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [packet,span,packetSpan,ih,Nat.two_mul]

def localSlot : Nat → Nat → Nat
  | 0,_ => 1
  | d+1,i => if i<2^d then localSlot d i+1 else localSlot d (i-2^d)+packetSpan d+2

private theorem local_exact (ν : ℝ) (d : Nat) (x : Site (packet ν d)) :
    localSlot d (rank x)=oldSlot x := by
  induction d with
  | zero => cases x; rfl
  | succ d ih =>
    cases x with
    | left y =>
      have fits := OrderedCuts.rank_lt y
      rw [NativeFiberRefinement.leaves] at fits
      simp [localSlot,rank,oldSlot,fits,ih]
    | right y =>
      simp [localSlot,rank,oldSlot,NativeFiberRefinement.leaves,shape,ih]

abbrev Word := Nat × Bool

def absolute (word : Word) (k : Fin 16) :=
  if word.2 then word.1+localSlot 4 k.val else word.1

def emit : Layout t → Nat → List Word → List Word
  | .leaf _,base,tail => (base,false)::(base,true)::(base+77,false)::tail
  | .fork a _ b _ _,base,tail =>
    let last := base+expanded a+expanded b+3
    (base,false)::emit a (base+1) (emit b (base+expanded a+2) ((last,false)::tail))

def words : ClockTree → Nat → List Word
  | .vertex _,base => [(base,false),(base,true),(base+77,false)]
  | .join l _ r,base =>
    (base,false)::(words l (base+1) ++ words r (base+span (tree 0 l)+2) ++ [(base+span (tree 0 l)+span (tree 0 r)+3,false)])

theorem emit_exact (g : ClockTree) (base : Nat) (tail : List Word) :
    emit (prepare g) base tail=words g base++tail := by
  induction g generalizing base tail with
  | vertex => rfl
  | join l w r il ir =>
    simp only [prepare,emit,expanded_exact l 0,expanded_exact r 0,il,ir,words,List.cons_append,List.append_assoc,List.nil_append]

theorem volume (g : ClockTree) (base : Nat) : (words g base).length=span g+1 := by
  induction g generalizing base with
  | vertex => rfl
  | join l w r il ir => simp [words,span,il,ir];omega

private theorem price_irrelevant (g : ClockTree) (ν : ℝ) : span (tree ν g)=span (tree 0 g) :=
  (expanded_exact g ν).symm.trans (expanded_exact g 0)

private theorem get (g : ClockTree) (base : Nat) (ν : ℝ) (p : Position g) (k : Fin 16) :
    absolute ((words g base)[p.tick]'(by rw [volume];exact Nat.lt_succ_of_le p.fits)) k=base+(lift ν p k).tick := by
  induction g generalizing ν base with
  | vertex m =>
    cases p with
    | original =>
      change base+localSlot 4 k.val=base+(NativePhysicalExtremes.fixed (port ν 4 k)).tick
      rw [(NativePhysicalExtremes.fixed_coords _).2,←NativeFiberRefinement.port_rank ν 4 k]
      exact congrArg (base+·) (local_exact ν 4 _)
    | first x => exact (Nat.add_zero _).symm
    | last x => rfl
  | join l w r il ir =>
    let a := base+1
    let b := base+span (tree 0 l)+2
    let tail : Word := (base+span (tree 0 l)+span (tree 0 r)+3,false)
    cases p with
    | first x => exact (Nat.add_zero _).symm
    | last x =>
      have last : span (.join l w r)=(words l a++words r b).length+1 := by simp [span,volume];omega
      change absolute (((base,false)::((words l a++words r b)++[tail]))[span (.join l w r)]'(by rw [last];simp)) k=base+span (tree ν (.join l w r))
      simp only [last,List.getElem_cons_succ,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
      simp only [tail,absolute,Bool.false_eq_true,ite_false,tree,span]
      rw [price_irrelevant l (min ν w),price_irrelevant r (min ν w)]
      omega
    | left p =>
      have fits : p.tick<(words l a).length := by rw [volume];exact Nat.lt_succ_of_le p.fits
      change absolute (((base,false)::((words l a++words r b)++[tail]))[p.tick+1]'(by simp only [List.length_cons,List.length_append];omega)) k=base+((lift (min ν w) p k).tick+1)
      simp only [List.getElem_cons_succ,List.append_assoc,List.getElem_append_left fits,il a (min ν w)]
      dsimp [a];omega
    | right p =>
      have fits : p.tick<(words r b).length := by rw [volume];exact Nat.lt_succ_of_le p.fits
      have eq : p.tick+span l+2=((words l a).length+p.tick)+1 := by rw [volume];omega
      change absolute (((base,false)::((words l a++words r b)++[tail]))[p.tick+span l+2]'(by rw [eq];simp only [List.length_cons,List.length_append];omega)) k=
        base+((lift (min ν w) p k).tick+span (tree (min ν w) l)+2)
      simp only [eq,List.getElem_cons_succ,List.append_assoc,List.getElem_append_right (Nat.le_add_right ..),
        Nat.add_sub_cancel_left,List.getElem_append_left fits,ir b (min ν w)]
      rw [price_irrelevant l (min ν w)]
      dsimp [b];omega

def table (g : ClockTree) : Array Word := (emit (prepare g) 0 []).toArray

def lookup (tab : Array Word) (tick : Nat) (k : Fin 16) := absolute (tab[tick]?.getD (0,false)) k

theorem actual (g : ClockTree) (ν : ℝ) (p : Position g) (k : Fin 16) :
    lookup (table g) p.tick k=(lift ν p k).tick := by
  have fits : p.tick<(table g).size := by simp only [table,emit_exact,List.append_nil,List.size_toArray,volume];exact Nat.lt_succ_of_le p.fits
  simp only [lookup,Array.getElem?_eq_getElem fits,Option.getD_some]
  simpa only [table,emit_exact,List.append_nil,List.getElem_toArray,Nat.zero_add] using get g 0 ν p k

end UndirectedSSSP.NativeSoftBodyLaneTicks
