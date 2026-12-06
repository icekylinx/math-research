import NativePhysicalExtremes

/-! Absolute output ranks of front and rear banks at all old clock
ticks. One left-to-right pass threads the first free output rank and
writes a word for each possible placement tick. -/
namespace UndirectedSSSP.NativeSoftBodyFrameRanks
open NativeRegularExtremes (Frame)
open NativePhysicalExtremes (Position site)
open AffordablePlacement (span)
open OrderedCuts (rank)
open NativeCappedForest (ClockTree)

structure Pass where
  next : Nat
  words : List Nat

def walk : Frame t → Nat → List Nat → Pass
  | .leaf _,base,acc => ⟨base+1,base::base::base::acc⟩
  | .fork _ first last left right,base,acc =>
    let low := walk left (base+rank.lpack first.tree) (base::acc)
    let high := walk right low.next low.words
    ⟨high.next+rank.lpack last.tree,high.next::high.words⟩

def starts : Frame t → Nat → List Nat
  | .leaf _,base => [base,base,base]
  | .fork _ first _ l r,base =>
    let a := base+rank.lpack first.tree
    let b := a+rank.lpack l.tree
    base::(starts l a ++ starts r b ++ [b+rank.lpack r.tree])

theorem walked (f : Frame t) (base : Nat) (acc : List Nat) :
    (walk f base acc).next=base+rank.lpack f.tree ∧
      (walk f base acc).words=(starts f base).reverse++acc := by
  induction f generalizing base acc with
  | leaf => exact ⟨rfl,rfl⟩
  | fork w first last l r il ir =>
    let a := base+rank.lpack first.tree
    let low := walk l a (base::acc)
    obtain ⟨lv,lw⟩ := il a (base::acc)
    obtain ⟨rv,rw_⟩ := ir low.next low.words
    change low.next=_ at lv
    change low.words=_ at lw
    change (walk r low.next low.words).next+rank.lpack last.tree=_ ∧
      (walk r low.next low.words).next::(walk r low.next low.words).words=_
    rw [rv,rw_,lv,lw]
    simp [starts,a,Frame.tree,rank.lpack,List.append_assoc,Nat.add_assoc]

theorem volume (f : Frame t) (base : Nat) : (starts f base).length=span t+1 := by
  induction f generalizing base with
  | leaf => rfl
  | fork w first last l r il ir => simp [starts,span,il,ir];omega

/-- Offset inside its occupied bank. For the concrete placement pass it
is the occurrence ordinal, with the virtual prefix added for a real rear port. -/
def port : Frame t → Position t → Nat
  | .leaf _,_ => 0
  | .fork _ first _ _ _,.first x => rank (first.slot x)
  | .fork _ _ last _ _,.last x => rank (last.slot x)
  | .fork _ _ _ l _,.left p => port l p
  | .fork _ _ _ _ r,.right p => port r p

private theorem start_port (f : Frame t) (base : Nat) (p : Position t) :
    (starts f base)[p.tick]'(by rw [volume];exact Nat.lt_succ_of_le p.fits)+port f p=base+rank (site f p) := by
  induction f generalizing base with
  | leaf m =>
    cases p with
    | original => rfl
    | first x => rfl
    | last x => rfl
  | @fork l r w first last L R il ir =>
    let a := base+rank.lpack first.tree
    let b := a+rank.lpack L.tree
    cases p with
    | first x => rfl
    | last x =>
      have atEnd : span (.join l w r)=(starts L a++starts R b).length+1 := by simp [span,volume];omega
      change (base::((starts L a++starts R b)++[b+rank.lpack R.tree]))[span (.join l w r)]'(by rw [atEnd];simp)+
        rank (last.slot x)=base+(rank.lpack first.tree+(rank.lpack L.tree+rank.lpack R.tree+rank (last.slot x)))
      simp only [atEnd,List.getElem_cons_succ,List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
      simp [a,b,Nat.add_assoc]
    | left p =>
      have fits : p.tick<(starts L a).length := by rw [volume];exact Nat.lt_succ_of_le p.fits
      change (base::((starts L a++starts R b)++[b+rank.lpack R.tree]))[p.tick+1]'(by simp only [List.length_cons,List.length_append];omega)+
        port L p=base+(rank.lpack first.tree+rank (site L p))
      simp only [List.getElem_cons_succ,List.append_assoc,List.getElem_append_left fits,il]
      simp [a,Nat.add_assoc]
    | right p =>
      have inside : p.tick<(starts R b).length := by rw [volume];exact Nat.lt_succ_of_le p.fits
      have eq : p.tick+span l+2=((starts L a).length+p.tick)+1 := by rw [volume];omega
      change (base::((starts L a++starts R b)++[b+rank.lpack R.tree]))[p.tick+span l+2]'(by rw [eq];simp only [List.length_cons,List.length_append];omega)+
        port R p=base+(rank.lpack first.tree+(rank.lpack L.tree+rank (site R p)))
      simp only [eq,List.getElem_cons_succ,List.append_assoc,List.getElem_append_right (Nat.le_add_right ..),
        Nat.add_sub_cancel_left,List.getElem_append_left inside,ir]
      simp [a,b,Nat.add_assoc]

def table (f : Frame t) : Array Nat := (walk f 0 []).words.reverse.toArray

theorem size (f : Frame t) : (table f).size=span t+1 := by simp [table,(walked f 0 []).2,volume]

def lookup (words : Array Nat) (tick withinBank : Nat) : Nat := words[tick]?.getD 0+withinBank

theorem actual (f : Frame t) (p : Position t) : lookup (table f) p.tick (port f p)=rank (site f p) := by
  have fits : p.tick<(table f).size := by rw [size];exact Nat.lt_succ_of_le p.fits
  simp only [lookup,Array.getElem?_eq_getElem fits,Option.getD_some]
  simpa only [table,(walked f 0 []).2,List.append_nil,List.reverse_reverse,List.getElem_toArray,Nat.zero_add] using
    start_port f 0 p

end UndirectedSSSP.NativeSoftBodyFrameRanks
