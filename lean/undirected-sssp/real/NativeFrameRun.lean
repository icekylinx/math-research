import NativeCutTable

/-! The native interpreter threads one live-cut array through its entire state-dependent
execution. A branch writes its middle slot once on entry; descendants and later siblings
can leave their old slots in place. An observer reads the array at the instant of firing. -/

noncomputable section

namespace UndirectedSSSP.NativeFrameRun

open NativeCuts (Cut Slice)
open NativeSchedule (Plan)
open NativeCutPatches (Width Index Visit)
open NativeCutTable (Face extent enter leaf)
open NativeClockLCA (size offset)
open NativeFrameIndex (slot)
open MarkTree (Site)
open ProxyCalendar (Fire)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Snapshot where
  event : Fire
  address : Nat
  data : Array Face

/-- Output is accumulated as a difference list, once per reported callback. -/
structure Output (A : Type*) where
  write : List A → List A
  append_tail : ∀ tail, write tail = write [] ++ tail

def Output.empty : Output A := ⟨id,fun _ => rfl⟩
def Output.one (a : A) : Output A := ⟨(a::·),fun _ => rfl⟩
def Output.append (a b : Output A) : Output A :=
  ⟨fun tail => a.write (b.write tail),fun tail => by rw [a.append_tail,b.append_tail tail,a.append_tail (b.write []),List.append_assoc]⟩
def Output.values (a : Output A) := a.write []

private theorem joined_values (a b : Output A) : (a.append b).values = a.values ++ b.values := a.append_tail _

structure Result (σ A : Type*) where
  state : σ
  data : Array Face
  count : Nat
  writes : Nat
  out : Output A

def silent (state : σ) (data : Array Face) : Result σ A := ⟨state,data,0,0,.empty⟩

def combine (first second : Result σ A) (extra : Nat) : Result σ A :=
  ⟨second.state,second.data,first.count+second.count,first.writes+second.writes+extra,first.out.append second.out⟩

/-- Each branch entry installs one cut pair before either child runs. The final
array of the left child is passed directly to the right child. The observer decides
what to retain, for example just a true-LCA cut query result. -/
def run (observe : Snapshot → A) : {g : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} →
    Plan σ g lo hi → Index g → Nat → Array Face → Nat → σ → Result σ A
  | _,_,_,.skip _,_,_,data,_,s => silent s data
  | _,_,_,.choose _ choose,idx,base,data,serial,s => run observe (choose s) idx base data serial s
  | _,lo,hi,.leaf _ _ action,_,base,data,serial,s => by
    classical
    exact match action.pending s with
    | none => silent s data
    | some f =>
      if NativeSchedule.Contains lo hi f.key then
        let issued := {f with serial := serial}
        let cache := leaf data base hi
        ⟨action.business issued s,cache,1,1,.one (observe ⟨issued,base,cache⟩)⟩
      else silent s data
  | _,_,_,.cell cell left right,.node lw _ li ri,base,data,serial,s =>
    let first := run observe left li (base+1) (enter data base lw cell) serial s
    let last := run observe right ri (base+extent lw+2) first.data (serial+first.count) first.state
    combine first last 1
  | _,_,_,.within _ child _,idx,base,data,serial,s => run observe child idx base data serial s
  | _,_,_,.next before _ after,idx,base,data,serial,s =>
    let first := run observe before idx base data serial s
    let last := run observe after idx base first.data (serial+first.count) first.state
    combine first last 0

/-- All stores and all visible snapshots preserve slots outside their Euler interval. -/
structure Local (base width : Nat) (old new : Array Face) : Prop where
  size : new.size=old.size
  outside : ∀ i, i<base ∨ base+width≤i → new[i]?=old[i]?

private theorem Local.refl (base width : Nat) (data : Array Face) : Local base width data data :=
  ⟨rfl,fun _ _ => rfl⟩

private theorem Local.trans {base width a b c} (early : Local base width a b) (later : Local base width b c) :
    Local base width a c := ⟨later.size.trans early.size,fun i out => (later.outside i out).trans (early.outside i out)⟩

private theorem Local.widen {lo width base k a b} (inside : Local lo width a b) (starts : base ≤ lo)
    (ends : lo+width ≤ base+k) : Local base k a b :=
  ⟨inside.size,fun i out => inside.outside i (by omega)⟩

private theorem cell_local {l r : MarkTree.Tree ℝ} (lw : Width l) (cell : Slice ℝ) (base : Nat) (data : Array Face) :
    Local base (size (.join l cell.width r)) data (enter data base lw cell) := by
  refine ⟨Array.size_setIfInBounds ..,fun i out => ?_⟩
  apply Array.getElem?_setIfInBounds_ne
  simp only [size] at out
  rw [NativeCutTable.extent_exact]
  omega

private theorem cell_written {l r : MarkTree.Tree ℝ} (lw : Width l) (cell : Slice ℝ) (base : Nat) (data : Array Face)
    (room : base+size (.join l cell.width r)≤data.size) :
    (enter data base lw cell)[base+size l+1]? = some (NativeCutTable.fromCell cell) := by
  have bounds : base+size l+1 < data.size := by simp only [size] at room; omega
  simp only [enter,NativeCutTable.extent_exact,Array.getElem?_setIfInBounds_self_of_lt bounds]

private theorem leaf_local (base : Nat) (data : Array Face) (cut : Cut ℝ) : Local base 1 data (leaf data base cut) := by
  refine ⟨Array.size_setIfInBounds ..,fun i out => ?_⟩
  apply Array.getElem?_setIfInBounds_ne
  omega

/-- Each active branching ancestor retains its complete current entry in its
static middle slot, including the nominal value used for a warm correction. -/
def Frames : {g : MarkTree.Tree ℝ} → NativeCutPatches.Path g → Nat → Array Face → Prop
  | _,.leaf _ _,_,_ => True
  | _,.left cell lw _ child,base,data =>
    data[base+extent lw+1]?=some (NativeCutTable.fromCell cell) ∧ Frames child (base+1) data
  | _,.right cell lw _ child,base,data =>
    data[base+extent lw+1]?=some (NativeCutTable.fromCell cell) ∧ Frames child (base+extent lw+2) data

/-- The callback can issue any number of leaf-offset queries against this one array. -/
structure Located {g : MarkTree.Tree ℝ} (base : Nat) (old : Array Face) (s : Snapshot) (v : Visit g) : Prop where
  event : s.event=v.event
  address : s.address=base+offset v.path.site
  locality : Local base (size g) old s.data
  cuts : ∀ t : Site g, NativeCutTable.read s.data (base+slot v.path.site t) (offset v.path.site) (offset t) = some (v.path.cuts t)
  frames : Frames v.path base s.data

private theorem Located.before {g : MarkTree.Tree ℝ} {base : Nat} {old mid : Array Face} {s : Snapshot} {v : Visit g}
    (loc : Located base mid s v) (early : Local base (size g) old mid) : Located base old s v :=
  ⟨loc.event,loc.address,early.trans loc.locality,loc.cuts,loc.frames⟩

private theorem Located.left {l r : MarkTree.Tree ℝ} {base : Nat} {old mid : Array Face} {s : Snapshot}
    {v : Visit l} (lw : Width l) (rw : Width r) (cell : Slice ℝ) (loc : Located (base+1) mid s v)
    (previous : Local base (size (.join l cell.width r)) old mid)
    (written : mid[base+size l+1]?=some (NativeCutTable.fromCell cell)) :
    Located base old s (Visit.left cell lw rw v) := by
  refine ⟨loc.event,?_,previous.trans (loc.locality.widen (by omega) (by simp only [size]; omega)),?_,?_⟩
  · simpa only [Visit.left,NativeCutPatches.Path.site,offset,Nat.add_assoc] using loc.address
  · intro t
    cases t with
    | left t =>
      simpa only [Visit.left,NativeCutPatches.Path.site,slot,offset,NativeCutPatches.Path.cuts,
        NativeCalendarCoverage.View.left,NativeCalendarCoverage.View.identity,PhysicalBusiness.leftView,
        id_eq,NativeCutTable.read,Nat.add_le_add_iff_left,Nat.add_assoc] using loc.cuts t
    | right t =>
      have untouched := loc.locality.outside (base+size l+1) (.inr (by omega))
      have side : ¬ size l+2+offset t ≤ 1+offset v.path.site := by have := NativeClockLCA.offset_lt v.path.site; omega
      simp only [Visit.left,NativeCutPatches.Path.site,slot,offset,NativeCutTable.read,side,↓reduceIte,NativeCutPatches.Path.cuts,
        NativeCalendarCoverage.View.left,NativeCalendarCoverage.View.identity,PhysicalBusiness.leftView,id_eq]
      rw [show base+(size l+1) = base+size l+1 by omega,untouched,written]
      rfl
  · refine ⟨?_,loc.frames⟩
    rw [NativeCutTable.extent_exact]
    exact (loc.locality.outside _ (.inr (by omega))).trans written

private theorem Located.right {l r : MarkTree.Tree ℝ} {base : Nat} {old mid : Array Face} {s : Snapshot}
    {v : Visit r} (lw : Width l) (rw : Width r) (cell : Slice ℝ) (loc : Located (base+extent lw+2) mid s v)
    (previous : Local base (size (.join l cell.width r)) old mid)
    (written : mid[base+size l+1]?=some (NativeCutTable.fromCell cell)) :
    Located base old s (Visit.right cell lw rw v) := by
  have width := NativeCutTable.extent_exact lw
  refine ⟨loc.event,?_,previous.trans (loc.locality.widen (by omega) (by simp only [size]; omega)),?_,?_⟩
  · simpa only [Visit.right,NativeCutPatches.Path.site,offset,width,Nat.add_assoc] using loc.address
  · intro t
    cases t with
    | left t =>
      have untouched := loc.locality.outside (base+size l+1) (.inl (by omega))
      have side : 1+offset t ≤ size l+2+offset v.path.site := by have := NativeClockLCA.offset_lt t; omega
      simp only [Visit.right,NativeCutPatches.Path.site,slot,offset,NativeCutTable.read,side,↓reduceIte,NativeCutPatches.Path.cuts,
        NativeCalendarCoverage.View.right,NativeCalendarCoverage.View.identity,PhysicalBusiness.rightView,id_eq]
      rw [show base+(size l+1) = base+size l+1 by omega,untouched,written]
      rfl
    | right t =>
      simpa only [Visit.right,NativeCutPatches.Path.site,slot,offset,NativeCutPatches.Path.cuts,
        NativeCalendarCoverage.View.right,NativeCalendarCoverage.View.identity,PhysicalBusiness.rightView,
        id_eq,NativeCutTable.read,Nat.add_le_add_iff_left,width,Nat.add_assoc] using loc.cuts t
  · refine ⟨?_,loc.frames⟩
    rw [width]
    exact (loc.locality.outside _ (.inl (by omega))).trans written

def Emits (observe : Snapshot → A) (base : Nat) (old : Array Face) (a : A) (v : Visit g) : Prop :=
  ∃ s, a=observe s ∧ Located base old s v

private theorem append_pairs {R : A → B → Prop} {xs ys us vs} (left : List.Forall₂ R xs us)
    (right : List.Forall₂ R ys vs) : List.Forall₂ R (xs++ys) (us++vs) := by
  induction left with
  | nil => exact right
  | cons hx _ ih => exact .cons hx ih

/-- The incremental execution publishes exactly the original callbacks with their
true cuts, preserving both user state and serial convention. -/
theorem correct {σ A : Type*} (observe : Snapshot → A) {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ g lo hi) (idx : Index g) (base : Nat) (data : Array Face) (serial : Nat) (state : σ)
    (room : base+size g ≤ data.size) :
    let measured := run observe plan idx base data serial state
    let native := NativeCutPatches.run plan idx serial state
    measured.state=native.1 ∧ measured.count=native.2.length ∧ Local base (size g) data measured.data ∧
    List.Forall₂ (Emits observe base data) measured.out.values native.2 := by
  induction plan generalizing base data serial state with
  | skip => exact ⟨rfl,rfl,.refl _ _ _,.nil⟩
  | choose _ _ ih => exact ih state idx base data serial state room
  | @leaf mark lo hi bounds action =>
    cases ask : action.pending state with
    | none =>
      simp only [run,NativeCutPatches.run,ask]
      exact ⟨rfl,rfl,.refl _ _ _,.nil⟩
    | some f =>
      by_cases live : NativeSchedule.Contains lo hi f.key
      · simp only [run,NativeCutPatches.run,ask,live,↓reduceIte,Output.values,Output.one]
        let issued := {f with serial := serial}
        let snap : Snapshot := ⟨issued,base,leaf data base hi⟩
        refine ⟨by trivial,by trivial,leaf_local base data hi,.cons ⟨snap,rfl,⟨rfl,by simp [snap,offset,NativeCutPatches.Path.site],?_,?_,trivial⟩⟩ .nil⟩
        · exact leaf_local base data hi
        · intro t
          cases t
          have inside : base<data.size := by simp only [size] at room; omega
          simp [snap,slot,offset,NativeCutPatches.Path.site,NativeCutPatches.Path.cuts,NativeCutTable.read,leaf,
            Array.getElem?_setIfInBounds_self_of_lt inside]
      · simp only [run,NativeCutPatches.run,ask,live,↓reduceIte]
        exact ⟨rfl,rfl,.refl _ _ _,.nil⟩
  | @cell l r cell left right il ir =>
    cases idx with
    | node lw rw li ri =>
      let first := run observe left li (base+1) (enter data base lw cell) serial state
      let then_ := run observe right ri (base+extent lw+2) first.data (serial+first.count) first.state
      let oldL := NativeCutPatches.run left li serial state
      let oldR := NativeCutPatches.run right ri (serial+oldL.2.length) oldL.1
      have cellLocal := cell_local (r := r) lw cell base data
      have mark := cell_written lw cell base data room
      have width := NativeCutTable.extent_exact lw
      have enough : base+1+size l ≤ (enter data base lw cell).size := by rw [cellLocal.size]; simp only [size] at room; omega
      obtain ⟨ls,lc,lf,le⟩ := il li (base+1) (enter data base lw cell) serial state enough
      change first.state=oldL.1 at ls
      change first.count=oldL.2.length at lc
      change Local (base+1) (size l) (enter data base lw cell) first.data at lf
      have firstLocal := cellLocal.trans (lf.widen (by omega) (by simp only [size]; omega))
      have kept := (lf.outside (base+size l+1) (.inr (by omega))).trans mark
      have enoughR : base+extent lw+2+size r ≤ first.data.size := by rw [firstLocal.size]; simp only [size] at room; omega
      obtain ⟨rs,rc,rf,re⟩ := ir ri (base+extent lw+2) first.data (serial+first.count) first.state enoughR
      change then_.state=(NativeCutPatches.run right ri (serial+first.count) first.state).1 at rs
      change then_.count=(NativeCutPatches.run right ri (serial+first.count) first.state).2.length at rc
      change List.Forall₂ _ then_.out.values (NativeCutPatches.run right ri (serial+first.count) first.state).2 at re
      rw [ls,lc] at rs rc re
      change then_.state=oldR.1 ∧ first.count+then_.count = (oldL.2.map _ ++ oldR.2.map _).length ∧
        Local base (size (.join l cell.width r)) data then_.data ∧ List.Forall₂ _ (first.out.append then_.out).values _
      refine ⟨rs,by simp [lc,rc,oldR],firstLocal.trans (rf.widen (by omega) (by simp only [size]; omega)),?_⟩
      rw [joined_values]
      apply append_pairs
      · apply List.forall₂_map_right_iff.mpr
        exact le.imp (fun _ _ ⟨s,out,loc⟩ => ⟨s,out,loc.left lw rw cell cellLocal mark⟩)
      · apply List.forall₂_map_right_iff.mpr
        exact re.imp (fun _ _ ⟨s,out,loc⟩ => ⟨s,out,loc.right lw rw cell firstLocal kept⟩)
  | within _ _ _ ih => exact ih idx base data serial state room
  | next before _ after il ir =>
    let first := run observe before idx base data serial state
    let then_ := run observe after idx base first.data (serial+first.count) first.state
    let oldL := NativeCutPatches.run before idx serial state
    let oldR := NativeCutPatches.run after idx (serial+oldL.2.length) oldL.1
    obtain ⟨ls,lc,lf,le⟩ := il idx base data serial state room
    change first.state=oldL.1 at ls
    change first.count=oldL.2.length at lc
    change Local base _ data first.data at lf
    obtain ⟨rs,rc,rf,re⟩ := ir idx base first.data (serial+first.count) first.state (lf.size ▸ room)
    change then_.state=(NativeCutPatches.run after idx (serial+first.count) first.state).1 at rs
    change then_.count=(NativeCutPatches.run after idx (serial+first.count) first.state).2.length at rc
    change List.Forall₂ _ then_.out.values (NativeCutPatches.run after idx (serial+first.count) first.state).2 at re
    rw [ls,lc] at rs rc re
    change then_.state=oldR.1 ∧ first.count+then_.count=(oldL.2++oldR.2).length ∧
      Local base _ data then_.data ∧ List.Forall₂ _ (first.out.append then_.out).values _
    refine ⟨rs,by simp [lc,rc,oldR],lf.trans rf,?_⟩
    rw [joined_values]
    exact append_pairs le (re.imp (fun _ _ ⟨s,out,loc⟩ => ⟨s,out,loc.before lf⟩))

/-- At the root, the callback uses the maintained physical offset as well as the two
indexed reads. The node address and cut both agree with the native observation. -/
theorem Located.query {g : MarkTree.Tree ℝ} {data : Array Face} {s : Snapshot} {v : Visit g}
    (current : Located 0 data s v) (t : Site g) :
    NativeCutTable.query (NativeClockLCA.prepare g) s.data s.address (offset t) = some (v.reading.cut t) := by
  rw [current.address,Nat.zero_add,NativeCutTable.query,NativeFrameIndex.query_slot]
  simpa only [Nat.zero_add,Visit.reading] using current.cuts t

/-- Count just the branch-cell entries chosen by the native program, using its own
post-business state and issued serial to select each continuation. -/
def cellEntries : {g : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} →
    Plan σ g lo hi → Index g → Nat → σ → Nat
  | _,_,_,.skip _,_,_,_ => 0
  | _,_,_,.leaf ..,_,_,_ => 0
  | _,_,_,.choose _ choose,idx,serial,s => cellEntries (choose s) idx serial s
  | _,_,_,.cell _ left right,.node _ _ li ri,serial,s =>
    let first := NativeCutPatches.run left li serial s
    cellEntries left li serial s + cellEntries right ri (serial+first.2.length) first.1 + 1
  | _,_,_,.within _ child _,idx,serial,s => cellEntries child idx serial s
  | _,_,_,.next before _ after,idx,serial,s =>
    let first := NativeCutPatches.run before idx serial s
    cellEntries before idx serial s + cellEntries after idx (serial+first.2.length) first.1

theorem writes_exact {σ A : Type*} (observe : Snapshot → A) {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ g lo hi) (idx : Index g) (base : Nat) (data : Array Face) (serial : Nat) (state : σ)
    (room : base+size g ≤ data.size) :
    (run observe plan idx base data serial state).writes =
      cellEntries plan idx serial state + (NativeCutPatches.run plan idx serial state).2.length := by
  induction plan generalizing base data serial state with
  | skip => rfl
  | choose _ _ ih => exact ih state idx base data serial state room
  | @leaf mark lo hi bounds action =>
    cases ask : action.pending state with
    | none => simp [run,NativeCutPatches.run,ask,cellEntries,silent]
    | some f =>
      by_cases live : NativeSchedule.Contains lo hi f.key <;> simp [run,NativeCutPatches.run,ask,live,cellEntries,silent]
  | @cell l r c left right il ir =>
    cases idx with
    | node lw rw li ri =>
      let old := NativeCutPatches.run left li serial state
      let first := run observe left li (base+1) (enter data base lw c) serial state
      have loc := cell_local (r := r) lw c base data
      have enough : base+1+size l ≤ (enter data base lw c).size := by rw [loc.size]; simp only [size] at room; omega
      obtain ⟨ls,lc,lf,_⟩ := correct observe left li (base+1) (enter data base lw c) serial state enough
      have cost := il li (base+1) (enter data base lw c) serial state enough
      change first.state=old.1 at ls
      change first.count=old.2.length at lc
      have remain : base+extent lw+2+size r ≤ first.data.size := by
        rw [lf.size,loc.size,NativeCutTable.extent_exact]
        simp only [size] at room
        omega
      have next := ir ri (base+extent lw+2) first.data (serial+first.count) first.state remain
      simp only [run,combine,cellEntries,NativeCutPatches.run,List.length_append,List.length_map]
      change first.writes + (run observe right ri _ first.data (serial+first.count) first.state).writes + 1 = _
      change first.writes = _ at cost
      rw [cost,next,ls,lc]
      dsimp only [old]
      omega
  | within _ _ _ ih => exact ih idx base data serial state room
  | next before _ after il ir =>
    let old := NativeCutPatches.run before idx serial state
    let first := run observe before idx base data serial state
    obtain ⟨ls,lc,lf,_⟩ := correct observe before idx base data serial state room
    change first.state=old.1 at ls
    change first.count=old.2.length at lc
    have one := il idx base data serial state room
    have two := ir idx base first.data (serial+first.count) first.state (lf.size ▸ room)
    simp only [run,combine,cellEntries,NativeCutPatches.run,List.length_append]
    change first.writes + (run observe after idx base first.data (serial+first.count) first.state).writes + 0 = _
    change first.writes = _ at one
    rw [one,two,ls,lc]
    dsimp only [old]
    omega

end UndirectedSSSP.NativeFrameRun
