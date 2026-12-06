import NativeBranchHandles


/-! Cache the release and completion handles of every fine site. For
each crossing original row the low completion and high release are
already present and have strictly increasing physical times. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchBarriers

open scoped NNReal
open LocalArms (Uses)
variable {nv ne branchBound : Nat} (G : NativeBranchCalendarGeometry.Geometry nv ne branchBound)
set_option quotPrecheck false
local notation "Q" => nv
local notation "parts" => NativeBranchComponents.comparison G
local notation "Block" => NativeBranchTables.Block G
local notation "win" => (NativeBranchWindows.windows G).get
local notation "rad" => NativeBranchCalendarGeometry.radius G
local notation "comp" => NativeBranchComponents.comparisonAt G
local notation "base" => NativeBranchTables.base G
local notation "ri" => NativeBranchRanks.rIndex G
local notation "li" => NativeBranchRanks.lIndex G
local notation "boxes" => NativeBranchBoxes.keys G
local notation "box" => NativeBranchBoxes.pick G
local notation "count" => NativeBranchPayments.count G
local notation "agenda" => NativeBranchAgenda.rows G
local notation "idx" => NativeBranchHandles.index G
local notation "bare" => G.edges
open NativeBranchAgenda (Row zero stamp)
open NativeBranchHandles (rawHandle)

def last (w : NativeBranchWindows.Window) : Nat := 32 <<< (w.endRank-w.lowRank)

def atSite {c : Nat} (t : NativeBranchHandles.Index c) (owner : Fin c) (w : NativeBranchWindows.Window) :=
  if w.low=0 then (owner.val,owner.val) else
    let start := rawHandle t owner w.lowRank 0
    (start+32,start+last w)

def handles : Vector (Nat × Nat) Q :=
  let t := idx
  let w := NativeBranchWindows.windows G
  let owners := (parts).2.owner
  Vector.ofFn (fun x => atSite t (owners.get x) (w.get x))
local notation "entry" => (handles G).get

private theorem numbered (x : Fin Q) (p : 0<rad x) :
    (win x).lowRank=ri x ∧ (win x).endRank=li x+1 ∧
      (win x).low=base (comp x)*2^(ri x) ∧ (win x).stop=base (comp x)*2^(li x+1) := by
  rw [NativeBranchWindows.numbered G p]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem zero_read (c : Block) : (agenda)[c.val]?=some (zero c) := by
  change ((List.map _ (List.finRange (parts).1))++_)[c.val]?=_
  rw [List.getElem?_append_left (by simp),List.getElem?_map,List.getElem?_eq_getElem (by simp)]
  simp

/-- The cached handles read the claimed scaled numerical times and
original comparison-component names in the actual raw event array. -/
theorem reads (x : Fin Q) :
    ∃ a b : Row (parts).1 Q,(agenda)[(entry x).1]?=some a ∧ (agenda)[(entry x).2]?=some b ∧
      a.part=comp x ∧ b.part=comp x ∧ a.time=32*(win x).low ∧ b.time=32*(win x).stop := by
  have read : entry x=atSite idx (comp x) (win x) := Vector.getElem_ofFn x.isLt
  by_cases z : rad x=0
  · have nil := NativeBranchWindows.empty G z
    rw [read,nil,atSite,ite_eq_left rfl]
    exact ⟨zero (comp x),zero (comp x),zero_read G _,zero_read G _,rfl,rfl,by simp [zero],by simp [zero]⟩
  have pos : 0<rad x := lt_of_le_of_ne zero_le (Ne.symm z)
  let k := (comp x,ri x)
  obtain ⟨found,longer⟩ := NativeBranchBoxes.covers G x pos
  obtain ⟨atPart,atRank,px⟩ := NativeBranchBoxes.located G found
  obtain ⟨lo,hi,num,stop⟩ := numbered G x pos
  obtain ⟨bl,bh,step,_⟩ := numbered G (box k) px
  have component : comp (box k)=comp x := atPart
  have level : ri (box k)=ri x := atRank
  have stride : (win (box k)).low=(win x).low := by rw [step,num,component,level]
  have sameRank : (win (box k)).lowRank=(win x).lowRank := bl.trans (atRank.trans lo.symm)
  have fits : last (win x)<count (box k) := by
    change 32 <<< ((win x).endRank-(win x).lowRank)<32*2^((win (box k)).endRank-(win (box k)).lowRank)+1
    rw [Nat.shiftLeft_eq,sameRank]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right longer _)))
  have start : 32≤last (win x) := by
    unfold last
    rw [Nat.shiftLeft_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have flag : (win x).low≠0 := (num ▸ mul_pos (NativeBranchTables.positive_base G x pos) (pow_pos (by norm_num) _)).ne'
  let a := stamp Q (comp x) (ri x) 32 (32*(win (box k)).low)
  let b := stamp Q (comp x) (ri x) (last (win x)) (last (win x)*(win (box k)).low)
  have first := NativeBranchHandles.raw_read G (b:=k) found (start.trans_lt fits)
  have final := NativeBranchHandles.raw_read G (b:=k) found fits
  have front : (agenda)[(entry x).1]?=some a := by
    rw [read,atSite,ite_eq_right flag,lo]
    simpa only [a,rawHandle,Nat.add_zero,Nat.cast_ofNat,k] using first
  have back : (agenda)[(entry x).2]?=some b := by
    rw [read,atSite,ite_eq_right flag,lo]
    simpa only [b,rawHandle,Nat.add_zero,k] using final
  refine ⟨a,b,front,back,rfl,rfl,?_,?_⟩
  · change 32*(win (box k)).low=_
    rw [stride]
  · change (last (win x):ℝ≥0)*(win (box k)).low=_
    have place := (NativeBranchRanks.length_places G x pos).1
    have sum : li x+1-ri x+ri x=li x+1 := by omega
    rw [stride,last,Nat.shiftLeft_eq,hi,lo,num,stop]
    push_cast
    calc 32*2^(li x+1-ri x)*(base (comp x)*2^(ri x)) = 32*(base (comp x)*(2^(li x+1-ri x)*2^(ri x))) := by ring
         _ = _ := by rw [←pow_add,sum]

theorem crossing {x y : Fin Q} {i} (inc : Uses bare x i y) (cross : comp x≠comp y) :
    ∃ a b : Row (parts).1 Q, a.time<b.time ∧
      (((agenda)[(entry x).2]?=some a ∧ (agenda)[(entry y).1]?=some b) ∨
       ((agenda)[(entry y).2]?=some a ∧ (agenda)[(entry x).1]?=some b)) := by
  obtain ⟨xl,xh,xr,xe,_,_,xv,xt⟩ := reads G x
  obtain ⟨yl,yh,yr,ye,_,_,yv,yt⟩ := reads G y
  rcases NativeBranchWindows.barriers G inc cross with left|right
  · exact ⟨xh,yl,by rw [xt,yv]; exact mul_lt_mul_of_pos_left left.1 (by norm_num),.inl ⟨xe,yr⟩⟩
  · exact ⟨yh,xl,by rw [yt,xv]; exact mul_lt_mul_of_pos_left right.1 (by norm_num),.inr ⟨ye,xr⟩⟩

end UndirectedSSSP.NativeBranchBarriers
