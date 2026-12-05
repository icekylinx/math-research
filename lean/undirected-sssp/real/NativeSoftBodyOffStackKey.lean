import NativeSoftBodyBracketHeader
import NativeSavedBoundary

/-! Compare a saved donor key at a selected physical reading. A rejection
can be followed by arbitrarily many sparse decreases. The two bracketed
cuts refer to the same actual header and to the same hanging exit. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyOffStackKey
open NativeSoftBodyFusedMaster (coordinate center)
open NativeSoftBodyFusedRoster (target)
open NativeSoftBodyWarmOpenings (Header resident)
open NativeSoftBodyWarmProgram (Page)
open NativeWarmProjection (Position projected region)
open NativeSoftBodyBracketHeader (At)
open NativeSoftBodyWarmChronology (cut)
open NativeWarmResidency (Entry Status)
open NativeSchedule (Reading Positioned lowerCut)
open NativeWarmKeys (exactKey)
open NativeWarmPaths (Spine)
open NativeCuts (Cut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def observation (v : NativeVirtualTree.View t) (p : Spine v.tree) (x : Site v.tree) (r : Reading t) :=
  coordinate (region p x) r.event.key (r.cut (v.site (center p)))

theorem restrict (v : NativeVirtualTree.View t) (p : Spine v.tree) (x : Site v.tree) (r : Reading t)
    (at_ : v.site x=r.address) (placed : Positioned lo hi r) :
    ∃one : NativeCutPatches.Visit v.tree,one.path.site=x ∧ projected p one=observation v p x r ∧
      ∀y,one.reading.cut y=r.cut (v.site y) := by
  obtain ⟨_,_,_,cur,_,_,look,_,seen⟩ := placed
  have full := NativeSoftBodyWarmChronology.cursor cur
  obtain ⟨local_,tracks⟩ := NativeSoftBodyWarmChronology.restrict v _ x (at_.trans (full.1.trans seen).symm)
  have here := v.injective (tracks.actual.1.trans (full.1.trans (seen.trans at_.symm)))
  have words (y : Site v.tree) : local_.cuts y=r.cut (v.site y) :=
    (tracks.actual.2 y).trans ((full.2 _).trans (look _).symm)
  refine ⟨⟨r.event,local_⟩,here,?_,words⟩
  change NativeWarmProjection.project p local_ r.event.key=_
  rw [←NativeSoftBodyFusedMaster.coordinate_exact,here,words];rfl

theorem depth (p : Spine g) (i : Fin p.width) : p.position (target p i).site=i.val+1 := by
  induction p with
  | leaf => exact Fin.elim0 i
  | left p ih => refine Fin.cases rfl (fun j => ?_) i;exact congrArg (·+1) (ih j)
  | right p ih => refine Fin.cases rfl (fun j => ?_) i;exact congrArg (·+1) (ih j)

def decreased (e : Entry) : List ℝ → Entry
  | [] => e
  | z::tail => decreased (e.reduce z) tail

def Kept (base : ℝ) (cut : Cut ℝ) (e : Entry) :=
  e.status=.beyond ∨ e.status=.finite ∨ e.status=.admitted cut ∨ e.status=.saved base cut

theorem sparse (e : Entry) (base : ℝ) (cut : Cut ℝ) (past : Kept base cut e) (good : e.Sound) (updates : List ℝ) :
    let out := decreased e updates
    Kept base cut out ∧ out.Sound ∧
      out.width=e.width ∧ out.first=e.first ∧ out.depth=e.depth ∧ out.cap=e.cap := by
  induction updates generalizing e with
  | nil => exact ⟨past,good,rfl,rfl,rfl,rfl⟩
  | cons z tail ih =>
    have next : Kept base cut (e.reduce z) := by
      by_cases less : z<e.minimum
      · rcases past with rule|rule|rule|rule <;> simp only [Entry.reduce,less,ite_true,rule,Kept] <;>
          first | solve | simp | split <;> simp
      · simpa [Entry.reduce,less] using past
    obtain ⟨ok,sound,w,first,d,cap⟩ := ih _ next (NativeWarmResidency.reduce_sound e good z).1
    refine ⟨ok,sound,?_,?_,?_,?_⟩
    all_goals simp only [decreased] at *;first
      | exact w.trans (by unfold Entry.reduce;split <;> rfl)
      | exact first.trans (by unfold Entry.reduce;split <;> rfl)
      | exact d.trans (by unfold Entry.reduce;split <;> rfl)
      | exact cap.trans (by unfold Entry.reduce;split <;> rfl)

/-- Materialize the one saved proxy, apply its actual failed comparison,
and carry its state through an arbitrary sparse sequence of price drops. -/
def after (h : Header) (side : Bool) (depth : Nat) (width raw : ℝ) (failed : Cut ℝ) (updates : List ℝ) :=
  decreased ((resident h side depth width raw .tentative).reject failed.endpoint failed) updates

theorem compared (v : NativeVirtualTree.View t) (p : Spine v.tree) (i : Fin p.width)
    (page : Page room) (id : Nat) (past now : Reading t) (x y : Site v.tree)
    (pastAt : v.site x=past.address) (nowAt : v.site y=now.address)
    (pastPlace : Positioned lo hi past) (nowPlace : Positioned lo hi now)
    (oldDepth : p.position x≤i.val) (newDepth : p.position y≤i.val)
    (w early pivot late : ℝ) (old : At page id w early pivot (cut v p x past))
    (current : At page id w pivot late (cut v p y now)) :
    let leaf := target p i
    let base := cut v p x past
    let test := observation v p y now
    ∃(j : Fin room) (h : Header),j.val=id ∧ page.headers.get j=some h ∧
      ∀(raw : ℝ) (updates : List ℝ),
        NativeWarmKeys.tentativeKey (NativeWarmCorrection.tentative (NativeWarmHook.side leaf.group) w raw)≤
          exactKey (observation v p x past) → ¬base.Admits raw →
        let out := after h (NativeWarmHook.side leaf.group) (p.position leaf.site) w raw base updates
        out.key≤exactKey test → ¬(now.cut (v.site leaf.site)).Admits out.minimum → out.status.uncorrected=true := by
  intro leaf base test
  obtain ⟨j,num,h,read,first,_,_,savedGrid⟩ := old.read
  obtain ⟨k,num',h',read',_,_,floor,on⟩ := current.read
  have sameJ : k=j := Fin.ext (num'.trans num.symm)
  subst k
  have sameH : h'=h := Option.some.inj (read'.symm.trans read)
  subst h'
  have positive : 0<w := by
    obtain ⟨count,root⟩ := savedGrid
    by_contra! bad
    have nonpos := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg count) bad
    linarith [old.earlier]
  refine ⟨j,h,num,read,?_⟩
  intro raw updates timely missed out wins failed
  obtain ⟨a,aSite,aPos,_⟩ := restrict v p x past pastAt pastPlace
  obtain ⟨b,bSite,bPos,bCuts⟩ := restrict v p y now nowAt nowPlace
  have witness : p.position leaf.site=i.val+1 := depth p i
  have aDeep : p.position a.path.site<p.position leaf.site := by rw [aSite,witness];omega
  have bDeep : p.position b.path.site<p.position leaf.site := by rw [bSite,witness];omega
  have aCut : (projected p a).cut=base := congrArg Position.cut aPos
  have bCut : (projected p b).cut=(cut v p y now) := congrArg Position.cut bPos
  have aLca : a.reading.cut leaf.site=base := (NativeWarmCorrection.cold_cut p a leaf.site aDeep).symm.trans aCut
  let entry := resident h (NativeWarmHook.side leaf.group) (p.position leaf.site) w raw .tentative
  let written := entry.reject base.endpoint base
  have initial : written.Sound := by
    have due := NativeWarmResidency.reject_deeper entry p a leaf.site aDeep positive (aPos ▸ timely) (aLca ▸ missed)
    rwa [aLca,aCut] at due
  have states : Kept base.endpoint base written := by
    unfold written Entry.reject Kept;split <;> simp
  obtain ⟨modes,sound,width,first_,depth_,_⟩ := sparse written base.endpoint base states initial updates
  have wOut : out.width=w := width
  have floorOut : out.first=h.floor := first_
  have dOut : out.depth=p.position leaf.site := depth_
  have wrong : ¬(b.reading.cut leaf.site).Admits out.minimum := (bCuts leaf.site).symm ▸ failed
  have atB : out.key≤exactKey (projected p b) := bPos ▸ wins
  change Kept base.endpoint base out at modes
  rcases modes with beyond | finite | admitted | saved
  · exfalso
    have top : out.key=⊤ := by simp only [Entry.key,beyond]
    exact (not_le_of_gt (NativeWarmKeys.exact_lt_top _)) (top ▸ atB)
  · simp [finite,Status.uncorrected]
  · exfalso
    change out.Sound at sound
    have valid := sound.2
    rw [admitted] at valid
    apply wrong
    rw [←NativeWarmCorrection.cold_cut p b leaf.site bDeep,bCut,current.ordinary]
    exact not_le.mpr ((NativeSchedule.accepted_le valid).trans_lt (old.later.trans_lt current.earlier))
  · exfalso
    apply wrong
    apply (NativeSavedBoundary.exact out sound saved p b leaf.site bDeep dOut h.origin _ (bCut.trans current.ordinary)
      (wOut ▸ on) (wOut ▸ savedGrid) (floorOut ▸ floor)).mp atB

end UndirectedSSSP.NativeSoftBodyOffStackKey
