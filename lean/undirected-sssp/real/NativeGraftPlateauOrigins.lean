import NativePreplacementGraft
import NativePlateauFrameHosts

/-! Trace a positive promoted clock through the actual minimum ceilings of a
graft. Its highest installed representative has an uncapped source fork at
the same position and at exactly the same unit. This also identifies the
source ports held there, even where the nearest outer ceiling cuts a patch. -/
noncomputable section
namespace UndirectedSSSP.NativeGraftPlateauOrigins
open NativeCappedForest (ClockTree cap capSite)
open NativeZeroGraft (Shell plain put clip roof port point item)
open AffordablePlacement (Container)
open NativePlateauHosts (promote)
open MarkTree (Site)
variable {A : Type*}

def capNode (bound : ℝ) : {t : ClockTree} → Container t → Container (cap bound t)
  | _,.here => .here
  | _,.left c => .left (capNode bound c)
  | _,.right c => .right (capNode bound c)

private theorem capHolds {t : ClockTree} (b : ℝ) (c : Container t) (x : Site t) :
    (capNode b c).Holds (capSite b x) ↔ c.Holds x := by
  induction c with
  | here => rfl
  | left c ih => cases x with | left x => exact ih x | right => rfl
  | right c ih => cases x with | right x => exact ih x | left => rfl

inductive Fork (patch : A→ClockTree) : Shell A→Type _ where
  | inner {a} (node : Container (patch a)) : Fork patch (.pocket a)
  | top {l w r} : Fork patch (.branch l w r)
  | left {l w r} (origin : Fork patch l) : Fork patch (.branch l w r)
  | right {l w r} (origin : Fork patch r) : Fork patch (.branch l w r)

variable {patch : A→ClockTree}

def width : {s : Shell A}→Fork patch s→ℝ
  | _,.inner c => c.height
  | .branch _ w _,.top => w
  | _,.left s | _,.right s => width s

def whereAt : {s : Shell A}→Fork patch s→(b : Option ℝ)→Container (put patch s b)
  | _,.inner c,none => c
  | _,.inner c,some h => capNode h c
  | _,.top,_ => .here
  | .branch _ w _,.left c,b => .left (whereAt c (some (roof b w)))
  | .branch _ w _,.right c,b => .right (whereAt c (some (roof b w)))

private theorem cap_injective (t : ClockTree) (b : ℝ) : Function.Injective (capNode (t:=t) b) := by
  induction t with
  | vertex => intro c d _;cases c;cases d;rfl
  | join l w r il ir =>
    intro c d eq
    cases c <;> cases d <;> first | rfl | contradiction | exact congrArg Container.left (il (Container.left.inj eq)) |
      exact congrArg Container.right (ir (Container.right.inj eq))

theorem unique (s : Shell A) (b : Option ℝ) : Function.Injective (whereAt (patch:=patch) (s:=s) · b) := by
  induction s generalizing b with
  | pocket a =>
    rintro ⟨c⟩ ⟨d⟩ eq
    cases b with
    | none => exact congrArg Fork.inner eq
    | some h => exact congrArg Fork.inner (cap_injective _ h eq)
  | branch l w r il ir =>
    intro c d eq
    cases c <;> cases d <;> first | rfl | contradiction | exact congrArg Fork.left (il _ (Container.left.inj eq)) |
      exact congrArg Fork.right (ir _ (Container.right.inj eq))

def Contains : {s : Shell A} → Fork patch s → (x : Site (plain s)) → Site (patch (item s x)) → Prop
  | _,.inner c,.vertex _,y => c.Holds y
  | _,.top,_,_ => True
  | _,.left c,.left x,y => Contains c x y
  | _,.right c,.right x,y => Contains c x y
  | _,.left _,.right _,_ | _,.right _,.left _,_ => False

theorem ports {s : Shell A} (f : Fork patch s) (b : Option ℝ) (x : Site (plain s))
    (y : Site (patch (item s x))) : (whereAt f b).Holds (port patch s b x y) ↔ Contains f x y := by
  induction f generalizing b with
  | inner c => cases x;cases b with | none => rfl | some h => exact capHolds h c y
  | top => rfl
  | left f ih => cases x with | left x => exact ih _ x y | right => rfl
  | right f ih => cases x with | right x => exact ih _ x y | left => rfl

private theorem capped (t : ClockTree) (b : ℝ) (c : Container (cap b t)) (positive : 0<c.height)
    (lower : c.height<b) : ∃u : Container t,u.height=c.height ∧ capNode b u=promote c := by
  induction t with
  | vertex m => cases c;exact (lt_irrefl _ positive).elim
  | join l w r il ir =>
    have raw (h : ℝ) (same : min b w=h) (lt : h<b) : w=h := by
      rw [←same] at lt ⊢
      exact (min_eq_right (le_of_not_ge (fun hi => (lt_irrefl _ (min_eq_left hi ▸ lt)).elim))).symm
    cases c with
    | here => exact ⟨.here,raw _ rfl lower,rfl⟩
    | left c =>
      by_cases same : min b w=c.height
      · exact ⟨.here,raw _ same lower,by simp only [capNode,promote,ite_eq_left same];rfl⟩
      · obtain ⟨u,price,atU⟩ := il c positive lower
        exact ⟨.left u,price,by simp only [promote,ite_eq_right same,capNode];exact congrArg Container.left atU⟩
    | right c =>
      by_cases same : min b w=c.height
      · exact ⟨.here,raw _ same lower,by simp only [capNode,promote,ite_eq_left same];rfl⟩
      · obtain ⟨u,price,atU⟩ := ir c positive lower
        exact ⟨.right u,price,by simp only [promote,ite_eq_right same,capNode];exact congrArg Container.right atU⟩

private theorem bounded {t : ClockTree} {b : ℝ} (c : Container t) (pos : 0<c.height)
    (upper : OrderedCuts.Below b t) : c.height≤b := by
  induction c with
  | @here t =>
    cases t with
    | vertex => exact (lt_irrefl _ pos).elim
    | join => exact upper.1
  | left c ih => exact ih pos upper.2.1
  | right c ih => exact ih pos upper.2.2

private theorem below (s : Shell A) (b : Option ℝ) (c : Container (put patch s b))
    (positive : 0<c.height) (interior : ∀h,b=some h→c.height<h) :
    ∃f : Fork patch s,width f=c.height ∧ whereAt f b=promote c := by
  induction s generalizing b with
  | pocket a =>
    cases b with
    | none => exact ⟨.inner (promote c),NativePlateauHosts.retained _,rfl⟩
    | some h =>
      obtain ⟨d,price,hit⟩ := capped (patch a) h c positive (interior h rfl)
      exact ⟨.inner d,price,hit⟩
  | branch l w r il ir =>
    have native (x : ℝ) (same : roof b w=x) (low : ∀h,b=some h→x<h) : w=x := by
      cases b with
      | none => exact same
      | some h =>
        change min h w=x at same
        have lt := low h rfl
        rw [←same] at lt
        rwa [min_eq_right (le_of_not_ge (fun hi => (lt_irrefl _ (min_eq_left hi ▸ lt)).elim))] at same
    cases c with
    | here => exact ⟨.top,native _ rfl interior,rfl⟩
    | left c =>
      by_cases same : roof b w=c.height
      · exact ⟨.top,native _ same interior,by simp only [whereAt,promote,ite_eq_left same];rfl⟩
      · obtain ⟨f,price,location⟩ := il _ c positive (fun h eq => Option.some.inj eq ▸
          lt_of_le_of_ne (bounded c positive (NativeZeroGraft.below patch l _)) (Ne.symm same))
        exact ⟨.left f,price,by simp only [promote,ite_eq_right same,whereAt];exact congrArg Container.left location⟩
    | right c =>
      by_cases same : roof b w=c.height
      · exact ⟨.top,native _ same interior,by simp only [whereAt,promote,ite_eq_left same];rfl⟩
      · obtain ⟨f,price,location⟩ := ir _ c positive (fun h eq => Option.some.inj eq ▸
          lt_of_le_of_ne (bounded c positive (NativeZeroGraft.below patch r _)) (Ne.symm same))
        exact ⟨.right f,price,by simp only [promote,ite_eq_right same,whereAt];exact congrArg Container.right location⟩

theorem actual (s : Shell A) (c : Container (put patch s none)) (positive : 0<c.height) :
    ∃f : Fork patch s,width f=c.height ∧ whereAt f none=promote c ∧
      ∀x y,(promote c).Holds (port patch s none x y) ↔ Contains f x y := by
  obtain ⟨f,price,atF⟩ := below s none c positive (by simp)
  exact ⟨f,price,atF,fun x y => atF ▸ ports f none x y⟩

end UndirectedSSSP.NativeGraftPlateauOrigins
