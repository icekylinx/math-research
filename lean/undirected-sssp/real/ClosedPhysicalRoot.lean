import PhysicalBusiness
import WindowExhaustion

/-! End-to-end positive-cap reference execution of original registered graph
rows. Each actually served native leaf creates its own event, commits the
physical minimum closure, records scalar rows and paid frontier, and
remains retired. The end theorem supplies a real callback for every
registered leaf and original source walks for every finite physical bank. -/
noncomputable section
namespace UndirectedSSSP.ClosedPhysicalRoot
open scoped NNReal
open ProxyCalendar (Fire)
open NativeCuts (Cut Clock)
open PhysicalBusiness (Body GraphRows Sound)
open WindowExhaustion (Machine Sweep Sites Passed Finishes Admissible Probe)
local instance : Clock ℝ := ProxyCalendar.realClock

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]

structure Book (A T : Type*) where
  physical : Body T
  next : Nat
  events : List (A × Fire)
  offers : List ProxyCalendar.Offer
  samples : List (Fire × Body T)

structure Ports (A T : Type*) where
  root : Nat
  ticketRoot : T → Nat
  ticket : T → A
  destination : Fire → A
  template : A → Fire
  adjust : T → ℝ≥0 → ℝ

def event (p : Ports A T) (a : A) (z : ℝ) (n : Nat) : Fire :=
  {p.template a with serial:=n,root:=p.root,key:=z}

def gate (p : Ports A T) (cuts : A → Cut ℝ) (_ : Fire) (i : T) (z : ℝ≥0) : Bool := by
  classical
  exact decide (p.ticketRoot i < p.root ∨ (p.ticketRoot i=p.root ∧ (cuts (p.ticket i)).Admits (p.adjust i z)))

def work {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} (p : Ports A T) (rows : GraphRows g point)
    (cuts : A → Cut ℝ) (a : A) (key : ℝ) (book : Book A T) : Book A T × List (WindowExhaustion.Offer A) :=
  let c := event p a key book.next
  let snapshot := rows.passive (gate p cuts) c book.physical
  let res := rows.deliver c (fun y => cuts (p.destination y)) snapshot
  let log := res.2.map (ScalarExecution.Proposal.written c)
  let localRows := res.2.filter (fun q => q.target.root == p.root)
  (⟨res.1,book.next+1,(a,c)::book.events,log++book.offers,(c,snapshot)::book.samples⟩,
   localRows.map (fun q => ⟨p.destination q.target,q.scalar,q.frontier.endpoint⟩))

def lower (lo : ℝ) : Cut ℝ := ⟨lo,false⟩

def execute {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} (p : Ports A T) (rows : GraphRows g point) :
    {sites : Sites A} → {lo hi : ℝ} → {closed : Bool} → Sweep A sites lo hi closed →
    ((A → Cut ℝ) → (A → Cut ℝ)) → Machine A (Book A T) → Machine A (Book A T)
  | _, lo, hi, closed, .leaf a .., lift, m =>
    WindowExhaustion.probe (work p rows (lift (fun _ => ⟨hi,closed⟩))) ⟨a,lo,hi,closed⟩ m
  | .children ls rs, lo, hi, closed, .children l r, lift, m => by
    classical
    let left := execute p rows l (fun sub => lift (fun a => if ls.Owns a then sub a else lower lo)) m
    exact execute p rows r (fun sub => lift (fun a => if rs.Owns a then sub a else ⟨hi,closed⟩)) left
  | _, _, _, _, .cut l r, lift, m => execute p rows r lift (execute p rows l lift m)

def Recorded (p : Ports A T) (m : Machine A (Book A T)) : Prop :=
  ∀ a, m.finished a=true → ∃ f, (a,f) ∈ m.body.events ∧ f.root=p.root ∧ f.address=(p.template a).address

omit [DecidableEq T] in
theorem delivered (rows : List (WindowExhaustion.Offer A)) (m : Machine A (Book A T)) :
    (rows.foldl WindowExhaustion.update m).body=m.body ∧
    (rows.foldl WindowExhaustion.update m).finished=m.finished := by
  induction rows generalizing m with
  | nil => exact ⟨rfl,rfl⟩
  | cons o tail ih => exact ih (WindowExhaustion.update m o)

theorem callback {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} (p : Ports A T) (rows : GraphRows g point)
    (src : V) (cuts : A → Cut ℝ) (a : Probe A) (m : Machine A (Book A T))
    (sound : Sound g src point m.body.physical) (known : Recorded p m) :
    let out := WindowExhaustion.probe (work p rows cuts) a m
    Sound g src point out.body.physical ∧ Recorded p out := by
  classical
  unfold WindowExhaustion.probe
  split
  · exact ⟨sound,known⟩
  · split
    · let c := event p a.address (m.key a.address) m.body.next
      let result := work p rows cuts a.address (m.key a.address) m.body
      let now : Machine A (Book A T) := {m with body:=result.1,finished:=fun v => v=a.address || m.finished v}
      have d := delivered result.2 now
      change Sound g src point (result.2.foldl WindowExhaustion.update now).body.physical ∧
        Recorded p (result.2.foldl WindowExhaustion.update now)
      refine ⟨?_,?_⟩
      · rw [d.1]
        exact rows.sound (gate p cuts) (fun _ y => cuts (p.destination y)) c m.body.physical sound
      · intro v fired
        rw [d.2] at fired
        rw [d.1]
        by_cases source : v=a.address
        · subst v
          exact ⟨c,List.mem_cons_self ..,rfl,rfl⟩
        · have prior : m.finished v=true := by simpa [now,source] using fired
          obtain ⟨f,hf,hr,ha⟩ := known v prior
          exact ⟨f,List.mem_cons_of_mem _ hf,hr,ha⟩
    · exact ⟨sound,known⟩

theorem run_spec {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} (p : Ports A T) (rows : GraphRows g point)
    (src : V) {sites : Sites A} {lo hi cap : ℝ} {closed : Bool} (plan : Sweep A sites lo hi closed)
    (lift : (A → Cut ℝ) → (A → Cut ℝ)) (m : Machine A (Book A T))
    (safe : Admissible cap m) (sound : Sound g src point m.body.physical) (known : Recorded p m)
    (ready : ∀ a, sites.Owns a → Passed m a lo) (terminal : closed=true → hi=cap) :
    let out := execute p rows plan lift m
    Admissible cap out ∧ Sound g src point out.body.physical ∧ Recorded p out ∧
      (∀ a, sites.Owns a → Finishes out a hi closed) ∧
      (∀ a z, Passed m a z → Passed out a z) ∧ (∀ a, m.finished a=true → out.finished a=true) := by
  classical
  induction plan generalizing m lift with
  | @leaf a lo hi closed =>
    let cuts := lift (fun _ => (⟨hi,closed⟩ : Cut ℝ))
    have frame := WindowExhaustion.probe_spec (work p rows cuts) ⟨a,lo,hi,closed⟩ m safe (ready a rfl) terminal
    have raw := callback p rows src cuts ⟨a,lo,hi,closed⟩ m sound known
    exact ⟨frame.1,raw.1,raw.2,fun x hx => (show x=a from hx) ▸ frame.2.1,frame.2.2⟩
  | @children ls rs lo hi closed l r il ir =>
    let leftLift := fun sub : A → Cut ℝ => lift (fun a => if ls.Owns a then sub a else lower lo)
    let rightLift := fun sub : A → Cut ℝ => lift (fun a => if rs.Owns a then sub a else ⟨hi,closed⟩)
    have first := il leftLift m safe sound known (fun a ha => ready _ (.inl ha)) terminal
    have later := ir rightLift (execute p rows l leftLift m) first.1 first.2.1 first.2.2.1
      (fun a ha => first.2.2.2.2.1 a lo (ready a (.inr ha))) terminal
    refine ⟨later.1,later.2.1,later.2.2.1,?_,
      fun a z h => later.2.2.2.2.1 _ _ (first.2.2.2.2.1 a z h),
      fun a h => later.2.2.2.2.2 a (first.2.2.2.2.2 a h)⟩
    intro a site
    rcases site with inLeft | inRight
    · exact WindowExhaustion.preserves_finish later.2.2.2.2.1 later.2.2.2.2.2 a hi closed (first.2.2.2.1 a inLeft)
    · exact later.2.2.2.1 a inRight
  | @cut sites lo mid hi closed first later il ir =>
    have fst := il lift m safe sound known ready (fun h => by contradiction)
    have snd := ir lift (execute p rows first lift m) fst.1 fst.2.1 fst.2.2.1 fst.2.2.2.1 terminal
    have go : execute p rows (.cut first later) lift m = execute p rows later lift (execute p rows first lift m) := by
      cases sites <;> rfl
    simp only [go]
    exact ⟨snd.1,snd.2.1,snd.2.2.1,snd.2.2.2.1,
      fun a z h => snd.2.2.2.2.1 a z (fst.2.2.2.2.1 a z h),
      fun a h => snd.2.2.2.2.2 a (fst.2.2.2.2.2 a h)⟩

/-- The head's existence here is an actual recorded callback after the
concrete original-edge business, rather than an assumed sentinel in a
log. The window scan remains an explicit reference implementation. -/
theorem activated_graph_root {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} (p : Ports A T)
    (rows : GraphRows g point) (src : V) (sourceTicket : T) (atSource : point sourceTicket=src)
    (sites : Sites A) (lo cap w : ℝ) (width : 0<w) (fuel : Nat) (capacity : cap≤lo+(fuel:ℝ)*w)
    (initialKey : A → ℝ) (bounded : ∀ a, lo≤initialKey a ∧ initialKey a≤cap) :
    let initial : Machine A (Book A T) :=
      ⟨⟨PhysicalBusiness.initial sourceTicket,0,[],[],[]⟩,initialKey,fun _ => lo,fun _ => false⟩
    let plan := WindowExhaustion.grid sites w cap width (WindowExhaustion.scanAll sites) fuel lo capacity
    let out := execute p rows plan id initial
    Sound g src point out.body.physical ∧ ∀ a, sites.Owns a →
      ∃ f, (a,f) ∈ out.body.events ∧ f.root=p.root ∧ f.address=(p.template a).address := by
  let initial : Machine A (Book A T) :=
    ⟨⟨PhysicalBusiness.initial sourceTicket,0,[],[],[]⟩,initialKey,fun _ => lo,fun _ => false⟩
  let plan := WindowExhaustion.grid sites w cap width (WindowExhaustion.scanAll sites) fuel lo capacity
  have valid : Admissible cap initial := fun a _ => bounded a
  have known : Recorded p initial := fun _ h => by contradiction
  have raw := PhysicalBusiness.initial_sound g src point sourceTicket atSource
  have final := run_spec p rows src plan id initial valid raw known
    (fun _ _ => .inr (le_refl _)) (fun _ => rfl)
  exact ⟨final.2.1,fun a ha => final.2.2.1 a (final.2.2.2.1 a ha)⟩

end UndirectedSSSP.ClosedPhysicalRoot
