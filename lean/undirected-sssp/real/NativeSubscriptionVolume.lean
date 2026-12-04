import NativeSubscribedBanks

/-! The native root runs once over all sparse subscriptions. The resulting sum
counts the actual probes of all compact donor banks. Each physically registered
callback address fires at most once, so a body's row is charged at most once. -/

noncomputable section
namespace UndirectedSSSP.NativeSubscriptionVolume

open scoped NNReal
open NativeSubscribedBanks (Registration Board count mass read directory dispatch registrations)
open NativeFrameRun (Snapshot)
open NativeClockLCA (size offset)
open NativeVirtualTree (View)
open NativePassiveDeltas (leaves)
open NativeRootForest (Job)
open MarkTree (Site)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

private theorem one (keys : List Nat) (k w : Nat) :
    (keys.map (fun x => if k=x then w else 0)).sum=keys.count k*w := by
  induction keys with
  | nil => simp
  | cons a rest ih =>
    by_cases same : a=k
    · subst a; simp [ih,Nat.add_mul,Nat.add_comm]
    · simp [ih,same,Ne.symm same]

private def amplitude (es : List (Registration b g)) (i : Nat) := mass (read (directory es) i)

private theorem amplitude_cons (e : Registration b g) (es : List (Registration b g)) (i : Nat) :
    amplitude (e::es) i=(if e.origin.val=i then e.row.length else 0)+amplitude es i := by
  by_cases hit : e.origin.val=i <;> simp [amplitude,NativeSubscribedBanks.read_exact,hit,mass]

private theorem bill (es : List (Registration b g)) (keys : List Nat) (unique : keys.Nodup) :
    (keys.map (amplitude es)).sum≤mass es := by
  induction es with
  | nil =>
    have zeros : amplitude ([] : List (Registration b g))=fun _ => 0 := by
      funext i; simp [amplitude,NativeSubscribedBanks.read_exact,mass]
    simp [zeros,mass]
  | cons e rest ih =>
    have decompose : amplitude (e::rest) = fun i => (if e.origin.val=i then e.row.length else 0)+amplitude rest i :=
      funext (amplitude_cons e rest)
    rw [decompose,List.sum_map_add,one,unique.count]
    change (if _ then 1 else 0)*e.row.length+_≤e.row.length+mass rest
    split <;> simp <;> omega

private theorem log_count (index : Vector (List (Registration b g)) (size g)) (s : Vector (Board g) b) (xs : List Snapshot) :
    count (xs.foldl (dispatch index) s)=count s+(xs.map (fun x => mass (read index x.address))).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,NativeSubscribedBanks.dispatched]; simp; omega

private theorem offset_injective {tree : MarkTree.Tree ℝ} : Function.Injective (@offset tree) := by
  intro x
  induction x with
  | vertex => intro y _; cases y; rfl
  | left x ih =>
    intro y same
    cases y with
    | left z => exact congrArg Site.left (ih (Nat.add_left_cancel same))
    | right z => have h := NativeClockLCA.offset_lt x; simp only [offset] at same; omega
  | right x ih =>
    intro y same
    cases y with
    | left z => have h := NativeClockLCA.offset_lt z; simp only [offset] at same; omega
    | right z => exact congrArg Site.right (ih (Nat.add_left_cancel same))

private theorem snapshot_keys {g : MarkTree.Tree ℝ} {xs : List Snapshot} {vs : List (NativeCutPatches.Visit g)}
    (data : Array NativeCutTable.Face) (issued : List.Forall₂ (NativeFrameRun.Emits id 0 data) xs vs) :
    xs.map Snapshot.address=vs.map (fun v => offset v.reading.address) := by
  induction issued with
  | nil => rfl
  | cons item _ ih =>
    obtain ⟨s,eq,actual⟩ := item
    simp only [List.map_cons,eq,id_eq,ih]
    exact congrArg (fun x => x :: _) (by simpa only [Nat.zero_add,NativeCutPatches.Visit.reading] using actual.address)

variable {A T V Id : Type*} [DecidableEq A] [DecidableEq T]
variable {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

def run (rows : PhysicalBusiness.GraphRows g point) (job : Job A T) (book : ClosedPhysicalRoot.Book A T)
    (es : List (Registration b job.tree)) (s : Vector (Board job.tree) b) :=
  let plan := NativePhysicalCalendar.compile job.location rows (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  NativeFrameFold.run (dispatch (directory es)) plan (NativeCutPatches.index job.tree) 0
    (NativeMatchedJobs.frameBuffer job book) book.next (job.initial book) s

theorem actual (rows : PhysicalBusiness.GraphRows g point) (job : Job A T) (book : ClosedPhysicalRoot.Book A T)
    (es : List (Registration b job.tree)) (s : Vector (Board job.tree) b) :
    let out := run rows job book es s
    out.state=(job.run rows book).result.1 ∧ count out.acc≤count s+mass es := by
  let plan := NativePhysicalCalendar.compile job.location rows (job.layout book) (job.opening book) (job.cap book) (job.window_bounds book)
  let idx := NativeCutPatches.index job.tree
  let data := NativeMatchedJobs.frameBuffer job book
  let nat_ := NativeCutPatches.run plan idx book.next (job.initial book)
  let all := NativeFrameRun.run id plan idx 0 data book.next (job.initial book)
  let original : NativePhysicalCalendar.State A T job.tree × List (NativeSchedule.Reading job.tree) := (job.run rows book).result
  have same := NativeCutPatches.run_exact plan idx book.next (job.initial book)
  change (nat_.1,nat_.2.map NativeCutPatches.Visit.reading)=original at same
  have tagged := congrArg Prod.snd same
  change nat_.2.map NativeCutPatches.Visit.reading=original.2 at tagged
  have frames := NativeFrameRun.correct id plan idx 0 data book.next (job.initial book) (by simp [data,NativeMatchedJobs.frameBuffer])
  have hs : all.state=nat_.1 := frames.1
  have order : all.out.values.map Snapshot.address=original.2.map (fun x => offset x.address) := by
    rw [←tagged,List.map_map]
    exact snapshot_keys data frames.2.2.2
  have distinct : (original.2.map NativeSchedule.Reading.address).Nodup := by
    apply List.Nodup.of_map NativePassiveDeltas.position
    rw [List.map_map]; exact NativeCallbackVolume.unique rows job book
  have keys : (all.out.values.map Snapshot.address).Nodup := by
    rw [order]; simpa only [List.map_map,Function.comp_def] using distinct.map offset_injective
  have once_ := bill es _ keys
  rw [List.map_map] at once_
  rw [run,NativeFrameFold.exact]
  refine ⟨hs.trans (congrArg Prod.fst same),?_⟩
  change count (all.out.values.foldl (dispatch (directory es)) s)≤count s+mass es
  rw [log_count]
  exact Nat.add_le_add_left once_ _

def allRows {tree : MarkTree.Tree ℝ} (views : Fin b → View tree) : List (Registration b tree) :=
  (List.finRange b).flatMap (fun i => registrations i (views i))

/-- Probe work is summed over distinct body-specific compressed sizes, even
when many bodies observe the same leaf of the shared root. -/
theorem across_bodies (rows : PhysicalBusiness.GraphRows g point) (job : Job A T) (book : ClosedPhysicalRoot.Book A T)
    (views : Fin b → View job.tree) (s : Vector (Board job.tree) b) :
    count (run rows job book (allRows views) s).acc ≤ count s+
      ∑ i : Fin b, leaves (views i).tree*(leaves (views i).tree).log2 := by
  have totals (xs : List (Fin b)) : mass (xs.flatMap (fun i => registrations i (views i)))≤
      (xs.map (fun i => leaves (views i).tree*(leaves (views i).tree).log2)).sum := by
    induction xs with
    | nil => simp [mass]
    | cons i rest ih =>
      rw [List.flatMap_cons,List.map_cons,List.sum_cons]
      change ((registrations i (views i)++_).map (fun (e : Registration b job.tree) => e.row.length)).sum≤_
      rw [List.map_append,List.sum_append]
      exact Nat.add_le_add (NativeSubscribedBanks.registrations_mass ..) ih
  have h := totals (List.finRange b)
  rw [←List.sum_toFinset _ (List.nodup_finRange b),List.toFinset_finRange] at h
  exact (actual rows job book (allRows views) s).2.trans (Nat.add_le_add_left h _)

end UndirectedSSSP.NativeSubscriptionVolume
