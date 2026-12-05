import NativeSoftBodyNotifications

/-! A generation of blocked survivor handles retains the earliest physical root
among its members. An observation before that root bypasses the generation
with one indexed lookup. New arrivals can lower the wake root in place. -/
namespace UndirectedSSSP.NativeSoftBodyWakeBank

open IndexedPassiveRetirement (Addressing)
open NativeSoftBodyPending (Bank)
open NativeDonorBank (set read_set)

structure Page (n b : Nat) where
  bank : Bank n b
  first : Vector (Option Nat) b

def blank (n b : Nat) : Page n b := ⟨NativeSoftBodyPending.empty n b,Vector.replicate b none⟩

variable (owner : Fin n→Option (Fin b)) (home : Fin n→Nat)

structure Good (p : Page n b) : Prop where
  bank : NativeSoftBodyPending.Good owner p.bank
  earliest : ∀i j,i∈p.bank.pending.get j → ∃r,p.first.get j=some r ∧ r≤home i
  attained : ∀j r,p.first.get j=some r → ∃i∈p.bank.pending.get j,home i=r

theorem empty_good : Good owner home (blank n b) :=
  ⟨NativeSoftBodyPending.empty_good _,by simp [blank,NativeSoftBodyPending.empty,Vector.get],
    by simp [blank,Vector.get]⟩

def select (p : Page n b) (root : Nat) (body : Option (Fin b)) : Option (Fin b) :=
  match body with
  | none => none
  | some j => match p.first.get j with
    | none => none
    | some r => if r≤root then some j else none

theorem selection (p : Page n b) (ok : Good owner home p) (root : Nat) (j : Fin b) :
    select p root (some j)=some j ↔ ∃i∈p.bank.pending.get j, home i≤root := by
  cases rank : p.first.get j with
  | none =>
    simp only [select,rank,reduceCtorEq,false_iff]
    rintro ⟨i,member,_⟩
    obtain ⟨r,seen,_⟩ := ok.earliest i j member
    rw [rank] at seen; contradiction
  | some r =>
    simp only [select,rank]
    constructor
    · intro used
      obtain ⟨i,member,equal⟩ := ok.attained j r rank
      exact ⟨i,member,equal ▸ (by by_contra! h; simp [h.not_ge] at used)⟩
    · rintro ⟨i,member,passed⟩
      obtain ⟨v,seen,le⟩ := ok.earliest i j member
      obtain rfl := Option.some.inj (rank.symm.trans seen)
      simp [le.trans passed]

def take (body : Option (Fin b)) (p : Page n b) : List (Fin n) × Page n b :=
  match body with
  | none => ([],p)
  | some j =>
    let got := NativeSoftBodyPending.take p.bank j
    (got.1,⟨got.2,set p.first j none⟩)

theorem take_capacity (p : Page n b) (ok : Good owner home p) (body : Option (Fin b)) :
    (take body p).1.length≤n := by
  cases body with
  | none => exact Nat.zero_le _
  | some j =>
    change (p.bank.pending.get j).length≤n
    simpa only [List.toFinset_card_of_nodup (ok.bank.unique j),Fintype.card_fin] using
      Finset.card_le_univ (p.bank.pending.get j).toFinset

theorem taken (p : Page n b) (ok : Good owner home p) (body : Option (Fin b)) :
    Good owner home (take body p).2 ∧
    (∀i j,i∈(take body p).2.bank.pending.get j ↔ body≠some j ∧ i∈p.bank.pending.get j) := by
  cases body with
  | none => exact ⟨ok,by simp [take]⟩
  | some k =>
    obtain ⟨good,member⟩ := NativeSoftBodyPending.taken owner p.bank ok.bank k
    refine ⟨⟨good,?_,?_⟩,?_⟩
    · intro i j held
      obtain ⟨away,before⟩ := (member i j).mp held
      simpa only [take,read_set,ite_eq_right away] using ok.earliest i j before
    · intro j r found
      change (set p.first k none).get j=some r at found
      rw [read_set] at found
      split at found
      · contradiction
      · rename_i away
        obtain ⟨i,owned,price⟩ := ok.attained j r found
        exact ⟨i,(member i j).mpr ⟨away,owned⟩,price⟩
    · intro i j
      simpa [take,ne_comm] using member i j

def offer (p : Page n b) (i : Fin n) : Page n b :=
  match owner i with
  | none => p
  | some j =>
    let next := some ((p.first.get j).elim (home i) (min (home i)))
    ⟨NativeSoftBodyPending.offer owner p.bank i,set p.first j next⟩

theorem offered (p : Page n b) (ok : Good owner home p) (i : Fin n) :
    Good owner home (offer owner home p i) ∧ ∀k j,k∈(offer owner home p i).bank.pending.get j ↔
      k∈p.bank.pending.get j ∨ k=i ∧ owner i=some j := by
  have ins := NativeSoftBodyPending.offered owner p.bank ok.bank i
  cases loc : owner i with
  | none => simp [offer,loc,ok]
  | some j =>
    have member (x a) := (ins.2 x a).trans or_comm
    simp only [offer,loc]
    refine ⟨⟨ins.1,?_,?_⟩,by simpa only [loc] using member⟩
    · intro x a held
      change x∈(NativeSoftBodyPending.offer owner p.bank i).pending.get a at held
      rcases (member x a).mp held with prior | ⟨rfl,atA⟩
      · obtain ⟨r,hit,le⟩ := ok.earliest x a prior
        by_cases same : a=j
        · subst a
          exact ⟨min (home i) r,by simp [read_set,hit],(min_le_right _ r).trans le⟩
        · exact ⟨r,by simp [read_set,same,hit],le⟩
      · obtain rfl := Option.some.inj (loc.symm.trans atA)
        refine ⟨(p.first.get j).elim (home x) (min (home x)),by simp [read_set],?_⟩
        cases h : p.first.get j <;> simp
    · intro a r found
      simp only [read_set] at found
      by_cases same : a=j
      · subst a
        simp only [↓reduceIte,Option.some.injEq] at found
        have inside := (member i j).mpr (.inr ⟨rfl,loc⟩)
        cases h : p.first.get j with
        | none => exact ⟨i,inside,by simpa [h] using found⟩
        | some v =>
          simp only [h,Option.elim_some] at found
          by_cases cheap : home i≤v
          · exact ⟨i,inside,(min_eq_left cheap).symm.trans found⟩
          · obtain ⟨x,before,equal⟩ := ok.attained j v h
            exact ⟨x,(member x j).mpr (.inl before),equal.trans ((min_eq_right (le_of_not_ge cheap)).symm.trans found)⟩
      · obtain ⟨x,before,equal⟩ := ok.attained a r (by simpa [same] using found)
        exact ⟨x,(member x a).mpr (.inl before),equal⟩

def collect (addr : Addressing T n) (xs : List T) (p : Page n b) :=
  xs.foldl (fun s x => offer owner home s (addr.slot x)) p

theorem collected (addr : Addressing T n) (xs : List T) (p : Page n b) (ok : Good owner home p) :
    Good owner home (collect owner home addr xs p) ∧ ∀i j,i∈(collect owner home addr xs p).bank.pending.get j ↔
      i∈p.bank.pending.get j ∨ (∃t∈xs,addr.slot t=i) ∧ owner i=some j := by
  induction xs generalizing p with
  | nil => simpa [collect] using ok
  | cons x xs ih =>
    obtain ⟨now,one⟩ := offered owner home p ok (addr.slot x)
    obtain ⟨valid,rest⟩ := ih _ now
    refine ⟨valid,?_⟩
    intro i j
    change i∈(collect owner home addr xs (offer owner home p (addr.slot x))).bank.pending.get j ↔ _
    rw [rest,one]
    simp only [List.mem_cons]
    grind

end UndirectedSSSP.NativeSoftBodyWakeBank
