import NativeLocalEntrance

/-! Depth and ownership of the actual native entrance arms. Each
nonroot vertex on a parent arm has an unmarked original integer name,
and their strictly decreasing order places them in one of the
small deleted components of the handled tree. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalArmBounds

open scoped NNReal
open OriginalSSSP (Edges)
open OwnerPrim (State run start add pass pick)
open LocalArms (Uses Arm Datum)
open TruncatedPrim (Connected Dart tail head)
open Bottleneck (Path)
variable {n m : Nat}

private structure Provenance (active : Fin m → Bool) (marks : Fin n → Bool) (st : State n m) : Prop where
  seeds : ∀v,marks v=true → v∈st.seen ∧ st.parent v=none
  roots : ∀v,v∈st.seen → st.parent v=none → marks v=true
  rows : ∀ {x y i},st.parent x=some (y,i) → active i=true

private theorem provenance (es : Edges n m) (active : Fin m → Bool) (marks : Fin n → Bool) (k : Nat) :
    Provenance active marks (run es active marks k) := by
  induction k with
  | zero =>
    change Provenance _ _ (start marks)
    exact ⟨fun v yes => ⟨List.mem_filter.mpr ⟨List.mem_finRange _,yes⟩,rfl⟩,
      fun _ mem _ => (List.mem_filter.mp mem).2,fun eq => by cases eq⟩
  | succ k ih =>
    let old := run es active marks k
    change Provenance _ _ (pass es active old)
    unfold pass
    split
    · exact ih
    · rename_i d found
      obtain ⟨present,⟨_,fresh⟩,_⟩ := OwnerPrim.picked found
      have kept := ((OwnerPrim.rows_iff _ _ _).mp present).1
      constructor
      · intro v yes
        obtain ⟨seen,zero⟩ := ih.seeds v yes
        have ne : v≠d.head := fun eq => fresh (eq ▸ seen)
        exact ⟨List.mem_append_left _ seen,by simpa [add,ne] using zero⟩
      · intro v inNew zero
        by_cases eq : v=d.head
        · simp [add,eq] at zero
        · apply ih.roots v _ (by simpa [add,eq] using zero)
          exact (List.mem_append.mp inNew).resolve_right (fun h => eq (List.mem_singleton.mp h))
      · intro x y i parent
        by_cases eq : x=d.head
        · subst x
          simp only [add,Function.update_self,Option.some.injEq,Prod.mk.injEq] at parent
          exact parent.2 ▸ kept
        · apply ih.rows (x:=x) (y:=y)
          simpa [add,eq] using parent

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)
private abbrev bank := (NativeLocalEntrance.keep es conn).get
private abbrev marks := (NativeLocalPivots.bits es conn s).get
abbrev forest := NativeLocalEntrance.ownerTree es conn s
private abbrev finalState := run es (bank es conn) (marks es conn s) n

theorem member (j : Fin m) : bank es conn j=true ↔ j∈NativeTwoPass.selected es := by
  rw [show bank es conn=OriginalLocal.active es from NativeLocalEntrance.keep_exact es conn]
  simp only [NativeTwoPass.selected,List.mem_filter,List.mem_finRange,true_and,NativeTwoPass.exact_mask]

theorem all_seen (v : Fin n) : v∈(finalState es conn s).seen := by
  let st := finalState es conn s
  have filled := OwnerForest.finished es (bank es conn) (marks es conn s)
  have propagate {u z : Fin n} (p : TruncatedPrim.Walk (OriginalLocal.tagged es)
      (NativeTwoPass.run (OriginalLocal.tagged es) conn).kept u z) : u∈st.seen → z∈st.seen := by
    induction p with
    | nil => exact id
    | cons e _ ih =>
      rintro inside
      apply ih
      obtain ⟨⟨i,d⟩,kept,rfl,rfl⟩ := e
      have active : bank es conn i=true := (MSTTreeBuilder.flagged _ _).mpr kept
      have arc : Uses es (tail (OriginalLocal.tagged es) (i,d)) i (head (OriginalLocal.tagged es) (i,d)) :=
        ⟨_,rfl,rfl,by cases d; exact .inl ⟨rfl,rfl⟩; exact .inr ⟨rfl,rfl⟩⟩
      exact OwnerForest.closed filled (.cons ⟨i,active,arc,le_rfl⟩ (.nil _)) inside
  apply propagate (NativeTwoPass.spanning _ conn s v)
  exact ((provenance es _ _ n).seeds s (NativeLocalPivots.pivot_source es conn s)).1

theorem rooted (v : Fin n) : (forest es conn s).parent.get v=none ↔ marks es conn s v=true := by
  rw [show (forest es conn s).parent.get v=(finalState es conn s).parent v from OwnerForest.parents _ _]
  have p := provenance es (bank es conn) (marks es conn s) n
  exact ⟨p.roots v (all_seen es conn s v),fun hit => (p.seeds _ hit).2⟩

theorem chosen {x y : Fin n} {i : Fin m} (pr : (forest es conn s).parent.get x=some (y,i)) :
    i∈NativeTwoPass.selected es := by
  apply (member es conn i).mp
  exact (provenance es _ _ n).rows ((OwnerForest.parents _ _).symm.trans pr)

def owner (x : Fin n) := (LocalArms.data es (forest es conn s) x).owner

theorem marked_owner (x : Fin n) : marks es conn s (owner es conn s x)=true :=
  (rooted es conn s _).mp (LocalArms.arm_properties (LocalArms.computed (forest es conn s) x)).1

theorem parent_owner {x y : Fin n} {i : Fin m} (pr : (forest es conn s).parent.get x=some (y,i)) :
    owner es conn s x=owner es conn s y := by
  let st := finalState es conn s
  have good := OwnerForest.run_sound es (bank es conn) (marks es conn s) n
  have eq := (good.links ((OwnerForest.parents _ _).symm.trans pr)).2.2.2.2
  change (LocalArms.data es (OwnerForest.forest good) x).owner=(LocalArms.data es (OwnerForest.forest good) y).owner
  rw [OwnerForest.table_eq,OwnerForest.table_eq]
  simpa only [LocalArms.grow] using congrArg Datum.owner eq

theorem owner_fixed {x : Fin n} (pivot : marks es conn s x=true) : owner es conn s x=x := by
  let good := OwnerForest.run_sound es (bank es conn) (marks es conn s) n
  have root := good.roots x ((OwnerForest.parents _ _).symm.trans ((rooted es conn s x).mpr pivot))
  change (LocalArms.data es (OwnerForest.forest good) x).owner=x
  rw [OwnerForest.table_eq,root]
  rfl

private theorem parent_clear {x y : Fin n} {i : Fin m} (pr : (forest es conn s).parent.get x=some (y,i)) :
    marks es conn s x=false := by
  cases mark : marks es conn s x
  · rfl
  · rw [(rooted es conn s _).mpr mark] at pr
    contradiction

private theorem parent_step {x y : Fin n} {i : Fin m} (pr : (forest es conn s).parent.get x=some (y,i))
    (clear : marks es conn s y=false) : NativeLocalPivots.Step es conn s x y := by
  obtain ⟨row,read,_,forward|backward⟩ := (forest es conn s).incidence pr
  all_goals obtain rfl := Option.some.inj read
  · exact ⟨(i,false),chosen es conn s pr,forward.1,forward.2,parent_clear es conn s pr,clear⟩
  · exact ⟨(i,true),chosen es conn s pr,backward.2,backward.1,parent_clear es conn s pr,clear⟩

private theorem roster {x : Fin n} {d : Datum n} (arm : Arm (forest es conn s) x d) :
    ∃ vs : List (Fin n),vs.Nodup ∧ vs.length=d.steps ∧
      ∀y∈vs,(forest es conn s).order y≤(forest es conn s).order x ∧ marks es conn s y=false ∧
        Path (NativeLocalPivots.Step es conn s) x y := by
  induction arm with
  | stop => exact ⟨[],by simp,rfl,by simp⟩
  | @step x y i d pr prior ih =>
    obtain ⟨vs,nd,size,rest⟩ := ih
    have early := (forest es conn s).earlier pr
    have openX := parent_clear es conn s pr
    have no : x∉vs := fun mem => (not_le_of_gt early) (rest x mem).1
    refine ⟨x::vs,List.nodup_cons.mpr ⟨no,nd⟩,by simpa [LocalArms.grow] using congrArg Nat.succ size,?_⟩
    intro z inside
    rcases List.mem_cons.mp inside with rfl | hit
    · exact ⟨le_rfl,openX,.nil _⟩
    · obtain ⟨before,free,path⟩ := rest z hit
      have freeY : marks es conn s y=false := by
        cases path with
        | nil => exact free
        | cons e _ => exact e.choose_spec.2.2.2.1
      exact ⟨before.trans early.le,free,.cons (parent_step es conn s pr freeY) path⟩

theorem depth (x : Fin n) : (LocalArms.data es (forest es conn s) x).steps<NativeLocalPivots.limit n := by
  obtain ⟨vs,unique,number,group⟩ := roster es conn s (LocalArms.computed (forest es conn s) x)
  rw [←number]
  cases vs with
  | nil => exact NativeLocalPivots.limit_pos _
  | cons a rest =>
    have hit := (group a List.mem_cons_self).2
    have free : marks es conn s x=false := by
      cases hit.2 with
      | nil => exact hit.1
      | cons e _ => exact e.choose_spec.2.2.2.1
    obtain ⟨G,small,whole⟩ := NativeLocalPivots.deleted es conn s x free
    have part : a::rest⊆G := fun y mem => whole y (group y mem).2.2
    exact ((List.subperm_of_subset unique part).length_le).trans_lt small

theorem height : LocalArms.height es (forest es conn s)≤NativeLocalPivots.limit n := by
  exact Finset.sup_le (fun x _ => (depth es conn s x).le)

end UndirectedSSSP.NativeLocalArmBounds
