import NativeAtomCopyDispatch
import NativeOrdinaryExecutionLedger

/-! Execute original callbacks from the retained local-copy rows. Physical
weights, readiness donors, spent bits and host wakes are taken from the
original operation. Passive incidences keep their original edge numbers. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomCopyRuns
open scoped NNReal
open NativeAtomCopyDispatch (Move)
open NativeCopiedRows (Copy Placement)
open ExecutableFrontend (InputEdges SourceMask)
open NativeAtomBank (Entry)
open NativeVariableCenters (Prepared)
open NativeShadowSeeds (seed back)
open NativeSubatomBusinessRows (handle)
open LocalCopies (Arc)
open PhysicalBusiness (GraphRows Batch Body)
open ProxyCalendar (Fire)
set_option quotPrecheck false
set_option maxHeartbeats 700000

variable {edges : NativeRoles.Edges n m}

/-- An independent ready or terminal launch may occur at each live slot.
Direct and passive launch addresses are fixed by the stored donor. -/
def batches (cache : NativeRoles.Table n b) (layout : Placement n 16)
    (x : Move edges A) : List (Batch (OriginalRows.graph edges) (@Copy.site n 16)) :=
  match x.demand with
  | .original ordinal op =>
    let tail : Copy n 16 := ⟨op.tail,x.fromSlot⟩
    let head : Copy n 16 := ⟨op.head,x.toSlot⟩
    if layout.live tail && layout.live head then
      (NativeCopiedRows.launchSlots op.dispatch x.fromSlot).filterMap fun k =>
        (⟨ordinal,op,x.fromSlot,x.toSlot,k⟩ : NativeCopiedRows.Registered edges 16).batch cache layout
    else []
  | .host _ => (x.batch cache layout).toList

theorem launches (cache : NativeRoles.Table n b) (layout : Placement n 16) (x : Move edges A) :
    (batches cache layout x).length≤16 := by
  unfold batches
  split
  · rename_i ordinal op _
    dsimp only
    split
    · apply (List.length_filterMap_le ..).trans
      cases op.dispatch <;> simp [NativeCopiedRows.launchSlots]
    · exact Nat.zero_le _
  · exact (Option.length_toList_le ..).trans (by decide)

def code (cache : NativeRoles.Table n b) (layout : Placement n 16) (xs : List (Move edges A)) :
    GraphRows (OriginalRows.graph edges) (@Copy.site n 16) := by
  let records := xs.filterMap Move.original
  let stored := NativeCopiedRows.rawTable records
  let passive := fun x : Copy n 16 => (stored.get x.index).map fun row => (row.head,(edges.get row.op.id).weight)
  exact ⟨NativeCopiedRows.roster cache layout,passive,NativeCopiedRows.raw_actual records,
    xs.flatMap (batches cache layout)⟩

/-- Original passive rows and ready donors use the same retained input as
the executable body callback. Preparing the global dense address table is
shared by all its calls. -/
def retire (program : GraphRows (OriginalRows.graph edges) (@Copy.site n 16))
    (admit : Fire→Copy n 16→ℝ≥0→Bool) (front : Fire→Fire→NativeCuts.Cut ℝ)
    (fire : Fire) (bank : Body (Copy n 16)) := program.perform admit front fire bank

theorem original_prices (cache : NativeRoles.Table n b) (layout : Placement n 16) (xs : List (Move edges A))
    (admit : Fire→Copy n 16→ℝ≥0→Bool) (front : Fire→Fire→NativeCuts.Cut ℝ) (s : Fin n)
    (fire : Fire) (bank : Body (Copy n 16)) (valid : PhysicalBusiness.Sound (OriginalRows.graph edges) s Copy.site bank) :
    PhysicalBusiness.Sound (OriginalRows.graph edges) s Copy.site
      (retire (code cache layout xs) admit front fire bank).1 :=
  (code cache layout xs).sound admit front fire bank valid

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {prepared : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (e : Entry q limit prepared index ε) (j : Nat)
local notation "cache" => e.out.base.cache
local notation "part" => NativeAtomServiceGraph.block cache
local notation "entry" => NativeAtomServiceGraph.entrance cache
local notation "par" => NativeRadialCompiler.parameters q.addresses.size
local notation "geom" => NativeGroupedSolve.geometry q par
local notation "graph" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "src" => entry e.out.piece.atom.anchor
local notation "raw" => NativeSubatomProgram.rows graph conn src j
local notation "rows" => (cache).short
local notation "directory" => NativeAtomCopyDispatch.directory e j
local notation "mk" => NativeAtomCopyDispatch.make e j
local notation "old" => handle graph conn src j
local notation "rowid" => NativeAtomOrdinaryWord.rowId cache

def program (layout : Placement q.addresses.size 16) :=
  code (NativeRoles.table geom) layout (NativeAtomCopyDispatch.build e j)

inductive Sent : LocalCopies.Copy (part).size → LocalCopies.Copy (part).size → List (Fin (rows).length) → Prop where
  | nil (x) : Sent x x []
  | turn {x a rs} : Sent x a.tail rs → a∈raw → a.id=none → Sent x a.head rs
  | write {x a rs} (r : Fin (rows).length) : Sent x a.tail rs →
      a∈raw → a.id=some (rowid r) → a.tail.site=entry ((rows).get r).fromPort →
      a.head.site=entry ((rows).get r).toPort → mk a r∈(directory).get (old a.tail) → Sent x a.head (rs++[r])

def left (r : Fin (rows).length) := entry ((rows).get r).fromPort
def right (r : Fin (rows).length) := entry ((rows).get r).toPort

def readWord (start : Fin (part).size) (rs : List (Fin (rows).length)) :=
  rs.foldlM (m:=Option) (fun x r => if x=left e r then some (right e r) else none) start

private theorem cancel {A : Type} {xs ys : List A} {x y : A} (eq : xs++[x]=ys++[y]) : xs=ys ∧ x=y := by
  have h := congrArg List.reverse eq
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    List.cons.injEq,List.reverse_inj] at h
  exact ⟨h.2,h.1⟩

theorem route {x y ids} (path : NativeLargeShellBank.Route raw x y ids) :
    ∀(rs : List (Fin (rows).length)) (last : Fin (part).size),ids=rs.map rowid →
      readWord e x.site rs=some last → y.site=last ∧ Sent e j x y rs := by
  induction path with
  | nil =>
    intro rs last seq word
    have empty : rs=[] := List.map_eq_nil_iff.mp seq.symm
    subst rs
    exact ⟨Option.some.inj word,.nil _⟩
  | @snoc a ids path saved ih =>
    intro rs last seq word
    have physical := NativeSubatomGateGeometry.physical graph conn src j a saved
    rcases physical with ⟨tag,same⟩|⟨id,tag,used⟩
    · simp only [tag,Option.toList_none,List.append_nil] at seq
      obtain ⟨finish,sent⟩ := ih rs last seq word
      exact ⟨same.symm.trans finish,.turn sent saved tag⟩
    · simp only [tag,Option.toList_some] at seq
      induction rs using List.reverseRecOn with
      | nil => simp at seq
      | append_singleton ls r _ =>
        rw [List.map_append,List.map_singleton] at seq
        obtain ⟨codes,rfl⟩ := cancel seq
        have next : ((readWord e x.site ls).bind fun v => if v=left e r then some (right e r) else none)=some last := by
          simpa [readWord,List.foldlM_append] using word
        cases seen : readWord e x.site ls with
        | none => simp [seen] at next
        | some from_ =>
          simp only [seen,Option.bind_some] at next
          split at next
          next aligned =>
            obtain rfl := Option.some.inj next
            obtain ⟨finish,sent⟩ := ih ls from_ codes seen
            have left_ : a.tail.site=left e r := finish.trans aligned
            obtain ⟨edgeA,hA,_,orient⟩ := used
            obtain rfl := Option.some.inj hA
            have orig := NativeAtomOrdinaryWord.issued cache (ε/65) r
            obtain ⟨edgeB,hB,_,real⟩ := orig
            obtain rfl := Option.some.inj hB
            have dirs : a.head.site=right e r := by
              have source : (graph).get (rowid r)=_ := NativeAtomServiceGraph.read cache (ε/65) (rowid r)
              rw [NativeAtomOrdinaryWord.numbered] at source
              have starts := (NativeAtomOrdinaryWord.active cache r).1
              have ends := (NativeAtomOrdinaryWord.active cache r).2
              have atL : ((graph).get (rowid r)).left=left e r := by
                rw [source];change (part).index (NativeLocalCenters.number (NativeLocalCenters.center _))=_
                exact congrArg (fun z => (part).index (NativeLocalCenters.number z)) starts.symm
              have atR : ((graph).get (rowid r)).right=right e r := by
                rw [source];change (part).index (NativeLocalCenters.number (NativeLocalCenters.center _))=_
                exact congrArg (fun z => (part).index (NativeLocalCenters.number z)) ends.symm
              rcases orient with ⟨start_,stop_⟩|⟨back_,back⟩
              · exact stop_.symm.trans atR
              · exact back_.symm.trans (atL.trans (left_.symm.trans (back.symm.trans atR)))
            exact ⟨dirs,.write r sent saved tag left_ dirs (NativeAtomCopyDispatch.listed e j a saved r tag left_ dirs)⟩
          next => contradiction

local notation "rank" => (NativeAtomOrdinaryWord.scale q).rank
local notation "stretch" => NativeLocalCenters.distortion (par).half 1
variable (dist : Fin q.addresses.size→ℝ≥0) (metric : ∀x,OriginalOutput.IsDistance (NativeSelectedPaths.graph q.numerical) q.source x (dist x))
  (v : Nat→Fin e.out.piece.block.size) (ids : Nat→Fin e.out.base.cache.short.length) (N : Nat)
  (occurs : ∀i<N,e.out.base.cache.short[ids i].fromPort=v i ∧ e.out.base.cache.short[ids i].toPort=v (i+1) ∧
    NativeDemandWords.Selected (NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size))
      dist (NativeRadialCompiler.parameters q.addresses.size).guard e.out.base.cache.short[ids i].demand)
local notation "vertices" => entry ∘ v
local notation "keys" => rowid ∘ ids

include occurs metric in
theorem selected (nonempty : 0<N) (ordinary : NativeLocalModes.mode (part).size rank=.recursive) :
    ∃y,y.site=vertices N ∧ LocalCopies.legal (NativeSubatomProgram.grid graph conn src rank) y ∧
      Sent e rank (LocalCopies.native (vertices 0) .inward) y (LocalWords.slice ids 0 N) := by
  have nn : 0≤stretch := by unfold NativeLocalCenters.distortion;positivity
  have covered : ((stretch).toNNReal:ℝ)≤(2:ℝ)^rank := by simpa only [Real.coe_toNNReal _ nn] using NativeAtomOrdinaryWord.covers (q:=q)
  have stable : LocalWords.Protected graph vertices keys N (stretch).toNNReal := by
    simpa only [Real.coe_toNNReal _ nn] using NativeAtomOrdinaryWord.selected e dist metric v ids N occurs nonempty
  obtain ⟨y,finish,legal,run⟩ := NativeSubatomProgram.numbered graph conn src rank (stretch).toNNReal covered ordinary
    vertices keys N (NativeAtomOrdinaryWord.uses e dist v ids N occurs) stable
  have named (k : Nat) : LocalWords.slice keys 0 k=(LocalWords.slice ids 0 k).map rowid := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [LocalWords.slice,List.map_append,List.map_singleton,ih];rfl
  have transitions (k : Nat) (before : k≤N) : readWord e (vertices 0) (LocalWords.slice ids 0 k)=some (vertices k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨tail,head,_⟩ := occurs k (by omega)
      have saved := ih (by omega)
      simp only [LocalWords.slice,Nat.zero_add,readWord,List.foldlM_append,List.foldlM_cons,List.foldlM_nil] at saved ⊢
      rw [saved]
      have L : vertices k=left e (ids k) := congrArg entry tail.symm
      have R : right e (ids k)=vertices (k+1) := congrArg entry head
      change ((if vertices k=left e (ids k) then some (right e (ids k)) else none).bind some)=_
      rw [ite_eq_left L,R]
      rfl
  exact ⟨y,finish,legal,(route e rank run _ _ (named _) (transitions N le_rfl)).2⟩

end UndirectedSSSP.NativeAtomCopyRuns
