import NativeWarmInstall

/-! The matching group hooks actually traversed by a physical callback. A single
DFS builds a row at every real Euler leaf offset. Each row contains just its
static light exits, in parent-to-child order, with a frame slot and DFS interval.
Nominal boundaries and right cuts are read from the current snapshot. -/

namespace UndirectedSSSP.NativeMatchRows

open NativeCutPatches (Index Path Visit)
open NativeClockLCA (size offset)
open NativeCutTable (Face extent)
open NativeFrameRun (Frames Located Snapshot)
open NativeOwnerLedger (Interval)
open MarkTree (Site)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Match where
  slot : Nat
  interval : Interval

def route : {g : MarkTree.Tree ℝ} → Index g → Site g → Nat → Nat → List Match
  | _,.leaf _,.vertex _,_,_ => []
  | _,.node lw rw li _,.left x,base,lo =>
    let next := route li x (base+1) lo
    if rw.count≤lw.count then next else ⟨base+extent lw+1,(lo,lo+lw.count)⟩ :: next
  | _,.node lw rw _ ri,.right x,base,lo =>
    let atLeaf := lo+lw.count
    let next := route ri x (base+extent lw+2) atLeaf
    if rw.count≤lw.count then ⟨base+extent lw+1,(atLeaf,atLeaf+rw.count)⟩ :: next else next

theorem light_exits {g : MarkTree.Tree ℝ} (idx : Index g) (x : Site g) (base lo : Nat) :
    (route idx x base lo).map Match.interval = NativeWarmPaths.lightChildren idx x lo := by
  induction idx generalizing base lo with
  | leaf => cases x; rfl
  | node lw rw l r il ir =>
    cases x <;> by_cases heavy : rw.count≤lw.count <;>
      simp [route,NativeWarmPaths.lightChildren,heavy,il,ir]

/-- The internal Euler visits have empty rows. Active exits are prepended to the
DFS stack and copied in parent-to-child order only at leaf registration. -/
def emit : {g : MarkTree.Tree ℝ} → Index g → Nat → Nat → List Match → List (List Match) → List (List Match)
  | _,.leaf _,_,_,active,tail => active.reverse :: tail
  | _,.node lw rw l r,b,lo,active,tail =>
    let m := b+extent lw+1
    let split := lo+lw.count
    let ar := if rw.count≤lw.count then ⟨m,(split,split+rw.count)⟩::active else active
    let al := if rw.count≤lw.count then active else ⟨m,(lo,split)⟩::active
    [] :: emit l (b+1) lo al ([] :: emit r (b+extent lw+2) split ar ([]::tail))

private theorem emit_append {g : MarkTree.Tree ℝ} (idx : Index g) (base lo : Nat) (active : List Match)
    (tail : List (List Match)) : emit idx base lo active tail=emit idx base lo active []++tail := by
  induction idx generalizing base lo active tail with
  | leaf => rfl
  | node lw rw l r il ir =>
    let left := if rw.count≤lw.count then active else ⟨base+extent lw+1,(lo,lo+lw.count)⟩::active
    let right := if rw.count≤lw.count then ⟨base+extent lw+1,(lo+lw.count,lo+lw.count+rw.count)⟩::active else active
    change [] :: emit l _ _ left ([] :: emit r _ _ right ([]::tail)) = ([] :: emit l _ _ left ([] :: emit r _ _ right [[]]))++tail
    rw [il _ _ _ ([] :: _),il _ _ _ ([] :: _),ir _ _ _ ([]::tail),ir _ _ _ [[]]]
    simp

private theorem extent_rows {g : MarkTree.Tree ℝ} (idx : Index g) (base lo : Nat) (active : List Match)
    (tail : List (List Match)) : (emit idx base lo active tail).length=size g+tail.length := by
  induction idx generalizing base lo active tail with
  | leaf => simp [emit,size,Nat.add_comm]
  | node lw rw l r il ir => simp [emit,size,il,ir]; omega

private theorem row_at {g : MarkTree.Tree ℝ} (idx : Index g) (x : Site g) (base lo : Nat)
    (active : List Match) (tail : List (List Match)) :
    (emit idx base lo active tail)[offset x]?=some (active.reverse++route idx x base lo) := by
  induction idx generalizing base lo active tail with
  | leaf => cases x; simp [emit,offset,route]
  | @node l r w lw rw li ri il ir =>
    let split := lo+lw.count
    let L := if rw.count≤lw.count then active else ⟨base+extent lw+1,(lo,split)⟩::active
    let R := if rw.count≤lw.count then ⟨base+extent lw+1,(split,split+rw.count)⟩::active else active
    cases x with
    | left x =>
      have below := il x (base+1) lo L ([]::emit ri (base+extent lw+2) split R ([]::tail))
      change ([] :: emit li _ _ L ([]::emit ri _ _ R ([]::tail)))[1+offset x]?=_
      rw [Nat.one_add,List.getElem?_cons_succ,below]
      by_cases heavy : rw.count≤lw.count <;> simp [route,L,split,heavy,List.append_assoc]
    | right x =>
      let extra := [] :: emit ri (base+extent lw+2) split R ([]::tail)
      have length := extent_rows li (base+1) lo L []
      have found := ir x (base+extent lw+2) split R ([]::tail)
      change ([] :: emit li _ _ L extra)[size l+2+offset x]?=_
      rw [show size l+2+offset x=(size l+1+offset x)+1 by omega,List.getElem?_cons_succ,emit_append,
        List.getElem?_append_right (by simp only [length,List.length_nil,Nat.add_zero]; omega)]
      simp only [length,List.length_nil,Nat.add_zero,show size l+1+offset x-size l=offset x+1 by omega,
        extra,List.getElem?_cons_succ,found]
      by_cases heavy : rw.count≤lw.count <;> simp [route,R,split,heavy,List.append_assoc]

def directory (idx : Index g) := (emit idx 0 0 [] []).toArray

theorem directory_exact {g : MarkTree.Tree ℝ} (idx : Index g) (site : Site g) :
    (directory idx)[offset site]?=some (route idx site 0 0) := by
  simpa [directory] using row_at idx site 0 0 [] []

theorem directory_size (idx : Index g) : (directory idx).size=size g := by
  simp [directory,extent_rows]

def read (rows : Array (List Match)) (s : Snapshot) : List Match := rows[s.address]?.getD []

theorem read_exact {g : MarkTree.Tree ℝ} (idx : Index g) {s : Snapshot} {old : Array Face} {v : Visit g}
    (live : Located 0 old s v) :
    read (directory idx) s=route idx v.path.site 0 0 ∧
    (read (directory idx) s).length≤(NativePassiveDeltas.leaves g).log2 := by
  have row : read (directory idx) s=route idx v.path.site 0 0 := by
    simp [read,live.address,directory_exact]
  have edges := congrArg List.length (light_exits idx v.path.site 0 0)
  simp only [List.length_map] at edges
  exact ⟨row,row ▸ edges ▸ NativeWarmPaths.light_count idx v.path.site 0⟩

/-- Every matched hook reads the actual right face of its own branching visit.
The proof follows the path. The executable lookup uses just its stored slot. -/
theorem on_path {g : MarkTree.Tree ℝ} (idx : Index g) (path : Path g) (base lo : Nat) (data : Array Face)
    (live : Frames path base data) (group : Match) (had : group∈route idx path.site base lo) :
    ∃ cell : NativeCuts.Slice ℝ, data[group.slot]?=some (NativeCutTable.fromCell cell) := by
  induction idx generalizing base lo with
  | leaf => cases path; contradiction
  | @node l r w lw rw li ri il ir =>
    cases path with
    | left cell wl wr child =>
      cases heavy : decide (rw.count≤lw.count) with
      | true =>
        have h := of_decide_eq_true heavy
        exact il child _ _ live.2 (by simpa [route,Path.site,h] using had)
      | false =>
        have h := of_decide_eq_false heavy
        simp only [route,Path.site,h,↓reduceIte,List.mem_cons] at had
        rcases had with rfl | later
        · exact ⟨cell,by simpa [NativeCutTable.extent_exact] using live.1⟩
        · exact il child _ _ live.2 later
    | right cell wl wr child =>
      have lower := live.2
      rw [NativeCutTable.extent_exact] at lower
      by_cases heavy : rw.count≤lw.count
      · simp only [route,Path.site,heavy,↓reduceIte,List.mem_cons] at had
        rcases had with rfl | later
        · exact ⟨cell,by simpa [NativeCutTable.extent_exact] using live.1⟩
        · exact ir child _ _ lower (by simpa [NativeCutTable.extent_exact] using later)
      · exact ir child _ _ lower (by simpa [route,Path.site,heavy,NativeCutTable.extent_exact] using had)

end UndirectedSSSP.NativeMatchRows
