import NativeCertificateTour

/-! Sum the real local certificate charges against the actual capped
join heights. Zero-height links contribute zero to the physical bill. -/
noncomputable section
namespace UndirectedSSSP.NativeCappedMass
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeClockGaps (Leg Anchors)
open NativeCertificateTour (Certificate attach)
variable {n : Nat} {V I J : Type*} {G : OriginalOutput.Graph V ℝ≥0 J} {points : Anchors (Fin n) V}

theorem bound (t : Tree n I ℝ) (legs : ∀e,e∈t.links→Leg G points e.tail e.head) (factor cap : ℝ)
    (paid : ∀e (present : e∈t.links),(legs e present).cost≤factor*min e.height cap) :
    (attach t legs).mass≤factor*(t.links.map (fun e => min e.height cap)).sum := by
  induction t with
  | leaf => simp [attach,Certificate.mass,Tree.links]
  | join l e r il ir =>
    let left := fun f h => legs f (List.mem_cons_of_mem e (List.mem_append_left r.links h))
    let right := fun f h => legs f (List.mem_cons_of_mem e (List.mem_append_right l.links h))
    have lp := il left (fun f h => paid f (List.mem_cons_of_mem e (List.mem_append_left r.links h)))
    have rp := ir right (fun f h => paid f (List.mem_cons_of_mem e (List.mem_append_right l.links h)))
    have edge := paid e List.mem_cons_self
    change (attach l left).mass+(legs e List.mem_cons_self).cost+(attach r right).mass≤_
    simp only [Tree.links,List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    nlinarith only [lp,rp,edge]

end UndirectedSSSP.NativeCappedMass
