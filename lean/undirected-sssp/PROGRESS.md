# Formalization progress

This branch targets Theorem 1.1 of the undirected SSSP manuscript: deterministic exact shortest paths with nonnegative real weights in O(m + n log^(4) n) time. The complete theorem, including the cost of one implemented end-to-end execution, is **not yet proved**.

## Verification evidence

- Revision f27585bbe447bcb294195377d5f1299b3176bf78 compiled the corrected three-anchor rows and physical site routes, but its new shared auxiliary-sweep implementation stopped most downstream jobs before their targets were checked. The immediate follow-up repairs the dependent dispatch equations and scan equalities, the new bin-index syntax/transports, and the light-tape induction alternatives. Final ordinary output and the mounted chain are still pending their own successful checks.

- At revision eed7c26786beb86a5eb3efbd9bddcd3e1e942ae1, the abstract-forest MountedOperational module compiled, followed by GraftActiveCharge (2.6 s) and GraftEmitter (8.3 s). PreparedQuotedBankSize and AssignedMountedResources also compiled. These are module-level observations from failed larger jobs: the full propagation chain still stopped in three subsequent concrete-instance elaborations. This batch factors the short-move and exterior-payment conclusions at the same abstract physical forest, and fixes the two reported RunCounts proof errors. It does not claim the whole algorithm or its total cost is verified.

- At revision fe6513efa26d8c66f7c4876ee07e64cfd749124f, prepared-propagation completed 4,946 jobs and audited 33,822 public constants and their transitive dependencies, including the actual configured callback uniqueness and total-population proof. The independent light-addresses job completed 4,313 jobs and audited 31,494 public constants, including the native light-prefix address table. These successes do not certify the entire input-facing algorithm; its upstream measured execution and placement closures still required the new repairs below.

- At revision 66373ff4b15aaf77dce0ffc9dad9686ae9b06343, mounted-geometry completed 4,959 build jobs and audited 35,288 public constants and their transitive dependencies. This includes the active, proxy and front-terminal/terminal-short geometry chain. The same revision's full real build and mounted propagation were not verified; its focused propagation exposed a redundant proof step in GraftChoice, and the ordinary, home and placement groups exposed further errors repaired below.

- At revision 95a18c74c61a924b67c3f70509981002f6d74e42, placement-catalogues completed 4,742 build jobs and audited 33,108 public constants and their transitive dependencies. This checks the actual painted and atom-origin catalogue bills; the independent placement-directory and exterior-bill closures are still under repair.

- At revision 5321f138a0fb4a95e31305c39317ddecb3722d7e, the separated configured-propagation job completed its 4,945-job build and audited 33,813 public constants and their transitive dependencies. This includes configured passive selection, execution, and completion. The mounted instance is checked independently and remains pending its dependency fixes.

- At revision 7034d70212755784e588e87f15f0baffdda22241, the configured-propagation closure completed 5,200 build jobs and audited 36,056 public constants with their transitive dependencies. This covers the eight restored configured modules and the mounted-service wrapper at that revision. Later additions and changed dependencies require their own check.

- At revision b779a007a47cdff00146e55d0df7f0d60ee28fde, the real project completed all 8,034 build jobs and Check.lean. Its full audit then stopped because the explicitly imported core umbrella SSSP.olean had not been built. The workflow now builds that module before auditing; this fixes the missing artifact without narrowing the audit.
- At revision ff6dcefa0126ee210ad1ef05c25142af60dd8187, the focused CopyMinimum build and transitive audit passed, checking 1,051 public constants.
- At revision 2b1b1387302a12b5ee86096a102872ca9d28a2b2, the focused flattened-LCA build and transitive audit passed, including the actual Euler payload and regular-row receipt interface.
- Revision a5d8f09fe33165522e0b7a29f7eeb90a3b0be921 repairs compiler errors in donor release provenance, raw-write preservation, and the measured reference price query. Its successor must receive its own CI result.
- The new ordinary-retirement and warm-header modules registered in this batch are pending compilation and audit. Source inspection or an earlier revision's success is not verification of this revision.

Both workflows run on pushes to this branch. The full workflow retains the registered build, Check.lean, transitive axiom audit, proof-hole rejection, and dependency-pin check. Focused checks compile selected dependency closures and apply the same axiom whitelist; they do not replace the full check. Allowed logical axioms are propext, Quot.sound, and Classical.choice.

## Current execution and closure candidates

The current batch registers 33 additional roots (2,356 total). The ordinary branch now contains a complete source candidate for DueAnswers.shortest and OriginalOutputChecked.checked, using a strict original-distance induction over actual published suffixes, received envelopes, resumed memo records and archived retirements. The independent ordinary-output job compiles and audits this final conclusion. It remains a candidate until that job succeeds; no correctness hypothesis or claimed checker result is accepted as a replacement for its proof.

The actual home execution now uses its date cursor and touched-ticket requeue to select current input. HomeAgenda.no_row_scan and AssignedAlgorithmWork.row_scans refer to the same returned carry and assert zero whole-row scans. Parent-frame stamps, child itineraries, inbox expiry and home exposure remain tied to actual stored occurrences. Requeue work and dense template initialization still need their own complete bounds; zero row scans does not make those operations free.

The placement branch connects actual expanded seams to their original container heights, ordinary clipped-bin endpoints and ordinary-LCA heights. The numeric bin table is indexed by the actual two-tree incidence data. The combined-certificate DFS order and the ordinary printed-tree DFS order are kept distinct. No aggregate weighted-path bound is claimed before the ordering, prefix-work and host/frame occurrence bills are closed.

Both CI workflows now also reject compiler PANIC messages even if a Lean process returns success. Public declarations continue to be checked with the existing transitive axiom whitelist.

Remaining manuscript sections: §6.2, §7.1, §7.6, §8, §§9.2–9.4, §10. None is marked complete solely because a source candidate or an individual module is present.

## Integrated ordinary-service obligations

The physical ordinary banks isolate each packet's real address interval before zero-ingress deposits. The fence fold preserves the machine state and charges at most 20*n, including its bank potential change.

The temporal modules connect the real compact-address program, clipped execution, and distributed output checkpoints. They prove strict reverse-time barriers for the actual sample archive, including resumed and retiring invocations. Ambient handle prices use shortest distances in the original graph: numbered physical routes prove transport even when receipts enter through different boundaries. No single-source local-distance assumption is substituted for that transport fact.

The new tight-wire lemma combines the actual snapshot/write history with the temporal barrier to propagate an exact tail price to the head snapshot. Its Records premise and the exact tail event-key bound still need to be discharged along the real execution.

The new retirement chain follows actual selected continuations and final packet cells. It derives finished-handle samples from a returning empty cache, and proves that each atom has an actual retiring callback in the published execution. The separate SeenSamples chain follows retained samples back to their first published original-copy readings. These modules are pending CI; a complete induction proving exact final ordinary outputs remains open.

## Integrated first adjustment

Each actual regular-row directory builds one plateau payload per root. A same-root request keeps its original binary RMQ result for the existing direction, delay, and allowance tests, and performs one payload lookup to obtain its physical flattened-LCA word.

Payload setup is bounded by 14 times the root leaf total, including layout construction, visits, comparisons, emitted list cells, and array cells. The row-loop coefficient includes the additional read. The complete preprocessing ledger must still incorporate every directory, source-slot preparation, and physical dispatch.

The completed-anchor bill applies to the actual indexed forest but retains an explicit weighted metric total. The first-host port result bounds distinct physical front/rear ticks by two at each positive unit above a leaf. It does not bound repeated operation rows by two.

## Integrated donor and warm-header obligations

The handled-donor journal carries actual emitted handles into the retained inbox and identifies their count with released occurrences. The matched callback performs expiry and reinstallation once, then uses that inbox in the physical transaction. Retained donor keys preserve their actual input provenance.

FirstProxy handles an actual first offer into an empty, currently warm bin and reads its saved header before installing the attained minimum. SparseOffers consumes the real pending inbox once, counts owner checks, and retains explicit cold-queue charges. CursorInstall obtains entering groups from the actual warm cursor rather than searching the tree.

HeaderPrefix identifies the earlier physical first-save event. MemoHeaders follows actual retained child memos: a need for a saved header either came from an input memo or is justified by a write during the same run. The corresponding WarmProgram output page preserves that header. These newly registered modules are pending CI. Full callback coverage, leaving/cooling, and the cost of the remaining two-generation guard still require integration.

The reference price trie exposes failed internal expansions explicitly. Independent minima can cause linear empty scans, even under ordered cuts; its correctness and attained-minimum properties do not establish the target update/query bound. It has not been substituted into the final algorithm on the strength of an unproved performance claim.

## Remaining manuscript obligations

| Section | Remaining obligation |
| --- | --- |
| 6.2 | Instantiate tight-edge progress and exact ordinary outputs from the real run; aggregate waiting, all-depth probes, writers, openings, and deposits. |
| 7.1 | Complete first-adjustment and preparation costs for the same retained end-to-end execution. |
| 7.6 | Install and bound the actual large-mode three-iterated-logarithmic local service, including hierarchy preparation and physical dispatch. |
| 8 | Complete source-to-output propagation on the same assigned/promoted mounted layout used by the new executor. |
| 9.2-9.4 | Bound actual weighted boundary inventory and repeated fallback occurrences; establish complete donor/master coverage and weighted pop/revisit charges. |
| 10 | Compose correctness and every cost term of one implemented algorithm into the original-input running-time theorem. |

A source module that exposes a residual cost or a proof premise is an intermediate obligation, not a discharge of these sections.

## Shared physical purchases and exterior debits

The production PhysicalOffers inventory now uses one forest-wide atom-pair batch for its sparse pairs and every restored-anchor sheet transition. Query identifiers preserve duplicate requests. Prefix offsets provide each sheet's actual pair indices; the public singleton road is a proof specification, while the production mount binds the shared batch once. The number of sparse plus sheet requests is at most twice the total Y-leaf population.

The new indexed exterior debit theorem uses every actual completed-page adjacency. A receipt requests its two physical reserves and intervening finish gaps. The bound keeps both excess load above each native slot rate and actual prices of purchases without an exterior receipt explicit:

    epsilon * actual_total <= 249600 * original_address_count
                              + epsilon * (excess + missing).

This is not yet a linear bound on the whole inventory. The native exterior stock has a proved linear candidate bound, but the occurrence/capacity argument, missing atom purchases, complete numeric preparation costs, and the pre-first-adjustment original anchor remain outstanding. These new sources and the changed production inventory require CI validation.

## Recovery checkpoint and proof status

This checkpoint replays twelve compiler repairs against the pinned source tree. It fixes dependent vector reads, explicit recursive cold ranges, section variables, donor provenance and memo-header typing. In CappedMetricLaunch the transport premise now spells out `pts.time dist` rather than using a section-local notation: the previous spelling silently introduced `sorryAx` even though compilation reported success. The repaired launch endpoints passed a local transitive axiom check before the executor disconnected. The public-constant whitelist remains unchanged.

The executor subsequently became unavailable with HTTP 502 and the code runtime was replaced. Previously pushed commits remain available. Uncommitted files in the old workspace are currently inaccessible, and temporary in-memory checkpoints were cleared. A prior local build or audit record does not establish that its entire source closure has been preserved in this branch. Recoverable text is being saved in explicit checkpoint branches and revalidated; reconstructed candidates are not treated as the earlier verified version.

The assigned/promoted output induction is a separate obligation from the earlier retained-layout solve_checked result. The complete Theorem 1.1, including all preparation and execution costs, remains open. The current revision requires its own full build, Check.lean and transitive axiom audit.

## Configured agenda recovery

Eight configured propagation modules have been restored from the former
proof structure: clock coordinates, within-root deadlines, root ordering,
ready-item provenance, cross-root offers, scalar propagation, strict raw
reads, and the actual zero-key source observation. They use the supplied
physical family throughout, so the assigned/promoted runtime can consume
them without reverting to the older layout. The new dependency closure
has its own foundation CI job and participates in the full public-axiom
audit. These reconstructed files require a fresh successful Lean run.

The mounted service's source argument names and archive-work projection
have been repaired. The next integration step is to discharge the chosen
mounted handles and their low/high propagation obligations. Section 8
remains open until that execution has a final exact-output theorem.

## Restored lifetime, donor, and directory candidates

The recovery branches now supply ten ordinary-service modules, nine donor
modules, and four placement modules to the registered build. Three
foundation jobs independently check these dependency closures, including
their public definitions and all transitive axioms.

The ordinary group transcript records actual continuation calls, including
the retiring call, and replays the associated work. The original-output
adapter retains attained labels and tree-recovery work; its exact-label
completion is deliberately kept outside the registered build until the
missing due-answer closure has been recovered and checked.

The growing donor interface shares current ownership and position tables
at delivery time. Its open, late-arrival, close, and retained transaction
statements account for the same physical operation. This candidate still
needs compilation, integration into the main scheduler, and removal or
payment of the old guard revisits.

The placement registration uses a shared coordinate and permission book.
The first scan and directory candidates measure the actual enumerated
occurrences and setup work. The restored dyadic-mass lemma is a component
of the remaining whole-input charge; it does not close that charge alone.

The assigned/promoted source and low-clock modules now consume the
configured agenda. Their source-compatible handle choice is derived from
the mounted records, and the low wake uses the actual registered batch
and its accepted clock test. The high/passive propagation and final
exact-output theorem remain outstanding. All reconstructed sources above
require successful fresh CI before they are counted as verified.

## Configured passive ports and first reads

The next configured layer reads passive ticket roots, adjustments, and
coordinates from the same family used by the agenda. Equal addresses
imply equal original coordinates; the first-receipt proof requires their
separation explicitly. This avoids assuming that virtual passive tickets
belong to the real callback directory. The configured writer, sufficient
gate, and first-eligible raw-read statements are registered and included
in the configured foundation job. Their mounted geometric and passive
path instances remain to be connected.

## Actual promoted passive predecessor prices

The configured passive selection now contains the actual tight registered
rows and their chosen memory bands. Its body-local execution theorem uses
the configured body index and archive. The assigned/promoted instance
derives every predecessor payment from NativeAssignedMountedPassivePrice
and the selected row's real band transition, then feeds those payments
into the same agenda's completion theorem. The seed's first-write payment
remains an explicit exterior-obligation boundary; this is not yet the
final shortest-path induction.

The full build additionally exposed three let-expression reductions in
mounted motion and two original-reading-budget elaborations. Their
source repairs are included, along with the remaining focused fixes.
These additions await fresh Lean compilation and public-axiom audit.

## Promoted terminal gate candidates

The assigned first-pass coordinate is now proved equal for handles with
the same numbered old base. That equality supplies a promoted same-base
movement bound. The actual late terminal and passive clone share a rear
bank or move forward for free, yielding a zero-price terminal test.

The high and late receipt-gate candidates use those concrete tests,
together with the configured archive's metric lower bound. High receipts
pay the fixed small movement margin; late receipts use the genuine host
arm and passive debt bound. Both are now in the mounted foundation job.
The outer exterior-entry and shortest-path induction are still open.

## Recovered execution and charging dependency closures

Forty additional candidate modules are registered in the same default library,
Check.lean, and the public axiom audit. Three focused jobs build the full
closures for ordinary correctness, placement catalogues, and growing service.
These are newly reconstructed sources and await fresh CI.

The ordinary closure follows the actual kernel, archive deposits, output
agenda, and bank fences. Query winners are located in the current block
meeting the request; the proof does not assume that an arbitrary request
contains every slot in that block. Launch seeds and retiring observations
still have to close the outer shortest-path induction.

The placement closure preserves catalogue occurrences and their serials.
Normalized positive-height installed hosts are traced to their source forks;
the selected inner receipt records the actual host path. The painted and
inner catalogue bounds remain components of the whole-input charge: the
existing indexed exterior excess/missing terms are not declared discharged.

The growing-service closure uses shared ownership and position tables,
counts the actual master inspection, and restores temporary sessions.
Unplaced arrivals retain their original new price. The final scheduler must
consume or preserve them and connect physical events to the same evolving
service state; this is not yet an end-to-end running-time theorem.

## Actual exterior-entry payment candidates

On commit 6492329 the growing-donors foundation completed 4,413 build jobs
and audited 32,738 public constants with transitive dependencies. The
donor-transfers foundation completed 5,170 build jobs and audited 38,520
public constants with transitive dependencies. The audit whitelist remains
propext, Quot.sound, and Classical.choice.

Five new assigned/mounted modules connect alias motion, rear entry motion,
one common numbered choice, actual callback row construction, and the
first passive receipt payment. The numbering bridge retains the same old
slots; it does not replace configured observations with a legacy execution.
The exterior proof obtains the genuine archived write, proves distinct
original coordinates, and pays the entry with the actual promoted clocks.

These candidates and seven focused source repairs are registered for fresh
compilation. The complete body propagation, outer shortest-path induction,
and whole-input running-time closure remain outstanding.

## Retired receipts, original anchors, and executed growing roots

Commit ef6b272 passed the ordinary-lifetimes foundation: 4,710 build jobs
and 32,679 public constants with transitive dependencies. Its public output
adapter is now freshly checked; this does not establish the missing
DueAnswers correctness closure. The actual mounted Rows, Coverage, Motion,
Words, Service, Observations, and LowClocks also compiled. The mounted
closure still failed at Scopes and the numbered-choice bridge; their
source repairs are included in this batch.

Twenty-six further candidate roots are registered. The body-path bridge
converts tight logical edges to the configured passive row book; actual
predecessor payments then supply retired receipts at the real high or late
callback. The active-service interface records that same observation and
its real before-bank. The active high path and outer induction remain open.

The ordinary archive closure records actual retiring observations, their
physical cuts, and literal scalar receipts. The next exact-answer proof
must connect these to every tight original edge and the real outer launch.

The placement implementation now includes a candidate third anchor at the
original source coordinate before the first adjustment. A shared fixed-rank
projection and address book feed the production inert-anchor pages; their
collision proofs distinguish all anchor pairs. NativeZero removes costs
between events with the same original source coordinate while retaining
the genuine cross-source terms. These changes require fresh CI and do not
yet discharge the complete indexed exterior charge or preparation work.

The growing-root candidate performs a real capped-kernel execution for
one focus body. It preserves the shared raw carry and deferred original
prices, follows selected physical leaves, closes active occurrences,
and stores the final page. The subsequent multi-body integration and
cross-root work bound remain outstanding. No global time bound is inferred
from these local service statements.

## Configured high paths and a shared growing agenda

Twenty-seven additional roots are registered as candidates for fresh compilation.
Shared physical scopes, active observer substitution and ready-short charges
now feed the assigned mounted layout. The direct first hop and subsequent
high hop use that layout's observations and retired receipts, retaining the
same numbered choices only for logical row and band facts. High-path suffixes
and the outer shortest-path induction still require this configured instance.

The growing agenda now constructs real per-body templates from named callback
sites and same-root prepaid tickets, shares the actual raw carry across one
capped-kernel traversal, and closes all body's open sessions before the root
page is stored. Per-body rejected prices and forward queues are retained.
This is a correctness candidate for the actual agenda; cross-root residual
consumption, generation guards, and the cost of global-sized per-body vectors
are not yet discharged.

The third-anchor preparation bill measures its two rank scans, physical lane
trees, scatter writes and overlays. The proposed 1,196,420 times input-size
bound is only this additional table stage after regular-bank and tree
compilation. It does not charge all preparation stages. The indexed-journal
seam lemmas retain actual packet locations and bound physical container
crossings. A source crossing now costs at most two inverse heights plus an
explicit escaped term; the proof locates both escaped endpoints outside the
container's physical image. That residual still needs the certificate-walk
charge before the exterior bound is closed.

Remaining sections: §6.2, §7.1, §7.6, §8, §§9.2–9.4, and §10. The final
same-execution correctness and O(m + n log^(4) n) theorem remain open.

## Assigned outputs, replay projection, and exact source-host receipts

Fifty more candidate roots are registered in this batch. The assigned
mounted propagation chain now reaches NativeAssignedGraftSolve.solve_checked:
its proposed proof covers hard and soft exterior arrivals, high-path
continuations, terminal exits, global shortest-path induction, and recovery
of original-input output arrays. It still requires fresh compilation.

NativeSoftBodyReplayProjection.same compares the actual opened entries
and final physical book of the replaying executor with the configured
reference agenda. NativeAssignedReplaySolve reads the replaying executor
itself and uses that equality to connect its output checker. Its limited
replay ledger counts delivered, still-queued, posted and inspected items;
it is not the complete running-time bound. The surviving same-root guard,
all callback work, and the configuration matching the calibrated inventory
remain part of the final composition obligation.

The ordinary candidates follow tight wires and light-edge paths using real
retiring sample positions, global-distance transport and mailbox histories.
The actual mailbox trace locates acceptance between the producing callback
and a specified receiver. The remaining cold-start blocker contradiction
and exact DueAnswers induction are still open. Six concrete compiler fixes
from revision 95a18 are included; its lifetime closure passed again.

The actual expanded packet tape agrees with the original callback tape
inside each front/rear packet. Zero-height old-leaf packets have zero
repeat-callback cost. Positive packets are grouped by their source hosts,
with explicit per-host entries and traversal prices. Zone receipts identify
actual normalized physical forks and give an injective assignment into the
already measured atom catalogue. The remaining bridge and cross-host
aggregation must remove the explicit exterior residuals.

The mounted 95a18 build now checks Scopes, Short, Rear, Terminals,
PassivePrice, AliasMotion, ExteriorMotion, Service, Observations and
LowClocks. It failed at PassivePayments, GateReceipts and the logical
numbered-choice bridge. This batch repairs the explicit adjusted-price
equality, retained routing parameters and typed original-row construction;
it also splits the geometry closure from full propagation for focused
compiler feedback. None of these repairs is claimed verified before CI.

Remaining sections: §6.2, §7.1, §7.6, §8, §§9.2–9.4, and §10. The proof
of one complete implemented execution with O(m + n log^(4) n) cost is
still outstanding.

The subsequent `c1d3108` mounted-propagation job also compiled `NativeAssignedMountedActiveObserver`, `NativeAssignedMountedSharedScope`, `NativeAssignedMountedActiveShort`, and `NativeAssignedMountedProxyCharge`. It failed at the same three prerequisites repaired in this checkpoint; this is not a successful full-chain check.

## Constructed routes, original-ticket handoff, and measured root obligations

This checkpoint registers 49 further candidate roots. NativeAssignedAlgorithm
constructs the physical quote family from the input's certificate/MST caches
and one shared prefix-sheet stock, then runs NativeSoftBodyHomeAgenda itself.
Its proposed output theorem reads that execution's physical book; the
opened-entry and book projection connects it to the configured propagation
proof. The entry point takes the input edge vector, source, numeric limit,
and real comparison procedure, without a supplied route family. Original
edge identity, exact finite labels, unreachable labels and parent walks are
stated for these output arrays. Compilation of the complete chain is still
required.

The home agenda combines the actual ticket date slabs, retained original
prices, native donor callbacks, transaction journals, and the ordered root
activation pass. Its seed ledger bounds two dated notifications per
registered ticket and the root-slot reads. Current-root body-row scans,
journal reads, dense per-body template cells and donor work remain explicit
cost obligations; this limited ledger is not the global running-time bound.

The generic prepared mixed-route compiler now exposes normalization and
70 times the actual registered leaf population plus 48 times its weighted
adjacent gaps as a candidate recursive-credit bound. The probe journal uses
each entered job's actual incoming book. Its failed-probe count belongs to
the corresponding standard kernel invocation; equality of projected final
states alone does not identify it with the fused evaluator's auxiliary
operation count. A measured sweep/frame execution bridge is still being
implemented. The mounted population bound concerns the actual configured
jobs, while the separately developed calibrated packet costs still require
a justified connection to the chosen physical family.

Actual atom-packet claims are now summed into their catalogue bound with
the genuine exterior and bridge residuals retained. Ordinary cold-range
candidates track earlier retiring samples and persistent opened bits to
exclude stale cheaper keys. The large-shell candidates install actual
recursive roots and share the physical mailbox, with outgoing receipt
counts derived from real input arcs. DueAnswers, small-child execution,
the complete large-shell driver, and their asymptotic cost remain open.

The a6bc8b5 check compiled PassivePayments and GateReceipts after the
previous repairs. Its geometry closure exposed a dependent cached-coordinate
rewrite; the new proof reuses the already compiled generic issued_tick
lemma. The remaining numbered-choice errors concern conversion of a
registered original row and a host wake; this checkpoint uses the common
native forest expression and rewrites the witnesses before conversion.
Growing-calendar, growing-root and placement compiler repairs are also
included. These new repairs are candidates until fresh CI verifies them.

Remaining sections: §6.2, §7.1, §7.6, §8, §§9.2–9.4, and §10. No complete
same-execution O(m + n log^(4) n) theorem is claimed.

The same a6bc8 retirement job compiled RetirementOrder and then exposed retained-call and tight-read elaboration errors plus a SeenSamples definitional-equality timeout. This checkpoint also includes the three source repairs, factoring the latter coverage argument over an arbitrary packet before instantiating the concrete runtime.

## Measured execution and mounted anchor purchases

This checkpoint registers 2301 source roots. All source changes in this
checkpoint remain compilation candidates until its own CI finishes.

The input-facing algorithm now purchases from the actual mounted discovery
inventory and from the three-anchor prefixes on those same registered trees.
It builds the expanded and final callback sheets through two global integer
pair joins. The proposed work bounds count both complete handle-key domains,
all duplicated requests, and the extra prefix offers: at most 67,149,952
operations per quotient vertex in the stated join model, and at most
3,527,296 offers per quotient vertex. These counters do not yet include the
complete preprocessing and path-construction costs.

The measured warm evaluator returns a failed-probe count from its own fused
frame accumulators and recursive children. The home agenda retains that
count with each entered root's incoming physical book. Its new journal
identity connects the actual final carry.failed to these same invocations.
NativeAssignedAlgorithmWork transports that identity through the opened
archive and bounds actual failed probes by 23,269,120 times the original
vertex count plus 48 times the actual mounted expanded-path bill. The
weighted bill is still an explicit residual. Equality of final output
states alone is not used to infer equality of costs.

NativePreparedQuotedPopulation counts callbacks in the actual configured
opened list; NativeAssignedAlgorithmCounts specializes uniqueness, at most
512 callbacks per original vertex, fewer than 512 times blockSize callbacks
per body, at most 448 tickets per quotient vertex, and at most 1,556 root
slots per quotient vertex. The existing seed ledger then charges at most
896 notifications and 1,556 root reads per original vertex. Dense body
initialization, current-root row and journal reads, retained-price donor
operations, and the actual child-heavy-spine execution are not included in
these partial bounds.

The ordinary chain adds contemporaneous cold-query leases, strictly shorter
obstructions, persistent opened-bit induction, and a candidate actual due
admission from the true retirement window. DueAnswers and the final ordinary
correctness instance remain open. The light-address directory candidate records the actual ticket path and
bounds its number of light crossings. The agent's independent queue draft
remains on its checkpoint branch while the same mechanism is being wired
into GrowingDelivery itself.

Fresh focused jobs isolate measured sweeps and light addresses, and extend
configured population, mounted costs, due admissions and the input-facing
algorithm checks. The GraftChoice repair removes the redundant rfl after
the converted original-row equality has already closed the goal. The
remaining included source repairs respond to the 66373ff compiler logs.

Remaining sections: §6.2, §7.1, §7.6, §8, §§9.2–9.4, and §10. No complete
same-execution O(m + n log^(4) n) theorem is claimed.

## Production child queues and same-configuration resources

This checkpoint registers 2323 source roots. Its added proofs and
execution changes are candidates until the new CI verifies them.

The growing donor now checks the actual ready/owner word before releasing
a priced ticket. Native child queues preserve that price and the real next
separator; the current transaction and root-end handoff consume these
queues through GrowingDelivery, GrowingAt, HomeNative, HomeDriver and
HomeArchive. A local potential charges successful queue writes to consumed
native light edges. The current-root fallback guard and the remaining
hierarchical successor-heap costs have not been eliminated or globally
bounded. Dense per-body initialization also remains an explicit cost.

The two mounted anchor joins share a cached physical-site reader. Handles
at the same original site use a zero-edge original-graph walk and pay exactly
their vertical displacement. This makes same-site, same-phase aliases cost
zero. The numerical candidate counts both joins, endpoint reads and the
site-table range: at most 69,144,449 per quotient vertex in this stated
model. It does not include the remaining complete preprocessing charges.
MountedOrigins and MountedPacketRates refer to the actual installed source
leaves and their certificate subtrees. MountedBridgeSources separates zero
same-source/same-phase occurrences from the remaining genuine source and
bridge charges; summing the latter without repeated subtree payments is
still open.

The actual configured body bank has fewer than 448 times blockSize tickets
per body, and its handled-heap bit length plus one is at most 11 times the
fourfold logarithmic parameter of the original input. Its shared position
rows total at most 448 times the quotient vertex count. The same mounted
promoted forest has at most 664,832 times that count in blueprint nodes or
padded leaf slots and 1,329,664 times that count in Euler entries. These are
counts of the actual selected arrays, not bounds borrowed from an unrelated
calibrated forest.

The input-facing run's own counters bound root activation checks by 1,556n
and its chronological callback clock by 512n. Archive-prefix inspections
and writes are charged to the actual emitted offer count, which remains
explicit: activation plus serial tests plus writes is at most 3,112n plus
twice that count. The global emission bound is not assumed.

Ordinary due-publication candidates now connect actual successful queries,
warm opening prices and a due mailbox item to the produced callback record.
Earlier consumed mail and its warm continuation remain to be closed. The
large-shell resident directory keeps each real child checkpoint and shares
one physical mailbox across arbitrary parent-ticket interleavings; its
actual exported-deposit count is bounded by 32m+16n. The real parent ticket
schedule, small-child base execution and complete large-shell operation
bound remain open.

Source repairs address the fe6513 compilation reports for the measured
map/bind law, batch quote conversion, anchor rows and expanded packets,
retirement/cold leases and dependent callback execution, growing support,
owner chronology and the ordered home loop. The latter is factored through
a small List.rec step to avoid its previous kernel recursion failure.

Remaining sections: §6.2, §7.1, §7.6, §8, §§9.2–9.4, and §10. No complete
same-execution O(m + n log^(4) n) theorem is claimed.

The completed fe6513 mounted-propagation log compiled GraftChoice (360s),
GraftLowClocks and GraftSoftFloors. It then reported reduction timeouts in
GraftEmitter.registered and GraftActiveCharge.working, plus an ill-typed
lane reconstruction rewrite. This checkpoint factors registration and
active charging over an arbitrary prepared forest, then instantiates the
same statements at the input-generated forest. The lane proof uses typed
equality composition. The full-run CalendarCells elaboration repair is
also included. These additional fixes still require fresh compilation.
