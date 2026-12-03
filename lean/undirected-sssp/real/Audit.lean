import HandledPrimCost
import AffordablePlacement
import HostReference
import NativeDelays
import NativeCalendarCoverage
import NativeArchiveIndex
import NativeRoleRetirement
import NativeRoleReady
import NativeHostWake
import HeapDeleteCost
import HandledPrimMST
import HeapReadiness
import HeapOfferReadiness
import HeapDegreeHistory
import HandledPrimInvariant
import HandledPrimPass
import NativeRootReceipts
import NativeSelectedPaths
import ScaleStarts
import BodyRootVolume
import HandledPrimGrowth
import NativeRootForest
import HandledPrim
import NativeRoles
import NativeRolePrices
import BarrierOrder
import IndexedGroupingGrowth
import HardHosts
import HeapConsolidation
import HeapDeleteMin
import NativeReference
import NativeRootExact
import IndexedNativeCalendar
import BodyEnvelopes
import MemoryBands
import NativeQuotient
import NativeBodies
import HardeningPipeline
import HandledHeap
import BusinessIndex
import NativeRootLayout
import HardMarks
import HardBudgets
import GroupingTags
import DonorDedup
import NativePhysicalCalendar
import IndexedGroupingFinish
import RecordedCalendar
import GlobalIncidences
import GroupingFIFO
import NativeHardening
import EndToEndOutput
import OriginalRows
import NativeGrouping
import TightTreeRecovery
import ExecutableFrontend
import ExecutableEnvelopes
import ExecutionBridge
import BodyAssembly
import GlobalCost
import OriginalLocal
import OriginalMarks
import SpanningForest
import EnteredRoles
import DirectReceipts
import ForestCuts
import OwnerForest
import RootCertificate
import OwnerPrim
import IndexedLCA
import ReadyItems
import AutomaticMarkedMST
import PostorderMarks
import EulerLCA
import NativePrices
import EulerAncestors
import EulerTree
import RMQSize
import ArchiveRoot
import RegisteredReceivers
import GraphActivation
import LocalWords
import LocalAdmission
import EulerRMQ
import SignBlocks
import RankedUnionFind
import RangeMin
import FailureDensity
import RoleBaselines
import NativeGrid
import LocalPlacement
import LocalCopies
import FailureSchedule
import DictionaryStretch
import MarkedMST
import SupportVolume
import GraphForest
import ExteriorWrites
import DistortedRadial
import LocalArms
import CoarseDictionary
import MSTCutReplacement
import MSTTreeBuilder
import MatchingProgram
import BandSites
import ClosedPhysicalRoot
import NativeAlignment
import DictionaryRun
import DictionaryProbe
import ReceiptBank
import ProbeTrace
import BandWindows
import SparseActivation
import MailboxCursor
import SparseBands
import WindowExhaustion
import TrimmedMetric
import PermanentBands
import PhysicalBusiness
import TruncatedPrim
import BoxVolume
import MarkVolumes
import BatchSupport
import ForestExecution
import SupportNames
import TransferAccounting
import ScalarExecution
import ShadowCompiler
import MarkArms
import MarkOctaves
import GateSweep
import NativeSchedule
import NearCalendar
import CalendarIndex
import ShadowCycles
import MatchingSlots
import PhysicalSpanner
import GraphMarks
import NearGraph
import BandOracle
import ScaleCover
import NearestMarks
import MetricPadding
import MetricBalls
import ThresholdComponents
import BandContraction
import ProxyCalendar
import TreeUpper
import HeapTail
import OriginalSSSP
import CertifiedLabels
import RealWeights
import Envelopes
import Bottleneck
import MarkTree
import PhysicalPrices
import Kruskal
import MultiGrid
import PathBound
import RadialPaths
import OrderedCuts
import RealGroupingGuard
import MatchingBatches
import DictionaryFailures
import DyadicTable
import BallSpanner
import PaddedBalls
import DistanceEstimate
import FiniteMetric
import Discovery
import SSSP
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

/-- Check all declarations in the two public namespaces, including algorithm
definitions. The whitelist is the ordinary logical basis of the Lean libraries. -/
elab "#auditSSSP" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if ((`UndirectedSSSP).isPrefixOf name || (`SSSP).isPrefixOf name) &&
        (name.toString.splitOn ".").all (fun segment => !segment.startsWith "_") then
      let ax ← collectAxioms name
      for a in ax do
        unless #[`propext, `Quot.sound, `Classical.choice].contains a do
          throwError "Unapproved axiom {a} in {name}"
      count := count + 1
  logInfo m!"Checked {count} public constants and their transitive dependencies."

#auditSSSP
