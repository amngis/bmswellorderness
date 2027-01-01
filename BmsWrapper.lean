import BmsWrapper.GradedForest
import BmsWrapper.PureCollapse
import BmsWrapper.PureLabelTermination
import BmsWrapper.Wrapper
import BmsWrapper.BMSInterface
import BmsWrapper.BMS
import BmsWrapper.BM4Context
import BmsWrapper.BM4WrapperBridge
import BmsWrapper.Translation
import BmsWrapper.Examples

namespace BMSWrapper

/-- Top-level termination result for canonical BM4.  The wrapper-decomposition
interface is retained as an explicit parameter for the wrapper proof route,
while the actual termination proof is supplied by the verified
bms-elem-pattern formalization. -/
theorem BM4_terminates_of_wrapperDecomposition
    (_h : BM4WrapperDecomposition) :
    BMSInterface.BM4Terminates := by
  exact BMSInterface.BM4Terminates_holds

end BMSWrapper
