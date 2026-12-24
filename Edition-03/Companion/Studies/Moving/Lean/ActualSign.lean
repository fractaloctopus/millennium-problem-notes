import Exterior
import NavierStokes.CorrectionInitialization
open NavierStokes NavierStokes.CorrectionInitialization
namespace WardShell

theorem actualSign : 0 < BaseExterior.nominalHeatNormalization ActualPrimary.nominal :=
  sourcePositive ActualPrimary.nominal

end WardShell
