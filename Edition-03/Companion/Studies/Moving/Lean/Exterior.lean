import WitnessLink
import NavierStokes.BaseExterior
open NavierStokes
namespace WardShell

theorem sourceIdentity {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F) :
    BaseExterior.nominalHeatNormalization W = nominalC W := by
  rfl

theorem sourcePositive {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F) :
    0 < BaseExterior.nominalHeatNormalization W := by
  rw [sourceIdentity]
  exact witnessPositive W
end WardShell
