import SelectedBalance
import Neighborhood
import Motion
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization Filter
open scoped Topology
namespace WardShell

theorem selectedTransport :
    ∃ a : ℕ → ℕ, ∃ f : VelocityField,
      let u := R3CompactCandidate.velocity (LocalScheduleWitness.potentialSum a)
        (LocalScheduleWitness.directSum a)
      let p := R3CompactCandidate.pressure (LocalScheduleWitness.pressureSum a)
      let C := BaseExterior.nominalHeatNormalization ActualPrimary.nominal
      NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f SpatialLocalization.supportCylinder ∧
      LocalPaper.Properties ActualPrimary.h (LocalPaperDomain.qstar a) LocalPaperDomain.innerEdge
        LocalPaperDomain.outerEdge C (LocalPotentialRebundle.potential a)
        (LocalPotentialRebundle.direct a) (LocalAngularGrowth.selectedRawVelocity a)
        (LocalPotentialRebundle.pressure a) ∧
      0 < C ∧ Tendsto (fun t => Real.sqrt t * enstrophy (vortSq (pullOA u t))) (𝓝[>] (0:ℝ)) atTop ∧
      ∀ a₀ b : ℝ, 0 < a₀ → a₀ < b → 4*LocalPaperDomain.outerEdge < a₀^2 →
        ∀ᶠ t in 𝓝[>] (0:ℝ),
          let B := 2^((1:ℝ)/2+ActualPrimary.h)*C
          let M := actualMass (pullOA u) ActualPrimary.h a₀ b t t
          let I := interiorRate B ActualPrimary.h a₀ b t
          let W := wallRate B ActualPrimary.h a₀ b t
          (0 < M ∧ 0 < I + W ∧ I + W = (1/2+3*ActualPrimary.h)*M/t ∧
           HasDerivAt (fun v => actualMass (pullOA u) ActualPrimary.h a₀ b (1-v) t) I (1-t) ∧
           HasDerivAt (fun v => actualMass (pullOA u) ActualPrimary.h a₀ b t (1-v)) W (1-t) ∧
           HasDerivAt (fun v => actualMass (pullOA u) ActualPrimary.h a₀ b (1-v) (1-v)) (I+W) (1-t)) ∧
          ∀ x : Point3, closedShell ActualPrimary.h t a₀ b x →
          DifferentiableAt ℝ (pullOA u t) x ∧
          fderiv ℝ (pullOA u t) x (curl3 (pullOA u t) x) = 0 ∧
          stretchingDensity (pullOA u t) x = 0 ∧
          let w := axialField (pullOA u t) x
          let L := lap3 (axialField (pullOA u t)) x
          w < 0 ∧ L < 0 ∧
          HasDerivAt (fun v => axialField (pullOA u (1-v)) x) L (1-t) ∧
          HasDerivAt (fun v => vortSq (pullOA u (1-v)) x) (2*w*L) (1-t) ∧
          0 < 2*w*L ∧
          let E := lap3 (fun y => vortSq (pullOA u t) y / 2) x
          let D := dissipation (pullOA u t) x
          0 ≤ D ∧ D < E ∧ E - D = w*L ∧
          HasDerivAt (fun v => vortSq (pullOA u (1-v)) x / 2) (E-D) (1-t) := by
  obtain ⟨a, f, hc, data, sign, growth, prev⟩ := selectedBalance
  refine ⟨a, f, hc, data, sign, growth, ?_⟩
  intro r b hr hb far
  have loc : agreeOA (R3CompactCandidate.velocity (LocalScheduleWitness.potentialSum a)
      (LocalScheduleWitness.directSum a)) (LocalAngularGrowth.selectedRawVelocity a) := by
    refine ⟨SpatialLocalization.plateau, SpatialLocalization.isOpen_plateau,
      SpatialLocalization.zero_mem_plateau, ?_⟩
    intro t ht x hx
    exact LocalAngularGrowth.localized_eq_raw ht.1 hx
  have ext : exteriorOA ActualPrimary.h (LocalPaperDomain.qstar a)
      LocalPaperDomain.outerEdge (BaseExterior.nominalHeatNormalization ActualPrimary.nominal)
      (LocalPotentialRebundle.potential a) (LocalPotentialRebundle.direct a) := by
    intro w ht hq hx _
    exact ⟨(data.exterior w ht hq hx).1, (data.exterior_radial_form ht hq hx).2.1⟩
  have late := massNear _ _ _ _ _ _ _ _ r b data.exponent_small.1 data.exponent_small.2
    (data.edges_ordered.1.trans data.edges_ordered.2) data.scale_positive hr hb far
    data.decomposition ext loc
  filter_upwards [late,prev r b hr hb far,self_mem_nhdsWithin] with t near old ht
  change 0 < t at ht
  have pos : 0 < 2^((1:ℝ)/2+ActualPrimary.h) *
      BaseExterior.nominalHeatNormalization ActualPrimary.nominal := by positivity
  exact ⟨transport _ _ _ _ _ _ pos data.exponent_small.1 hr hb ht near,old⟩
end WardShell
