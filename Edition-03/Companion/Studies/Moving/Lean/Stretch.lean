import Shell
open Filter
open scoped Topology
namespace WardShell

noncomputable def stretchingDensity (U : Field3) (p : Point3) : ℝ :=
  let w := curl3 U p
  let v := fderiv ℝ U p w
  w.1.1*v.1.1 + w.1.2*v.1.2 + w.2*v.2

theorem swirlNoStretch (U : Field3) (p : Point3) (g : ℝ → ℝ)
    (d : DifferentiableAt ℝ U p) (e : U =ᶠ[𝓝 p] swirl3 g) :
    fderiv ℝ U p (curl3 U p) = 0 ∧ stretchingDensity U p = 0 := by
  let L := fun s : ℝ => p + s • curl3 U p
  have base : p = L 0 := by simp [L]
  have dl : HasDerivAt L (curl3 U p) 0 := by
    simpa [L] using (((hasDerivAt_id' (0:ℝ)).smul_const (curl3 U p)).const_add p)
  have near : Tendsto L (𝓝 0) (𝓝 p) := by
    simpa only [← base] using dl.continuousAt.tendsto
  have eq : (U ∘ L) =ᶠ[𝓝 (0:ℝ)] (fun _ => swirl3 g p) := by
    filter_upwards [e.comp_tendsto near] with s hs
    exact hs.trans (by simp [L, (curlLocal U _ p e).trans (swirlCurl g p), swirl3])
  have dz := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 dl base
  have z : fderiv ℝ U p (curl3 U p) = 0 :=
    dz.unique ((hasDerivAt_const (0:ℝ) (swirl3 g p)).congr_of_eventuallyEq eq)
  exact ⟨z, by simp [stretchingDensity,z]⟩
end WardShell
