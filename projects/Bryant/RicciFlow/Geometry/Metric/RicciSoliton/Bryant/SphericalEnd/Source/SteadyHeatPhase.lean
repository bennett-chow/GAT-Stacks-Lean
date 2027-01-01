/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyScalarCorrection

/-! # Oscillatory almost caloric phases of the steady potential -/
noncomputable section
open Set Filter MeasureTheory Manifold Topology
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)

omit [T3Space M] [SigmaCompactSpace M] in
/-- A real projection of a complex oscillatory heat mode. The offset allows
arbitrary directions in the complex plane. -/
def steadyHeatPhase (f : C^∞⟮I₄, M; ℝ⟯) (E a d t : ℝ) : C^∞⟮I₄, M; ℝ⟯ :=
  let h := fun r : ℝ => Real.cos (a*r + (d+a*E*t))
  let v : C^∞⟮I₄, M; ℝ⟯ := ⟨h ∘ f,(Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).add
    contDiff_const)).contMDiff.comp f.contMDiff⟩
  (Real.exp (-(a^2)*E*t)) • v

omit [T3Space M] [SigmaCompactSpace M] [IsManifold I₄ ∞ M] in
theorem steadyHeatPhase_apply (E a d t : ℝ) (x : M) :
    steadyHeatPhase f E a d t x = Real.exp (-(a^2)*E*t) * Real.cos (a*f x+(d+a*E*t)) := rfl

omit [SigmaCompactSpace M] in
/-- The true spatial drift of the phase differs from the Gaussian model
by exactly a scalar-curvature multiple of that phase. -/
theorem weighted_steadyHeatPhase {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E)
    (hs : gradientRicciSoliton g (-f) 0) (a d t : ℝ) (x : M) :
    weightedLaplacian g (-f) (steadyHeatPhase f E a d t) x =
      Real.exp (-(a^2)*E*t) * (-(a*E)*Real.sin (a*f x+(d+a*E*t)) -
        a^2 * (E-metricScalarAt g x) * Real.cos (a*f x+(d+a*E*t))) := by
  let h := fun r : ℝ => Real.cos (a*r + (d+a*E*t))
  have hd (r : ℝ) : HasDerivAt h (-a * Real.sin (a*r+(d+a*E*t))) r := by
    have hm := ((((hasDerivAt_id r).const_mul a).add_const (d+a*E*t)).cos)
    convert hm using 1 <;> first | rfl | dsimp; ring
  have he : deriv h = fun r => -a * Real.sin (a*r+(d+a*E*t)) := funext fun r => (hd r).deriv
  have hdd (r : ℝ) : deriv (deriv h) r = -(a^2) * Real.cos (a*r+(d+a*E*t)) := by
    rw [he]
    have hh := (((((hasDerivAt_id r).const_mul a).add_const (d+a*E*t)).sin).const_mul (-a)).deriv
    convert hh using 1 <;> first | rfl | dsimp; ring
  have hsm : ContDiff ℝ ∞ h := Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).add
    contDiff_const)
  let v : C^∞⟮I₄, M; ℝ⟯ := ⟨h ∘ f,hsm.contMDiff.comp f.contMDiff⟩
  change weightedLaplacian g (-f) (Real.exp (-(a^2)*E*t) • v) x = _
  rw [weightedLaplacian_const_smul]
  change _ * weightedLaplacian g (-f) ⟨h ∘ f,_⟩ x = _
  rw [weightedLaplacian_scalar_comp g (-f) f hsm x,hdd,(hd _).deriv,
    weightedLaplacian_outward_eq_energy,hE]
  · have h' := hE x
    change metricScalarAt g x + normGradSqFun g f x = E at h'
    rw [show normGradSqFun g f x = E - metricScalarAt g x by linarith]
    ring
  · exact hs

omit [T3Space M] [SigmaCompactSpace M] [IsManifold I₄ ∞ M] in
theorem hasDerivAt_steadyHeatPhase (E a d t : ℝ) (x : M) :
    HasDerivAt (fun s => steadyHeatPhase f E a d s x)
      (Real.exp (-(a^2)*E*t) * (-(a*E)*Real.sin (a*f x+(d+a*E*t)) -
        a^2 * E * Real.cos (a*f x+(d+a*E*t)))) t := by
  have h1 := (((hasDerivAt_id t).const_mul (-(a^2)*E)).exp)
  have h2 := ((((hasDerivAt_id t).const_mul (a*E)).const_add d).const_add (a*f x)).cos
  convert h1.mul h2 using 1 <;> first | rfl | dsimp; ring

end BryantBlueprint.SphericalEnd
