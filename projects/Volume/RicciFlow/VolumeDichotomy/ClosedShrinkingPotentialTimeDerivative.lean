/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Transport of the normalized potential of a conjugate heat density -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The normalized log density satisfies the soliton transport equation at a
slice where the traced shrinking equation holds. The terminal time is arbitrary. -/
theorem closedTangent_potential_transport_of_conjugate_trace
    (g : SmoothRiemannianMetric I M) (n : ℕ) (u : ℝ → M → ℝ) {t T : ℝ} (ht : t < T)
    (smooth : ContMDiff I 𝓘(ℝ) ∞ (u t)) (positive : ∀ y, 0 < u t y) (x : M)
    (pde : HasDerivAt (fun r => u r x) (-(laplacian (LeviCivita g) g (u t) x -
      metricScalarAt g x * u t x)) t) :
    let f (r : ℝ) (y : M) := -Real.log (u r y) - (n : ℝ)/2 * Real.log (4*Real.pi*(T-r))
    metricScalarAt g x + laplacian (LeviCivita g) g (f t) x = (n : ℝ) / (2*(T-t)) →
      HasDerivAt (fun r => f r x) (normGradSqFun g (f t) x) t := by
  intro f trace
  have hτ := sub_pos.mpr ht
  have h0 := (positive x).ne'
  let logu (y : M) := Real.log (u t y)
  have sm : ContMDiff I 𝓘(ℝ) ∞ logu := fun y => (Real.contDiffAt_log.mpr
    (positive y).ne').comp_contMDiffAt (f := u t) (smooth y)
  let c := (n : ℝ)/2 * Real.log (4*Real.pi*(T-t))
  have space : f t = fun y => ((-1 : ℝ) • logu) y - c := by funext y; simp [f,logu,c]
  have dl := laplacian_log (LeviCivita g) g (smooth.mdifferentiable (by simp)) positive
    ((gradientFun_contMDiffAt g (smooth x)).mdifferentiableAt (by simp))
  have lg : laplacian (LeviCivita g) g (f t) x = -laplacian (LeviCivita g) g logu x := by
    rw [space,laplacian_sub_const _ _ c (fun y => (sm.mdifferentiable (by simp) y).const_smul (-1)),
      laplacian_const_smul _ _ (-1) (sm.mdifferentiable (by simp))
        ((gradientFun_contMDiffAt g (sm x)).mdifferentiableAt (by simp))]
    ring
  have grad : gradientFun g (f t) x = (-(u t x)⁻¹) • gradientFun g (u t) x := by
    rw [space,gradientFun_sub g ((sm.mdifferentiable (by simp) x).const_smul (-1))
      mdifferentiableAt_const,gradientFun_const,sub_zero,
      gradientFun_const_smul g (-1) (sm.mdifferentiable (by simp) x)]
    change (-1 : ℝ) • gradientFun g (fun y => Real.log (u t y)) x = _
    rw [gradientFun_log g (smooth.mdifferentiable (by simp) x) (positive x),smul_smul,neg_one_mul]
  have norm : normGradSqFun g (f t) x =
      (u t x ^ 2)⁻¹ * g.inner x (gradientFun g (u t) x) (gradientFun g (u t) x) := by
    change g.inner x (gradientFun g (f t) x) (gradientFun g (f t) x) = _
    rw [grad]
    simp only [map_smul,smul_apply,smul_eq_mul]
    ring
  have ageD : HasDerivAt (fun r : ℝ => 4*Real.pi*(T-r)) (-(4*Real.pi)) t := by
    simpa using (((hasDerivAt_id t).const_sub T).const_mul (4*Real.pi))
  have normD := (ageD.log (mul_pos (mul_pos (by norm_num) Real.pi_pos) hτ).ne').const_mul
    ((n : ℝ)/2)
  have time : HasDerivAt (fun r : ℝ => (n : ℝ)/2 * Real.log (4*Real.pi*(T-r)))
      (-((n : ℝ)/(2*(T-t)))) t := normD.congr_deriv (by
    field_simp [hτ.ne',Real.pi_ne_zero])
  apply (((pde.log h0).neg).sub time).congr_deriv
  rw [lg] at trace
  change laplacian (LeviCivita g) g logu x = _ at dl
  rw [dl] at trace
  rw [norm]
  field_simp [h0,hτ.ne',Real.pi_ne_zero] at trace ⊢
  nlinarith only [trace]

end RicciFlow.VolumeDichotomy
