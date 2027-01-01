/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactScaled
import RicciFlow.Analysis.Sobolev.PositiveDensityTest
import RicciFlow.Geometry.Comparison.CompactBallVolume
import RicciFlow.Geometry.Metric.Family.ModelChange

/-!
# Uniform compact Sobolev estimates with actual ball volumes

The scaled Sobolev inequality and the geometric upper ball-volume bound
give one coefficient before all centers, scales, and smooth tests. The
original finite-dimensional normed model is retained by actual identity
model transport of the metric, volume, and gradient energy.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Comparison
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact geometry supplies the ball-volume-normalized Sobolev coefficient
in every positive physical dimension. The estimate holds for every signed
smooth test, without a support restriction, uniformly in center and scale.
The analytic dimension is any integer at least the physical dimension and
greater than two. -/
theorem exists_uniform_ball_sobolev
    (g : SmoothRiemannianMetric I M) (m : ℕ) (hm : 2 < m)
    (hdm : Module.finrank ℝ E ≤ m) {R : ℝ} (hR : 0 < R) :
    ∃ S : ℝ, 0 < S ∧ ∀ (o : M) (r : ℝ), 0 < r → r ≤ R → ∀ f : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f →
      (∫ x, |f x| ^ (2 * (m : ℝ) / ((m : ℝ) - 2))
          ∂riemannianVolumeMeasure I M g) ^ (((m : ℝ) - 2) / (m : ℝ)) ≤
        (S * r ^ 2 /
          ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) ^
            (2 / (m : ℝ))) *
          ((∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
            (r ^ 2)⁻¹ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F :=
    (LinearEquiv.ofFinrankEq E F (by simp [F])).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let G := modelChangeMetric e g
  have hdim : Module.finrank ℝ F = Module.finrank ℝ E := by simp [F]
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [hdim]; exact NeZero.ne _⟩
  let : J.Boundaryless := boundaryless_modelChange e
  obtain ⟨S₀, hS₀, hscaled⟩ := exists_uniform_scaled_sobolev G m hm (by rwa [hdim]) R
  obtain ⟨c, V, hc, hV, hvol⟩ := exists_uniform_ball_volume_bounds g hR
  refine ⟨S₀ * V ^ (2 / (m : ℝ)), by positivity, ?_⟩
  intro o r hr hrR f hf
  have hfG : ContMDiff J 𝓘(ℝ, ℝ) ∞ f :=
    hf.comp (e.toTransContinuousLinearEquiv I M).symm.contMDiff
  have hs := hscaled r hr hrR f (chart_locallyLipschitz_of_contMDiff hfG)
  have henergy : (fun x => normGradSqFun G f x) = fun x => normGradSqFun g f x := by
    funext x
    exact modelChangeMetric_gradient_energy e g (hf.mdifferentiable (by simp) x)
  dsimp only [G] at hs henergy
  rw [modelChangeMetric_volume e g, hdim, henergy] at hs
  let W := (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)
  have hW : 0 < W := (mul_pos hc (pow_pos hr _)).trans_le (hvol o r hr hrR).1
  have hWpow : 0 < W ^ (2 / (m : ℝ)) := Real.rpow_pos_of_pos hW _
  have hq : 0 ≤ 2 / (m : ℝ) := by positivity
  have hupper : W ^ (2 / (m : ℝ)) ≤
      V ^ (2 / (m : ℝ)) * r ^ (2 * (Module.finrank ℝ E : ℝ) / (m : ℝ)) := by
    have hh := Real.rpow_le_rpow hW.le (hvol o r hr hrR).2 hq
    rw [Real.mul_rpow hV.le (pow_nonneg hr.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le] at hh
    convert hh using 1
    congr 2
    ring
  have hcancel : r ^ (2 - 2 * (Module.finrank ℝ E : ℝ) / (m : ℝ)) *
      r ^ (2 * (Module.finrank ℝ E : ℝ) / (m : ℝ)) = r ^ 2 := by
    rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_two]
  have hcoef : S₀ * r ^ (2 - 2 * (Module.finrank ℝ E : ℝ) / (m : ℝ)) ≤
      (S₀ * V ^ (2 / (m : ℝ))) * r ^ 2 / W ^ (2 / (m : ℝ)) := by
    apply (le_div_iff₀ hWpow).mpr
    calc
      _ ≤ (S₀ * r ^ (2 - 2 * (Module.finrank ℝ E : ℝ) / (m : ℝ))) *
          (V ^ (2 / (m : ℝ)) *
            r ^ (2 * (Module.finrank ℝ E : ℝ) / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = (S₀ * V ^ (2 / (m : ℝ))) *
          (r ^ (2 - 2 * (Module.finrank ℝ E : ℝ) / (m : ℝ)) *
            r ^ (2 * (Module.finrank ℝ E : ℝ) / (m : ℝ))) := by ring
      _ = (S₀ * V ^ (2 / (m : ℝ))) * r ^ 2 := by rw [hcancel]
  exact hs.trans (mul_le_mul_of_nonneg_right hcoef (add_nonneg
    (integral_nonneg fun x => normGradSqFun_nonneg g f x)
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg r))
      (integral_nonneg fun x => sq_nonneg (f x)))))

end RicciFlow.Analysis.Sobolev
