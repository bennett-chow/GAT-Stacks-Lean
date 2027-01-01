/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Conformal.Scalar
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Critical
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross

/-! # Completeness before mass rigidity and scalar equality afterwards -/

open Set Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator

noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "δ" => DifferentialGeometry.euclideanMetric (E := Euc 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The positive lower bound for the shifted conformal multiplier preserves completeness. -/
theorem NormalizedSmoothSoliton.complete_conformal_shift (hs : NormalizedSmoothSoliton g f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hmono : MonotoneOn φ (Ici 0)) {c : ℝ} (hc : 0 ≤ c) :
    RiemannianMetricComplete (conformalMetricOfContDiff g (fun y => φ (f y + c))
      ((hφ.comp (contDiff_id.add contDiff_const)).contMDiff.comp f.contMDiff)) := by
  apply hs.2.2.1.of_lower (Real.exp_pos (2 * φ c))
  intro p v
  rw [conformalMetricOfContDiff_inner]
  apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g p v)
  have hp := hs.2.2.2.2.2.1 p
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (hmono hc (add_nonneg hp hc) (le_add_of_nonneg_left hp)) (by norm_num))

/-- The global flat isometry obtained from mass rigidity forces both exact scalar equality
and vanishing phase by evaluation at a zero of the potential. -/
theorem NormalizedSmoothSoliton.phase_zero_of_euclidean_pullback
    (hs : NormalizedSmoothSoliton g f) {φ B : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hB0 : B 0 = 1) (hB' : HasDerivAt B (-(1 / 2 : ℝ)) 0) (hB : ∀ z > 0, B z < 1)
    (hflat : ∀ z, 0 ≤ z → 6 * (1 - B z) * (deriv (deriv φ) z + deriv φ z ^ 2) =
      B z * (1 - 6 * deriv φ z)) {c : ℝ} (hc : 0 ≤ c) (E : M ≃ₘ⟮I₄, I₄⟯ Euc 4)
    (hE : Diffeomorph.pullbackMetricCross δ E =
      conformalMetricOfContDiff g (fun p => φ (f p + c))
        ((hφ.comp (contDiff_id.add contDiff_const)).contMDiff.comp f.contMDiff)) :
    c = 0 ∧ ∀ p, metricScalarAt g p = B (f p) := by
  have hscalar (p : M) : metricScalarAt g p = B (f p + c) := by
    have hzero := CheegerGromovCompactness.metricScalar_cross δ E p
    rw [hE, hs.scalar_conformal_shift_eq hφ hflat hc, euclideanMetric_scalarCurvature] at hzero
    have hd : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
    have hdd : ContDiff ℝ ∞ (deriv (deriv φ)) := hd.deriv'
    have hA := conformal_coefficient_pos hB0 hB' hB (hd.differentiable (by simp))
      (hdd.differentiable (by simp) 0) hflat (add_nonneg (hs.2.2.2.2.2.1 p) hc)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
      (mul_pos (Real.exp_pos _) hA).ne')
  have hphase : c = 0 := by
    by_contra hne
    obtain ⟨p, hp⟩ := hs.2.2.2.2.2.2.1
    have hm : IsLocalMin (f : M → ℝ) p :=
      Filter.Eventually.of_forall fun y => show f p ≤ f y from hp ▸ hs.2.2.2.2.2.1 y
    have hcrit := gradFun_eq_zero_of_mfderiv_eq_zero g f (mfderiv_eq_zero_at_spatial_min hm
      (f.contMDiff.mdifferentiable (by simp) p))
    have he := hscalar p
    rw [BryantComparison.scalar_eq_one_of_critical hs p hcrit, hp, zero_add] at he
    exact (hB c (lt_of_le_of_ne hc (Ne.symm hne))).ne he.symm
  exact ⟨hphase, fun p => by simpa [hphase] using hscalar p⟩

end BryantBlueprint
