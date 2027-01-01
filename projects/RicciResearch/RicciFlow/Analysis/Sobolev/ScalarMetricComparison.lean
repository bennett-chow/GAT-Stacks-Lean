/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ReferenceMetricEnergy

/-! Comparison of scalar Sobolev norms for two smooth metrics on the same
closed manifold, preserving the represented scalar function and Sobolev order. -/

noncomputable section
open MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace
namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem norm_bound_of_form {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    (B : X →L[ℝ] X →L[ℝ] ℝ) (u : X) (v : Y) (hv : ‖v‖ ^ 2 = B u u) :
    ‖v‖ ≤ (‖B‖ + 1) * ‖u‖ := by
  have hb : ‖v‖ ^ 2 ≤ ‖B‖ * ‖u‖ * ‖u‖ := by
    rw [hv]
    exact (le_abs_self _).trans (B.le_opNorm₂ u u)
  have hc : ‖B‖ ≤ (‖B‖ + 1) ^ 2 := by nlinarith [norm_nonneg B, sq_nonneg ‖B‖]
  have hs := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u‖)
  have hn : 0 ≤ (‖B‖ + 1) * ‖u‖ := by positivity
  nlinarith [norm_nonneg v]

/-- The scalar L2 norm for one metric is bounded by that for another, with
one constant for all smooth scalar functions. -/
theorem exists_norm_smoothScalarToHs_zero_le (q g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : C^∞⟮I, M; ℝ⟯,
      ‖smoothScalarToHs g 0 u‖ ≤ C * ‖smoothScalarToHs q 0 u‖ := by
  let B := scalarH0WeightedForm q (riemannianVolumeDensitySmoothMap q g)
  refine ⟨‖B‖+1, by positivity, fun u => norm_bound_of_form B _ _ ?_⟩
  rw [← real_inner_self_eq_norm_sq, inner_smoothScalarToHs_zero]
  change _ = scalarH0WeightedForm q (riemannianVolumeDensitySmoothMap q g)
    (smoothScalarToHs q 0 u) (smoothScalarToHs q 0 u)
  rw [scalarH0WeightedForm_smooth,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q]
  apply integral_congr_ae
  filter_upwards with x
  change riemannianVolumeDensity q g x * (u x * u x) =
    riemannianVolumeDensity q g x * u x * u x
  ring

/-- The actual scalar H1 norm admits the same order of comparison; no extra
derivative of the function is lost when changing the metric. -/
theorem exists_norm_smoothScalarToHs_one_le (q g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : C^∞⟮I, M; ℝ⟯,
      ‖smoothScalarToHs g 1 u‖ ≤ C * ‖smoothScalarToHs q 1 u‖ := by
  let B := scalarReferenceH1Form q g
  refine ⟨‖B‖+1, by positivity, fun u => norm_bound_of_form B _ _ ?_⟩
  rw [← real_inner_self_eq_norm_sq]
  exact (scalarReferenceH1Form_smooth q g u u).symm

/-- Every nonnegative integer scalar Sobolev order is preserved by a change
of smooth metric. The constant depends on the two metrics and order, not on
the smooth scalar function. Both even and odd orders are covered. -/
theorem exists_norm_smoothScalarToHs_metric_le (q g : SmoothRiemannianMetric I M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : C^∞⟮I, M; ℝ⟯,
      ‖smoothScalarToHs g (k : ℝ) u‖ ≤ C * ‖smoothScalarToHs q (k : ℝ) u‖ := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
    exact exists_norm_smoothScalarToHs_zero_le q g
  | one =>
    rw [show ((1 : ℕ) : ℝ) = 1 by norm_num]
    exact exists_norm_smoothScalarToHs_one_le q g
  | more k hk _ =>
    obtain ⟨C, hC, hc⟩ := hk
    let A : TensorHs q 0 0 ((k+2 : ℕ) : ℝ) →L[ℝ] TensorHs q 0 0 (k : ℝ) :=
      tensorHsInclusion (by exact_mod_cast Nat.le_add_right k 2) - scalarHsReferenceLaplacian q g k
    refine ⟨C * ‖A‖, mul_nonneg hC (norm_nonneg _), fun u => ?_⟩
    let lu : C^∞⟮I, M; ℝ⟯ := ⟨ΔG g u, Δ_g_contMDiff g u⟩
    have hA : A (smoothScalarToHs q ((k+2 : ℕ) : ℝ) u) =
        smoothScalarToHs q (k : ℝ) (u-lu) := by
      rw [sub_apply, tensorHsInclusion_smoothScalarToHs,
        scalarHsReferenceLaplacian_smoothScalarToHs]
      exact ((smoothScalarToHs q (k : ℝ)).map_sub u lu).symm
    have hn : ‖smoothScalarToHs g ((k+2 : ℕ) : ℝ) u‖ =
        ‖smoothScalarToHs g (k : ℝ) (u-lu)‖ := by
      have h := (tensorOneSubLaplacianEquiv g 0 0 (k : ℝ)).norm_map
        (smoothScalarToHs g ((k : ℝ)+2) u)
      rw [tensorOneSubLaplacianEquiv_smoothScalarToHs] at h
      rw [show ((k+2 : ℕ) : ℝ) = (k : ℝ)+2 by push_cast; rfl]
      exact h.symm
    calc
      _ = ‖smoothScalarToHs g (k : ℝ) (u-lu)‖ := hn
      _ ≤ C * ‖smoothScalarToHs q (k : ℝ) (u-lu)‖ := hc _
      _ = C * ‖A (smoothScalarToHs q ((k+2 : ℕ) : ℝ) u)‖ := by rw [hA]
      _ ≤ C * (‖A‖ * ‖smoothScalarToHs q ((k+2 : ℕ) : ℝ) u‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) hC
      _ = _ := by ring

end RicciFlow.Analysis
