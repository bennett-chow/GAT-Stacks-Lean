/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.FixedFlowConjugateCompactness
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesCompactExamples
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# Non-vacuity of fixed-flow parabolic compactness for conjugate heat solutions

The theorems of `FixedFlowConjugateCompactness` applied, with every hypothesis discharged, to the
static flat circle `Bamler.StdParabolic.StaticCircle.staticCircle` (a constant family on a compact
manifold, a smooth Ricci flow by `isRicciFlowOn_staticCircle`) on the times `(0, 1)`, with the
constant sequence of the constant conjugate heat density `w ≡ 1` (`Δ 1 = 0` and `R = 0` in
dimension one; slice mass the finite volume of the circle):

- `staticCircle_exists_conjugate_smooth_limit_of_fixed`: the scout's form
  `exists_conjugate_smooth_limit_of_fixed`; the limit is identified as `v = 1`.
- `staticCircle_tendstoUniformlyOn_of_contMDiffOn`: the weakened-hypothesis form
  `exists_conjugate_smooth_limit_of_contMDiffOn`, with the joint smoothness of the static metric
  from `IsRicciFlowOn.contMDiffOn_of_isOpen`, used for its strengthened conclusion: uniform
  convergence on the compact set `[1/4, 3/4] × S¹`.
-/

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open Bamler.StdParabolic.StaticCircle
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter.FixedFlowConjugateCompactnessExamples

/-- The constant `1` solves the conjugate heat equation of the static flat circle: `Δ 1 = 0` and
the scalar curvature of a one-dimensional metric vanishes. -/
theorem staticCircle_hasDerivAt_one (σ : ℝ) (x : AddCircle (1 : ℝ)) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ))
      (-(laplacian (LeviCivita (staticCircle σ)) (staticCircle σ)
          (fun _ : AddCircle (1 : ℝ) => (1 : ℝ)) x -
        metricScalarAt (staticCircle σ) x * 1)) σ := by
  have h0 : metricScalarAt (staticCircle σ) x = 0 :=
    metricScalarAt_eq_zero_of_finrank_le_one _ (by simp) x
  have h1 : laplacian (LeviCivita (staticCircle σ)) (staticCircle σ)
      (fun _ : AddCircle (1 : ℝ) => (1 : ℝ)) x = 0 :=
    laplacian_const _ _ _ _
  rw [h0, h1]
  simpa using hasDerivAt_const σ (1 : ℝ)

/-- The slice mass of the constant `1` on the static flat circle is its (finite) volume. -/
theorem staticCircle_lintegral_one_le (σ : ℝ) :
    ∫⁻ _, ENNReal.ofReal 1 ∂riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))
        (staticCircle σ) ≤
      ENNReal.ofReal (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))
        AddCircle.flatMetric univ).toReal := by
  have : IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))
      AddCircle.flatMetric) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  change ∫⁻ _, ENNReal.ofReal 1 ∂riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))
    AddCircle.flatMetric ≤ _
  rw [ENNReal.ofReal_one, lintegral_one, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **G3 in the scout's form applies to the static circle**
(`exists_conjugate_smooth_limit_of_fixed` with the constant sequence `w_j ≡ 1` on `(0, 1)`): a
subsequence converges locally uniformly to a smooth limit `v` on `(0, 1) × S¹` solving the
conjugate heat equation, and `v = 1`. -/
theorem staticCircle_exists_conjugate_smooth_limit_of_fixed :
    ∃ (φ : ℕ → ℕ) (v : ℝ → AddCircle (1 : ℝ) → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
        (Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      TendstoLocallyUniformlyOn
        (fun (_ : ℕ) => Function.uncurry fun (_ : ℝ) (_ : AddCircle (1 : ℝ)) => (1 : ℝ))
        (Function.uncurry v) atTop (Ioo (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ σ ∈ Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun σ' => v σ' x)
        (-(laplacian (LeviCivita (staticCircle σ)) (staticCircle σ) (v σ) x -
          metricScalarAt (staticCircle σ) x * v σ x)) σ) ∧
      ∀ σ ∈ Ioo (0 : ℝ) 1, ∀ x, v σ x = 1 := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  obtain ⟨φ, v, hφ, hvs, hvl, hvpde, -⟩ := exists_conjugate_smooth_limit_of_fixed
    (show (0 : ℝ) < 1 by norm_num) (isRicciFlowOn_staticCircle.mono (subset_univ _))
    (fun _ _ _ => (1 : ℝ)) (fun _ => contMDiffOn_const)
    (fun _ σ _ x => staticCircle_hasDerivAt_one σ x) (fun _ _ _ _ => zero_le_one)
    (fun _ σ _ => staticCircle_lintegral_one_le σ)
  exact ⟨φ, v, hφ, hvs, hvl, hvpde, fun σ hσ x =>
    tendsto_nhds_unique (hvl.tendsto_at (a := (σ, x)) ⟨hσ, mem_univ x⟩) tendsto_const_nhds⟩

/-- **G3 with the weakened hypothesis applies to the static circle**
(`exists_conjugate_smooth_limit_of_contMDiffOn`, with the joint smoothness of the static metric
from `IsRicciFlowOn.contMDiffOn_of_isOpen`), and its strengthened conclusion gives uniform
convergence of a subsequence of `w_j ≡ 1` on the compact set `[1/4, 3/4] × S¹`, to `v = 1`. -/
theorem staticCircle_tendstoUniformlyOn_of_contMDiffOn :
    ∃ (φ : ℕ → ℕ) (v : ℝ → AddCircle (1 : ℝ) → ℝ), StrictMono φ ∧
      TendstoUniformlyOn
        (fun (_ : ℕ) => Function.uncurry fun (_ : ℝ) (_ : AddCircle (1 : ℝ)) => (1 : ℝ))
        (Function.uncurry v) atTop (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ univ) ∧
      ∀ σ ∈ Ioo (0 : ℝ) 1, ∀ x, v σ x = 1 := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  obtain ⟨φ, v, hφ, -, hvl, hvc, -, -, -⟩ := exists_conjugate_smooth_limit_of_contMDiffOn
    (show (0 : ℝ) < 1 by norm_num)
    ((isRicciFlowOn_staticCircle.contMDiffOn_of_isOpen isOpen_univ).mono
      (prod_mono (subset_univ _) subset_rfl))
    (fun _ _ _ => (1 : ℝ)) (fun _ => contMDiffOn_const)
    (fun _ σ _ x => staticCircle_hasDerivAt_one σ x) (fun _ _ _ _ => zero_le_one)
    (fun _ σ _ => staticCircle_lintegral_one_le σ)
  exact ⟨φ, v, hφ, hvc _ (prod_mono (fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
      subset_rfl) (isCompact_Icc.prod isCompact_univ), fun σ hσ x =>
    tendsto_nhds_unique (hvl.tendsto_at (a := (σ, x)) ⟨hσ, mem_univ x⟩) tendsto_const_nhds⟩

end RicciFlow.Geometry.LocalFlowLimitAdapter.FixedFlowConjugateCompactnessExamples

end
