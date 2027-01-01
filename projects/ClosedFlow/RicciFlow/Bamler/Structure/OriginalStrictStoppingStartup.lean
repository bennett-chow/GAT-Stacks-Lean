/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalStoppingCostStartup

/-! # Uniform strict positive-radius stopping startup on actual original rows

The original macro errors alone make the actual raw stopping numerator
strictly smaller than a prescribed fraction of the half-age denominator
floor, uniformly over every retained pole and a fixed positive radius range.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Original error sufficiently small gives a strict uniform stopping
budget on the whole fixed positive upper-radius range. Constants precede
the source and its independent model universe. -/
theorem exists_original_row_strict_stopping_cost_threshold
    (A F : ℝ) {σ rmin : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hrmin : 0 < rmin) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 512 ∧
    ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = 4 →
    ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
    ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    X.kernelStart ≤ splittingStart X.time δ 1 →
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    -A ≤ X.entropy → X.almostStatic δ →
    ∀ (y : Fin 2 → ℝ → X.data.M → ℝ),
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M,
    Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) →
    ∀ r ∈ Icc rmin (1 / 10 : ℝ),
    twoCoordinateStoppingCost X.data.S.base.metric X.kernel y t q
      (t - r ^ 2) (t - σ * r ^ 2) < σ * (r ^ 2 / 4) := by
  let C := retainedKernelComparisonConstant A F (1 / 30720) (σ * rmin ^ 2)
  let error := fun δ : ℝ => C * originalSlicingChargeMassBound A δ 0
  have hlim : Tendsto error (𝓝 0) (𝓝 0) := by
    have hh := (tendsto_originalSlicingChargeMassBound_zero A tendsto_id
      (tendsto_const_nhds (x := (0 : ℝ)))).const_mul C
    simpa only [error, id_eq, mul_zero] using hh
  have hbudget : 0 < σ * (rmin ^ 2 / 4) :=
    mul_pos hσ.1 (div_pos (sq_pos_of_pos hrmin) (by norm_num))
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), error δ < σ * (rmin ^ 2 / 4) :=
    hlim.eventually (gt_mem_nhds hbudget)
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp he
  let δ₀ := min (1 / 512 : ℝ) (ρ / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (half_pos hρ)
  have hmax : δ₀ ≤ 1 / 512 := min_le_left _ _
  refine ⟨δ₀, hδ₀, hmax, ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic y hy t ht q hq r hrange
  have hh := X.original_stopping_cost_le_common_mass_bound hdim A F hσ hrmin hrange
    htime ⟨hδ.1, hδ.2.trans hmax⟩ ha hJ hN hstatic y hy ht q hq
  have herr : error δ < σ * (rmin ^ 2 / 4) := by
    apply hbound
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
    exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  have hsq := (sq_le_sq₀ hrmin.le (hrmin.trans_le hrange.1).le).2 hrange.1
  have hmono := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq
    (by norm_num : (0 : ℝ) ≤ 4)) hσ.1.le
  exact hh.trans_lt (herr.trans_le hmono)
end RicciFlow.Bamler.Structure
