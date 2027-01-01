/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SmoothRiesz
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Regular measures are determined by the actual compact smooth test functions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology CompactlySupported
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Equality on smooth compact tests determines regular locally finite measures
on the actual manifold. Smooth approximation preserves each original support. -/
theorem measure_eq_of_integral_eq_smooth_compact
    {μ ν : Measure M} [μ.Regular] [ν.Regular]
    (h : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) : μ = ν := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let ε := fun i : ℕ => ((i : ℝ) + 1)⁻¹
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hε1 (i : ℕ) : ε i ≤ 1 := by
    dsimp only [ε]
    exact inv_le_one_of_one_le₀ (by have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  have hεzero : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have ha (i : ℕ) : ∃ φ : C^∞⟮I, M; ℝ⟯,
      (∀ x, dist (φ x) (f x) < ε i) ∧ Function.support φ ⊆ Function.support f :=
    f.continuous.exists_contMDiff_approx I (⊤ : ℕ∞) continuous_const (fun _ => hε i)
  choose φ hφerr hφsupp using ha
  have hφc (i : ℕ) : HasCompactSupport (φ i : M → ℝ) :=
    f.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (closure_mono (hφsupp i))
  have hlim (σ : Measure M) [IsFiniteMeasureOnCompacts σ] :
      Tendsto (fun i => ∫ x, φ i x ∂σ) atTop (𝓝 (∫ x, f x ∂σ)) := by
    let K := tsupport f
    let B := K.indicator (fun x => |f x| + 1)
    have hBi : Integrable B σ :=
      ((f.continuous.abs.add continuous_const).continuousOn.integrableOn_compact
        f.hasCompactSupport).integrable_indicator (isClosed_tsupport _).measurableSet
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun i => (φ i).contMDiff.continuous.aestronglyMeasurable
    · exact Eventually.of_forall fun i => Eventually.of_forall fun x => by
        by_cases hx : x ∈ K
        · rw [show B x = |f x| + 1 from indicator_of_mem hx _]
          have hd := (hφerr i x).le.trans (hε1 i)
          rw [Real.dist_eq] at hd
          have hb := norm_add_le (φ i x - f x) (f x)
          simp only [sub_add_cancel, Real.norm_eq_abs] at hb
          rw [Real.norm_eq_abs]
          linarith
        · have hf : f x = 0 := image_eq_zero_of_notMem_tsupport hx
          have hφ : φ i x = 0 := by
            by_contra hn
            exact (hφsupp i hn) hf
          rw [hφ, norm_zero, show B x = 0 from indicator_of_notMem hx _]
    · exact hBi
    · exact Eventually.of_forall fun x =>
        Metric.tendsto_atTop.mpr (by
          intro δ hδ
          obtain ⟨N, hN⟩ := eventually_atTop.mp (hεzero.eventually (gt_mem_nhds hδ))
          exact ⟨N, fun i hi => (hφerr i x).trans (hN i hi)⟩)
  have heq : (fun i => ∫ x, φ i x ∂μ) = (fun i => ∫ x, φ i x ∂ν) :=
    funext fun i => h (φ i) (hφc i)
  exact tendsto_nhds_unique (hlim μ) (heq ▸ hlim ν)

end DifferentialGeometry
