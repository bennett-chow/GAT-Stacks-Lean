/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization
import RicciFlow.Analysis.Sobolev.NativeMetricWeakInteriorRegularity

/-! # Actual reversed scalar interior derivatives -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- First interior derivatives for the same native scalar and its actual corrected source. -/
def nativeReversedScalarInteriorRegularityContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (q : SmoothRiemannianMetric I M)
    {c T : ℝ} (hT : 0 < T) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : ℝ) (O₀ : Set Eucl) : Prop :=
  let g := fun r => S.family.metric (c - r)
  let ν := timeMeasure T
  let μO := (volume : Measure Eucl).restrict O
  let μ := ν.prod μO
  let μ₀ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O₀)
  let R := chartRestrictionLp q α hO.measurableSet hOc hOs 2
  let Q := R.comp (scalarH1ToL2 q)
  let P := fun i => scalarChartPartial q α hO hOc hOs i
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
  let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
  let σ := fun p : ℝ × Eucl => metricScalarAt (g p.1) (κ p.2)
  ∃ N : ℝ, 1 ≤ N ∧
    ∀ (v : timeL2 (TensorH1Compl q 0 0) T)
      (f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T),
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
      let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((P i).compLpL 2 ν v)
      let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν f)
      nativeScalarSpacetimeTesting q g hT v f →
      ∃ G : Lp ℝ 2 μ,
        ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
          ∃ Dt : Lp ℝ 2 μ₀,
            (‖G‖ ^ 2 + ‖Dt‖ ^ 2 + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤
              N * (‖v‖ ^ 2 + ‖f‖ ^ 2)) ∧
            (G =ᵐ[μ] fun p => F p - σ p * U p) ∧
            (∀ i j, ∀ᵐ t ∂volume.restrict (Icc a b), _root_.DeGiorgi.HasWeakPartialDeriv j
              (fun y => Hess i j (t, y)) (fun y => DU i (t, y)) O₀) ∧
            (∀ᵐ t ∂volume.restrict (Icc a b), MemWkp 2 2 (fun y => U (t, y)) O₀) ∧
            (Dt =ᵐ[μ₀] fun p => (ρ p)⁻¹ *
              (∑ i, ∑ j, (A i j p * Hess i j p +
                fderiv ℝ (fun y => A i j (p.1, y)) p.2 (EuclideanSpace.single j 1) *
                  DU i p)) + G p) ∧
            ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
              tsupport φ ⊆ Ioo a b ×ˢ O₀ →
              Integrable (fun p => U p * fderiv ℝ φ p (1, 0)) μ₀ ∧
              Integrable (fun p => Dt p * φ p) μ₀ ∧
              (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ₀) = -∫ p, Dt p * φ p ∂μ₀

open private reversedInterval reversed_metric_smooth from
  RicciFlow.Geometry.Flow.RicciFlow.NativeReversedScalarChartNormalization

set_option maxHeartbeats 1200000 in
-- Retained completed default-limit failure in helpers-v01.log.
/-- The normalized actual equation gives two spatial derivatives and one time derivative. -/
theorem native_reversed_scalar_interior_regularity {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {c T C : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric (c - t)) C)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (a b : ℝ) (h0a : 0 < a) (hab : a < b) (hbT : b < T)
    (O₀ : Set Eucl) (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
    nativeReversedScalarInteriorRegularityContract S q (c := c) hT α hO hOc hOs a b O₀ := by
  classical
  unfold nativeReversedScalarInteriorRegularityContract
  intro g ν μO μ μ₀ R Q P κ ρ A σ
  have hg : MetricFamilySmoothOn (reversedInterval D c) g := reversed_metric_smooth S hS c
  have hT' : 0 < T := (h0a.trans hab).trans hbT
  obtain ⟨Ns, hNs, hsource⟩ :=
    (native_reversed_scalar_chart_normalization S hS q hT hreg hb α hO hOc hOs).2
  obtain ⟨Nr, hNr, hregularity⟩ :=
    native_metric_weak_interior_regularity q g (reversedInterval D c) hg 0 T hT' hreg
      α O hO hOc hOs a b h0a hbT O₀ hO₀ hO₀O
  let N := Ns + Nr * (1 + Ns)
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact hNs.trans (le_add_of_nonneg_right
      (mul_nonneg (zero_le_one.trans hNr) (by linarith only [hNs])))
  refine ⟨N, hN, ?_⟩
  intro v f U DU F hw
  obtain ⟨G, hGn, hG, hEq⟩ := hsource v f
  have heq := fun φ hφ hφc hφs => (hEq hw φ hφ hφc hφs).2.2.2
  obtain ⟨Hess, Dt, hDn, hWeak, hW, hDt, hTests⟩ := hregularity v G heq
  have hinput : ‖v‖ ^ 2 + ‖G‖ ^ 2 ≤ (1 + Ns) * (‖v‖ ^ 2 + ‖f‖ ^ 2) := by
    nlinarith only [hGn, sq_nonneg ‖f‖]
  have hscaled := mul_le_mul_of_nonneg_left hinput (zero_le_one.trans hNr)
  have hbound : ‖G‖ ^ 2 + ‖Dt‖ ^ 2 + (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤
      N * (‖v‖ ^ 2 + ‖f‖ ^ 2) := by
    calc
      _ = ‖G‖ ^ 2 + (‖Dt‖ ^ 2 + ∑ i, ∑ j, ‖Hess i j‖ ^ 2) := by ring
      _ ≤ Ns * (‖v‖ ^ 2 + ‖f‖ ^ 2) + Nr * (‖v‖ ^ 2 + ‖G‖ ^ 2) :=
        add_le_add hGn hDn
      _ ≤ Ns * (‖v‖ ^ 2 + ‖f‖ ^ 2) + Nr * ((1 + Ns) * (‖v‖ ^ 2 + ‖f‖ ^ 2)) :=
        add_le_add le_rfl hscaled
      _ = _ := by dsimp only [N]; ring
  exact ⟨G, Hess, Dt, hbound, hG, hWeak, hW, hDt, hTests⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
