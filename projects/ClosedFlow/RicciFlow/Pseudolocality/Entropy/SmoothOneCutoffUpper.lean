/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Entropy.OneCutoffUpperBound
import RicciFlow.Analysis.Entropy.SlicePerelmanRegularity
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import RicciFlow.Topology.ContinuousMap.CompactTimeSupport

/-! # The original one-cutoff entropy upper bound -/
set_option autoImplicit false
noncomputable section
open Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Pseudolocality.Entropy
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same cutoff gives the exact retained-mass interval and entropy upper
bound for the actual square-root density test. Canonical density regularity is
derived from smooth metric coefficients and a positive smooth conjugate density,
including at time zero. The negative-region mass is the explicit input of this
conditional source lemma; its geometric producer remains a separate obligation. -/
theorem one_cutoff_entropy_upper
    {g : ℝ → SmoothRiemannianMetric I M} {T s c β G : ℝ}
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc 0 T))
    (hT : 0 < T) (hs : s ∈ Ioo 0 T) (hG : 0 ≤ G)
    {h u : ℝ → M → ℝ} (p : M)
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 T ×ˢ univ))
    (hus : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hu0 : ∀ t ∈ Ico 0 T, ∀ x, 0 < u t x)
    (hui : ∀ t ∈ Ico 0 T, Integrable (u t)
      (riemannianVolumeMeasure (I := I) (M := M) (g t)))
    (hum : ∀ t ∈ Ico 0 T, (∫ x, u t x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 1)
    (hv0 : ∀ t ∈ Ico 0 T, ∀ x, slicePerelmanV (g t) (u t) (T - t) x ≤ 0)
    (hrange : ∀ t ∈ Icc 0 T, ∀ x, h t x ∈ Icc (0 : ℝ) 1)
    (hsupport : ∀ t ∈ Icc 0 T, ∃ U ∈ 𝓝[Icc 0 T] t,
      ∃ K : Set M, IsCompact K ∧ ∀ r ∈ U, ∀ x ∉ K, h r x = 0)
    (hweak : ∀ ζ : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ) →
      HasCompactSupport (Function.uncurry ζ) →
      tsupport (Function.uncurry ζ) ⊆ Ioo 0 T ×ˢ univ →
      (∀ t x, 0 ≤ ζ t x) →
      (∫ t, ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 0)
    (huadj : ∀ t ∈ Ioo 0 T, ∀ x, heatAdjoint g u t x = 0)
    (hvadj : ∀ t ∈ Ioo 0 T, ∀ x,
      heatAdjoint g (fun r => slicePerelmanV (g r) (u r) (T - r)) t x ≤ 0)
    (hpole : ∀ φ : M → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun t => ∫ x, u t x * φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) (𝓝[Ico 0 T] T) (𝓝 (φ p)))
    (hpoleOne : h T p = 1)
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      ((fun x => Real.sqrt (h 0 x)) ∘ (extChartAt I α).symm))
    (hgrad : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) (g 0),
      4 * (g 0).inner x (gradientFun (g 0) (fun y => Real.sqrt (h 0 y)) x)
        (gradientFun (g 0) (fun y => Real.sqrt (h 0 y)) x) ≤ G)
    {A : Set M} (hA : MeasurableSet A) (hAone : ∀ x ∈ A, h s x = 1)
    (hgap : (∫ x in A, slicePerelmanV (g s) (u s) (T - s) x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) ≤ -β) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) (g 0)
    let ψ := fun x => Real.sqrt (u 0 x) * Real.sqrt (h 0 x)
    (∀ α : M, LocallyLipschitzOn (extChartAt I α).target (ψ ∘ (extChartAt I α).symm)) ∧
    HasCompactSupport ψ ∧ tsupport ψ ⊆ tsupport (h 0) ∧
    Real.exp (-c * T) ≤ (∫ x, ψ x ^ 2 ∂μ) ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ 1 ∧
    localW (g 0) ψ T ≤ -β * Real.exp (-c * s) + T * G + 1 - Real.exp (-c * T) := by
  obtain ⟨K, hK, hz⟩ :=
    RicciFlow.Topology.exists_common_compact_support_of_locally_uniform isCompact_Icc hsupport
  let D := RealTimeInterval.closed 0 T hT.le
  have hmetric := metricFamilySmoothOn_of_contMDiffOn D g hg.contMDiffOn
  have hvs := contMDiffOn_slicePerelmanV
    (hg.contMDiffOn.mono (Set.prod_mono Ico_subset_Icc_self Subset.rfl)) hus hu0
    (fun t ht => ht.2)
  exact one_cutoff_entropy_upper_of_density_regularity hmetric hT hs hG
    Subset.rfl Subset.rfl p hh hus hu0 hui hum hvs hv0 hrange hK hz hweak
    huadj hvadj hpole hpoleOne hη hgrad hA hAone hgap

end RicciFlow.Pseudolocality.Entropy
