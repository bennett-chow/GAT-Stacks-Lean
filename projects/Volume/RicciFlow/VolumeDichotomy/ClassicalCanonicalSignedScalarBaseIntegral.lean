/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalCanonicalSignedScalarTail
import RicciFlow.VolumeDichotomy.ScalarBaseIntegral

/-! # The actual scalar-base integral from canonical curvature estimates -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open DifferentialGeometry.Analysis.Convex DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Matrix Matrix.Norms.Frobenius BigOperators
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
  (hdim : Module.finrank ℝ E = 4) {o₀ : M} (hzero : BallVolumeRatioLimit g o₀ 0)
  (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
  (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
  (h17 : BamlerUnitSplitStaticStatement E N)
  (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
  (hexclude : ZeroAVRCylinderExclusionStatement hn)

include W hdim hzero κ hcompare h17 hmin hexclude

/-- The full multiplier cutoff cost, including its compact low-scalar core. -/
theorem CandidateCanonicalLimitWitness.signed_integrated_scalar_base_cutoff_error
    (hLW : LiWangMomentStatement g f) {m p C : ℝ} (hm : 0 < m)
    (hlower : ∀ x, m ≤ metricScalarAt g x) (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (htail : ∀ s ≥ 3, h s = C * s ^ (-p))
    (ξ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hξ : ∀ x, ξ x = scalarTailCutoff (metricScalarAt g x / Real.sqrt (1 + f x))) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      Integrable (fun x => scalarBaseCutoffError g f ξ h x * gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
      (∫ x, |scalarBaseCutoffError g f ξ h x| * gaussianWeight (f : M → ℝ) T x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤ D * T ^ (1 - p / 4) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓘(ℝ, E)) (M := M) g
  have hf0 (x : M) : 0 ≤ f x := by
    have hs : 0 ≤ metricScalarAt g x := (hm.trans_le (hlower x)).le
    have hn' := hn.2.2 x
    linarith [normGradSqFun_nonneg g f x]
  obtain ⟨η, D, hD, hη, hηD⟩ := W.signed_integrated_scalar_tail_cutoff_error
    hdim hzero κ hcompare h17 hmin hexclude hLW hm hlower hp hp1 hC
  have hηeq : η = ξ := ContMDiffMap.ext (fun x => (hη x).trans (hξ x).symm)
  subst η
  let S := metricScalarAt g
  let Err := scalarBaseCutoffError g f ξ h
  have higheq : {y | 3 ≤ S y}.indicator Err =
      highScalarTailCutoffError g f ⟨metricScalarAt g, metricScalar_smooth g⟩ ξ p C := by
    funext x
    change (if 3 ≤ S x then Err x else 0) =
      (if 3 ≤ S x then scalarTailCutoffError g f
        ⟨metricScalarAt g, metricScalar_smooth g⟩ ξ p C x else 0)
    by_cases hx : 3 ≤ S x
    · rw [ite_eq_left hx, ite_eq_left hx]
      exact scalarBaseCutoffError_eq_tail g f ξ h x (htail _ hx)
    · rw [ite_eq_right hx, ite_eq_right hx]
  have hξmap : ξ = scalarTailCutoffMap ⟨metricScalarAt g, metricScalar_smooth g⟩
      (ContMDiffMap.const 1 + f) (fun x => by change 0 < 1 + f x; linarith [hf0 x]) := by
    apply ContMDiffMap.ext
    intro x
    have heq := scalarTailCutoffMap_eq
      (⟨metricScalarAt g, metricScalar_smooth g⟩ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
      (ContMDiffMap.const 1 + f) (fun y => by change 0 < 1 + f y; linarith [hf0 y]) x
    exact (hξ x).trans heq.symm
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp
    ((normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn).eventually_gt_atTop 8)
  refine integrated_full_scalar_error_bound (riemannianVolumeMeasure 𝓘(ℝ, E) M g)
    (f : M → ℝ) S Err f.contMDiff.continuous.measurable
    (metricScalar_smooth g).continuous.measurable hf0
    (continuous_scalarBaseCutoffError g f ξ h hh.continuous) hK ?_ hp1.le hD ?_
  · intro x hx hxK
    exact scalarBaseCutoffError_low_scalar_eq_zero g f ξ h hf0 hξmap x hx (hout hxK)
  · simpa only [higheq] using hηD

/-- The actual scalar-base Gaussian inequality on canonical coordinates.
The pointwise high-scalar sign is the same independent premise of the
existing polynomial integration engine; no all-Y regularity is used. -/
theorem CandidateCanonicalLimitWitness.signed_scalar_base_integral
    (hLW : LiWangMomentStatement g f) {m p C : ℝ} (hm : 0 < m)
    (hlower : ∀ x, m ≤ metricScalarAt g x) (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (htail : ∀ s ≥ 3, h s = C * s ^ (-p))
    (ξ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hξ : ∀ x, ξ x = scalarTailCutoff (metricScalarAt g x / Real.sqrt (1 + f x)))
    {A : ℝ}
    (hq : ∀ x, metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) ∨ metricScalarAt g x ≤ 4 →
      |scalarLaplacianRatio g x| ≤ A ∧ |scalarGradientRatio g x| ≤ A ∧ |scalarRicciRatio g x| ≤ A)
    (hsign : ∃ F : ℝ, ∀ x, F ≤ f x → 4 < metricScalarAt g x → 0 < ξ x →
      ∀ T : ℝ, 4 ≤ T → scalarWeightDensity g f h T x ≤ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 4 ≤ T →
      Integrable (fun x => scalarBaseDensity g f ξ h T x * gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
      IntegrableOn (fun x => scalarWeightDensity g f h T x * gaussianWeight (f : M → ℝ) T x)
        {x | metricScalarAt g x ≤ 4} (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
      (∫ x, scalarBaseDensity g f ξ h T x * gaussianWeight (f : M → ℝ) T x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤
      (∫ x in {x | metricScalarAt g x ≤ 4}, scalarWeightDensity g f h T x *
        gaussianWeight (f : M → ℝ) T x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) +
        D * T ^ (1 - p / 4) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hpos (x : M) : 0 < metricScalarAt g x := hm.trans_le (hlower x)
  obtain ⟨J, _, hjet⟩ := bounded_scalar_multiplier_jets hh hp.le htail
  obtain ⟨K, hK, hpoly⟩ := scalarWeightDensity_polynomial_bound hn hjet hpos hq
  have hf0 (x : M) : 0 ≤ f x := by
    have hn' := hn.2.2 x
    linarith [normGradSqFun_nonneg g f x, (hpos x).le]
  have hsf (x : M) : metricScalarAt g x ≤ f x := by
    linarith [hn.2.2 x, normGradSqFun_nonneg g f x]
  apply scalar_base_integral_of_polynomial_bounds g f ξ h hf0 (fun x => (hpos x).le)
    hsf (normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn) hξ
    (continuous_scalarWeightDensity hn hh) hK hp1.le hpoly
  · intro T hT
    refine ⟨integrable_potential_pow_gaussian_of_liWangMoment hn hLW hm hlower 4 hT, ?_⟩
    simpa only [pow_one] using
      integrable_potential_pow_gaussian_of_liWangMoment hn hLW hm hlower 1 hT
  · exact hsign
  · exact W.signed_integrated_scalar_base_cutoff_error hdim hzero κ hcompare h17 hmin
      hexclude hLW hm hlower hp hp1 hC h hh htail ξ hξ
end RicciFlow.VolumeDichotomy
