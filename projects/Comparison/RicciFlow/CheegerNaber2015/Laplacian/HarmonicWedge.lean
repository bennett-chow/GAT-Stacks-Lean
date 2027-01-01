/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.DistributionalMeasure
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.CompactHarmonicExteriorMeasure
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity

/-!
# Distributional Laplacian of a harmonic differential wedge

On a compact subset of the harmonic domain, smoothness gives bounds for Ricci
curvature and for all component gradients. The local Bochner estimate and the
positive-functional representation theorem then construct a signed Laplacian.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Pointwise metric norm of the wedge of the differentials of the given coordinates. -/
def differentialWedgeNorm (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (x : M) : ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
  letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
    fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The pointwise differential wedge norm is nonnegative, including at rank loss. -/
theorem differentialWedgeNorm_nonneg (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) (x : M) : 0 ≤ differentialWedgeNorm g u x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedSpace ℝ (TangentSpace I x) := inferInstance
  let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  exact norm_nonneg _

/-- The empty wedge has norm one. -/
@[simp] theorem differentialWedgeNorm_fin_zero (g : SmoothRiemannianMetric I M)
    (u : Fin 0 → M → ℝ) (x : M) : differentialWedgeNorm g u x = 1 := by
  have he := norm_exterior_mfderiv_sq_eq_det_gram g u x
  change differentialWedgeNorm g u x ^ 2 = _ at he
  simp only [Matrix.det_isEmpty] at he
  nlinarith [differentialWedgeNorm_nonneg g u x]

variable [I.Boundaryless] [T2Space M]

/-- The norm of an exterior differential extends continuously across its zero set. -/
theorem continuousOn_differentialWedgeNorm (g : SmoothRiemannianMetric I M) {k : ℕ}
    (u : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U) :
    ContinuousOn (differentialWedgeNorm g u) U := by
  have he := contMDiffOn_norm_exterior_mfderiv_sq g u hU hu
  change ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => differentialWedgeNorm g u x ^ 2) U at he
  simpa only [Real.sqrt_sq (differentialWedgeNorm_nonneg g u _)] using he.continuousOn.sqrt


/-- A smooth metric has a uniform Ricci lower bound on each compact set. -/
theorem exists_ricciBoundedBelowOn_of_isCompact (g : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) : ∃ C : ℝ, 0 ≤ C ∧ ricciBoundedBelowOn g K (-C) := by
  have hc : Continuous (fun x => Real.sqrt (normSq0S g x 2 (metricRicciAt g x))) :=
    (normSq0S_cont g (metricRicci g)).sqrt
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x hx v => ?_⟩
  have hv : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos x v hv).le
  have he := abs_apply_le_norm0S g x 2 (metricRicciAt g x) (vec2 v v)
  have hp : (∏ a : Fin 2, Real.sqrt (g.inner x ((vec2 v v) a) ((vec2 v v) a))) =
      g.inner x v v := by
    simp only [Fin.prod_univ_two, vec2]
    exact Real.mul_self_sqrt hv
  rw [hp, metricRicciAt_apply_eq_ricciTensor] at he
  have hh := he.trans (mul_le_mul_of_nonneg_right
    ((hC (mem_image_of_mem _ hx)).trans (le_max_right 0 C)) hv)
  simpa only [neg_mul] using (abs_le.mp hh).1

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- Smooth harmonic coordinates have a finite signed wedge-norm Laplacian on
every relatively compact open set whose closure lies in their harmonic domain. -/
theorem exists_isLaplacianMeasureOn_differentialWedgeNorm (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hK : IsCompact (closure V)) (hVU : closure V ⊆ U)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (hharm : ∀ a x, x ∈ U → laplacian (LeviCivita g) g (u a) x = 0) :
    ∃ σ, IsLaplacianMeasureOn g (differentialWedgeNorm g u) V σ := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  obtain ⟨K, hKc, hVK, hKU⟩ := exists_compact_between hK hU hVU
  obtain ⟨κ, hκ, hRic⟩ := exists_ricciBoundedBelowOn_of_isCompact g hKc
  have hbound (a : Fin k) : ∃ C : ℝ, ∀ x ∈ K,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ C := by
    obtain ⟨C, hC⟩ := hKc.bddAbove_image
      (((contMDiffOn_inner_gradFun g hU (hu a) (hu a)).continuousOn.sqrt).mono hKU)
    exact ⟨C, fun x hx => hC (mem_image_of_mem _ hx)⟩
  choose C hC using hbound
  let L := ∑ a, |C a|
  have hL : 0 ≤ L := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hgrad (x : M) (hx : x ∈ interior K) (a : Fin k) :
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L :=
    (hC a x (interior_subset hx)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun b _ => abs_nonneg (C b)) (Finset.mem_univ a)))
  obtain ⟨σ, _, _, ht⟩ := exists_signed_measure_laplacian_exterior_on_compact
    g u isOpen_interior hK hVK (fun a => (hu a).mono (interior_subset.trans hKU))
    (fun a x hx => hharm a x (hKU (interior_subset hx))) hL hκ hgrad
    (fun x hx => hRic x (interior_subset hx))
  exact ⟨σ, hV, ((continuousOn_differentialWedgeNorm g u hU hu).mono
    (subset_closure.trans hVU)).locallyIntegrableOn hV.measurableSet,
    fun φ hφ hs => ht φ hφ (hs.trans subset_closure)⟩

end DifferentialGeometry
