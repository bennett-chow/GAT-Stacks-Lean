/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointExpectation
import RicciFlow.Analysis.Calculus.NonnegativeDerivative

/-!
# Actual adjoint dissipation between finite weak endpoints

Pair a genuine forward heat subsolution with an actual nonnegative adjoint
solution and canonical evolving volume. Finite weak endpoints and the closed
continuity of the test force the actual nonnegative dissipation to be time
integrable. Its integral is the loss of the actual endpoint expectations.
No a priori time-integrability premise, probability law, Ricci sign, or
kernel constructor is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual heat subsolution has integrable dissipation and the exact loss
between finite weak endpoints. -/
theorem adjoint_density_subsolution_dissipation
    {a b : ℝ} (hab : a < b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet))
    (k w : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (Ioo a b ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hwc : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ univ))
    (hk₀ : ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k r y)
    (hheat : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k t y)
      (-laplacian (LeviCivita (g r)) (g r) (k r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k r y) r)
    (ν : ℝ → FiniteMeasure M) (μb : FiniteMeasure M)
    (hν : ∀ r ∈ Ioo a b, (ν r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k r y)))
    (hleft : Tendsto ν (𝓝[>] a) (𝓝 (ν a)))
    (hright : Tendsto ν (𝓝[<] b) (𝓝 μb))
    (hsub : ∀ r ∈ Ioo a b, ∀ y : M,
      deriv (fun t => w t y) r - laplacian (LeviCivita (g r)) (g r) (w r) y ≤ 0) :
    IntervalIntegrable (fun r => ∫ y,
      laplacian (LeviCivita (g r)) (g r) (w r) y - deriv (fun t => w t y) r
      ∂(ν r : Measure M)) volume a b ∧
    (∫ r in a..b, ∫ y,
      laplacian (LeviCivita (g r)) (g r) (w r) y - deriv (fun t => w t y) r
      ∂(ν r : Measure M)) =
      (∫ y, w a y ∂(ν a : Measure M)) - ∫ y, w b y ∂(μb : Measure M) := by
  have hkcont (r : ℝ) (hr : r ∈ Ioo a b) : Continuous (k r) :=
    hk.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hr, mem_univ y⟩)
  have hconvert (r : ℝ) (hr : r ∈ Ioo a b) (f : M → ℝ) :
      (∫ y, f y ∂(ν r : Measure M)) =
        ∫ y, f y * k r y ∂riemannianMeasureFamily g r := by
    rw [hν r hr, integral_withDensity_eq_integral_toReal_smul
      ((hkcont r hr).measurable.ennreal_ofReal) (by simp)]
    congr 1
    funext y
    simp only [ENNReal.toReal_ofReal (hk₀ r hr y), smul_eq_mul, mul_comm]
  let F : ℝ → ℝ := fun r => ∫ y, w r y * k r y ∂riemannianMeasureFamily g r
  have hderiv (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt F
      (∫ y, deriv (fun t => w t y) r -
        laplacian (LeviCivita (g r)) (g r) (w r) y ∂(ν r : Measure M)) r := by
    rw [hconvert r hr]
    exact integral_mul_hasDerivAt_of_adjoint_heat isOpen_Ioo hr g hg hw hk (hheat r hr)
  have ha : Tendsto (fun r : ℝ => r) (𝓝[>] a) (𝓝[Icc a b] a) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, Icc_mem_nhdsGT hab⟩
  have hb : Tendsto (fun r : ℝ => r) (𝓝[<] b) (𝓝[Icc a b] b) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, Icc_mem_nhdsLT hab⟩
  have hfa : Tendsto F (𝓝[>] a) (𝓝 (∫ y, w a y ∂(ν a : Measure M))) := by
    have ht := FiniteMeasure.tendsto_integral_of_continuousOn hleft ha
      (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩) hwc
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsGT hab] with r hr
    exact hconvert r hr (w r)
  have hfb : Tendsto F (𝓝[<] b) (𝓝 (∫ y, w b y ∂(μb : Measure M))) := by
    have ht := FiniteMeasure.tendsto_integral_of_continuousOn hright hb
      (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩) hwc
    apply ht.congr'
    filter_upwards [Ioo_mem_nhdsLT hab] with r hr
    exact hconvert r hr (w r)
  have h := intervalIntegral.integrable_and_integral_eq_sub_of_nonneg_hasDerivAt_of_tendsto
    hab (fun r hr => (hderiv r hr).neg)
    (fun r hr => neg_nonneg.mpr (integral_nonpos (hsub r hr))) hfa.neg hfb.neg
  have heq (r : ℝ) :
      (∫ y, laplacian (LeviCivita (g r)) (g r) (w r) y - deriv (fun t => w t y) r
        ∂(ν r : Measure M)) =
      -(∫ y, deriv (fun t => w t y) r - laplacian (LeviCivita (g r)) (g r) (w r) y
        ∂(ν r : Measure M)) := by
    rw [← integral_neg]
    congr 1
    funext y
    ring
  simp_rw [heq]
  exact ⟨h.1, by linarith [h.2]⟩


end DifferentialGeometry.Analysis.Parabolic
