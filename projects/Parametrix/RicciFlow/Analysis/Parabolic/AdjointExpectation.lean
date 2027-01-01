/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointPairing
import RicciFlow.MeasureTheory.Integral.WeakConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Terminal expectation from an actual adjoint density

The theorems use the actual canonical evolving Riemannian measure,
an actual scalar solution of its adjoint equation, and finite measures tied to
that density. Weak endpoint laws and a continuous time-dependent test give the
two boundary terms. The adjoint density is input data; no kernel constructor or
probability normalization is claimed. The Dirac specialization requires its actual
weak terminal law.
The test is jointly smooth in the open slab and continuous at its two endpoints.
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

/-- Integrate the actual adjoint pairing using its two weak finite-measure endpoints. -/
theorem adjoint_density_pairing_integral_eq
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
    (hint : IntervalIntegrable (fun r => ∫ y,
      deriv (fun t => w t y) r - laplacian (LeviCivita (g r)) (g r) (w r) y
      ∂(ν r : Measure M)) volume a b) :
    (∫ r in a..b, ∫ y,
      deriv (fun t => w t y) r - laplacian (LeviCivita (g r)) (g r) (w r) y
      ∂(ν r : Measure M)) = (∫ y, w b y ∂(μb : Measure M)) - ∫ y, w a y ∂(ν a : Measure M) := by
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
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv hint hfa hfb

/-- The terminal Dirac specialization gives the kernel expectation formula. -/
theorem adjoint_density_terminal_expectation
    {a b : ℝ} (hab : a < b) (x₀ : M)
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
    (ν : ℝ → FiniteMeasure M)
    (hν : ∀ r ∈ Ioo a b, (ν r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k r y)))
    (hleft : Tendsto ν (𝓝[>] a) (𝓝 (ν a)))
    (hright : Tendsto ν (𝓝[<] b) (𝓝 (diracProba x₀).toFiniteMeasure))
    (hint : IntervalIntegrable (fun r => ∫ y,
      deriv (fun t => w t y) r - laplacian (LeviCivita (g r)) (g r) (w r) y
      ∂(ν r : Measure M)) volume a b) :
    (∫ r in a..b, ∫ y,
      deriv (fun t => w t y) r - laplacian (LeviCivita (g r)) (g r) (w r) y
      ∂(ν r : Measure M)) = w b x₀ - ∫ y, w a y ∂(ν a : Measure M) := by
  have h := adjoint_density_pairing_integral_eq hab g hg k w hk hw hwc hk₀ hheat
    ν (diracProba x₀).toFiniteMeasure hν hleft hright hint
  have hwb : Continuous (w b) := hwc.comp_continuous
    (continuous_const.prodMk continuous_id)
    (fun y => ⟨⟨hab.le, le_rfl⟩, mem_univ y⟩)
  have hdir : ((diracProba x₀).toFiniteMeasure : Measure M) = Measure.dirac x₀ := rfl
  simpa only [hdir, integral_dirac' _ _ hwb.stronglyMeasurable] using h

end DifferentialGeometry.Analysis.Parabolic
