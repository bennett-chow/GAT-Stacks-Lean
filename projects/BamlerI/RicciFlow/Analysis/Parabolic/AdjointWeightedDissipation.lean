/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.AdjointExpectation
import RicciFlow.Analysis.Calculus.WeightedDissipation

/-!
# Actual weighted adjoint dissipation without an initial test value

A nonnegative actual test w may diverge as time approaches the initial slice.
Its expectation against an actual nonnegative adjoint density is assumed time
integrable. The actual parabolic upper bound Box(w) <= C*w and the genuine
terminal weak measure limit imply zero weighted initial trace, integrability
of the weighted signed dissipation, and the exact reverse endpoint identity.

The test is continuous only on (a,b], not at a. No initial weak measure law,
probability normalization, Ricci-flow condition or kernel constructor is assumed.
The scalar integrability premise is an actual expectation, intended to be
supplied for heat energy or information by the preceding endpoint theorems.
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private theorem smooth_slice {U : Set ℝ} {t : ℝ} (ht : t ∈ U)
    {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (f t) := by
  exact contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
    (s := (univ : Set M)) (fun _ _ => ⟨ht, mem_univ _⟩))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem time_derivative_continuous {U : Set ℝ} (hU : IsOpen U)
    {t : ℝ} (ht : t ∈ U) {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ univ)) :
    Continuous (fun x => deriv (fun r => f r x) t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := timeDeriv_smoothAt
    (hf.contMDiffAt (x := (t, x)) ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩))
    (m := (∞ : WithTop ℕ∞)) (by simp)
  exact (h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt

/-- Weighted dissipation needs no finite initial test value. -/
theorem adjoint_density_weighted_dissipation
    {a b C : ℝ} (hab : a < b)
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
    (hwc : ContinuousOn (Function.uncurry w) (Ioc a b ×ˢ univ))
    (hk₀ : ∀ r ∈ Ioo a b, ∀ y, 0 ≤ k r y)
    (hw₀ : ∀ r ∈ Ioo a b, ∀ y, 0 ≤ w r y)
    (hheat : ∀ r ∈ Ioo a b, ∀ y : M, HasDerivAt (fun t => k t y)
      (-laplacian (LeviCivita (g r)) (g r) (k r) y -
        (1 / 2) * traceTimeDerivMetric I g r y * k r y) r)
    (ν : ℝ → FiniteMeasure M) (μb : FiniteMeasure M)
    (hν : ∀ r ∈ Ioo a b, (ν r : Measure M) =
      (riemannianMeasureFamily g r).withDensity (fun y => ENNReal.ofReal (k r y)))
    (hright : Tendsto ν (𝓝[<] b) (𝓝 μb))
    (hi : IntervalIntegrable (fun r => ∫ y, w r y ∂(ν r : Measure M)) volume a b)
    (hsub : ∀ r ∈ Ioo a b, ∀ y : M,
      deriv (fun t => w t y) r - laplacian (LeviCivita (g r)) (g r) (w r) y ≤ C * w r y) :
    Tendsto (fun r => (r-a) * ∫ y, w r y ∂(ν r : Measure M)) (𝓝[>] a) (𝓝 0) ∧
    IntervalIntegrable (fun r => (r-a) * ∫ y,
      laplacian (LeviCivita (g r)) (g r) (w r) y - deriv (fun t => w t y) r
      ∂(ν r : Measure M)) volume a b ∧
    (∫ r in a..b, (r-a) * ∫ y,
      laplacian (LeviCivita (g r)) (g r) (w r) y - deriv (fun t => w t y) r
      ∂(ν r : Measure M)) =
      (∫ r in a..b, ∫ y, w r y ∂(ν r : Measure M)) -
        (b-a) * ∫ y, w b y ∂(μb : Measure M) := by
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
  let A : ℝ → ℝ := fun r => ∫ y, w r y ∂(ν r : Measure M)
  let D : ℝ → ℝ := fun r => ∫ y,
    laplacian (LeviCivita (g r)) (g r) (w r) y - deriv (fun t => w t y) r
    ∂(ν r : Measure M)
  have hderiv (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt A (-D r) r := by
    have h := integral_mul_hasDerivAt_of_adjoint_heat isOpen_Ioo hr g hg hw hk (hheat r hr)
    have he : A =ᶠ[𝓝 r] (fun q => ∫ y, w q y * k q y ∂riemannianMeasureFamily g q) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
      exact hconvert q hq (w q)
    apply (h.congr_of_eventuallyEq he).congr_deriv
    dsimp only [D]
    rw [← integral_neg, hconvert r hr]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring
  have hD (r : ℝ) (hr : r ∈ Ioo a b) : -C * A r ≤ D r := by
    have hws := smooth_slice hr hw
    have hwi : Integrable (w r) (ν r : Measure M) :=
      hws.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdc : Continuous (fun y =>
        laplacian (LeviCivita (g r)) (g r) (w r) y - deriv (fun t => w t y) r) :=
      by
        simp_rw [laplacian_levi_eq (g r) hws]
        exact (Δ_g_contMDiff (g r) ⟨w r, hws⟩).continuous.sub
          (time_derivative_continuous isOpen_Ioo hr hw)
    have hdi := hdc.integrable_of_hasCompactSupport (μ := (ν r : Measure M))
      (HasCompactSupport.of_compactSpace _)
    dsimp only [A, D]
    rw [← integral_const_mul]
    apply integral_mono (hwi.const_mul (-C)) hdi
    intro y
    linarith [hsub r hr y]
  have hb : Tendsto (fun r : ℝ => r) (𝓝[<] b) (𝓝[Ioc a b] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hab] with r hr
    exact ⟨hr.1, hr.2.le⟩
  have hterminal : Tendsto A (𝓝[<] b) (𝓝 (∫ y, w b y ∂(μb : Measure M))) :=
    FiniteMeasure.tendsto_integral_of_continuousOn hright hb ⟨hab, le_rfl⟩ hwc
  exact intervalIntegral.weighted_dissipation_of_integrable hab hderiv
    (fun r hr => integral_nonneg (hw₀ r hr)) hi hD hterminal

end DifferentialGeometry.Analysis.Parabolic
