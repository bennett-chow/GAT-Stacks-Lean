/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionDerivativeBound
import RicciFlow.Bamler.Entropy.PointedScalarSolitonIntegral

/-! # The time-integrable error budget for heat-test propagation -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact nonnegative source budget for the distance-expansion test. -/
def selfsimilarHeatErrorIntegral (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T : ℝ) (p : M) (W m A κ t : ℝ) : ℝ :=
  let f := kernelPotential g K t T p
  let τ := T - t
  ∫ x, |perelmanDifferentialBracket (g t) τ f x - W| / m +
    (A / m) * |-τ * (normGradSqFun (g t) f x + metricScalarAt (g t) x) + f x - W| +
      κ * A ^ 2 ∂conjugateKernelMeasure g K T p t

/-- Nonnegativity of the source budget does not require a valid kernel. -/
theorem selfsimilarHeatErrorIntegral_nonneg
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (T : ℝ) (p : M)
    (W t : ℝ) {m A κ : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A) (hκ : 0 ≤ κ) :
    0 ≤ selfsimilarHeatErrorIntegral g K T p W m A κ t := by
  apply integral_nonneg
  intro x
  positivity

variable [I.Boundaryless]

/-- The actual probability and spatial regularity split the budget into
the two absolute soliton expectations and the scalar lower-bound cost. -/
theorem selfsimilarHeatErrorIntegral_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b)
    (p : M) (W m A κ : ℝ) :
    let f := kernelPotential g K t T p
    let τ := T - t
    selfsimilarHeatErrorIntegral g K T p W m A κ t =
      (1 / m) * (∫ x, |perelmanDifferentialBracket (g t) τ f x - W|
        ∂conjugateKernelMeasure g K T p t) +
      (A / m) * (∫ x, |-τ * (normGradSqFun (g t) f x + metricScalarAt (g t) x) + f x - W|
        ∂conjugateKernelMeasure g K T p t) + κ * A ^ 2 := by
  let ν := conjugateKernelMeasure g K T p t
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  have hf := kernelPotential_contMDiff hK hat htT hTb p
  have hv : Continuous (fun x => |perelmanDifferentialBracket (g t) (T - t)
      (kernelPotential g K t T p) x - W|) :=
    ((perelmanDifferentialBracket_contMDiff (g t) (T - t) hf).continuous.sub continuous_const).abs
  have hw : Continuous (fun x => |-(T - t) *
      (normGradSqFun (g t) (kernelPotential g K t T p) x + metricScalarAt (g t) x) +
        kernelPotential g K t T p x - W|) :=
    (((continuous_const.mul ((normGradSqFun_contMDiff (g t) hf).continuous.add
      (metricScalar_smooth (g t)).continuous)).add hf.continuous).sub continuous_const).abs
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v ν :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  dsimp only [selfsimilarHeatErrorIntegral]
  erw [integral_add ((hi (hv.div_const m)).add (hi (continuous_const.mul hw)))
    (integrable_const (κ * A ^ 2)),
    integral_add (hi (hv.div_const m)) (hi (continuous_const.mul hw))]
  simp only [Pi.mul_apply, integral_div, integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul]
  dsimp only [ν]
  ring

/-- The actual error budget is continuous before the first pole for
arbitrary fixed coefficients. Therefore it is integrable on every
compact interior interval, without a separate time-integrability input. -/
theorem selfsimilarHeatErrorIntegral_continuousOn
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hcarrier : Ioo a T ⊆ J.carrier) (p : M) (W m A κ : ℝ) :
    ContinuousOn (selfsimilarHeatErrorIntegral S.base.metric K T p W m A κ) (Ioo a T) := by
  let f := fun t => kernelPotential S.base.metric K t T p
  let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
  let F₀ := fun t => ∫ x, |perelmanDifferentialBracket (S.base.metric t) (T - t) (f t) x - W| ∂ν t
  let F₄ := fun t => ∫ x, |-(T - t) * (normGradSqFun (S.base.metric t) (f t) x +
    metricScalarAt (S.base.metric t) x) + f t x - W| ∂ν t
  have h₀ : ContinuousOn F₀ (Ioo a T) := by
    have hh := integral_exp_kernelPotential_scalar_soliton_error_continuousOn
      S hS hK hg hTb hcarrier p W 0 0
    simpa only [zero_mul, sub_zero, Real.exp_zero, mul_one] using hh
  have h₄ : ContinuousOn F₄ (Ioo a T) := by
    have hh := integral_exp_kernelPotential_scalar_soliton_error_continuousOn
      S hS hK hg hTb hcarrier p W 2 0
    simp only [zero_mul, Real.exp_zero, mul_one] at hh
    apply hh.congr
    intro t _
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    unfold perelmanDifferentialBracket kernelSolitonTrace
    dsimp only [f]
    ring
  have hh : ContinuousOn (fun t => (1 / m) * F₀ t + (A / m) * F₄ t + κ * A ^ 2)
      (Ioo a T) := ((continuousOn_const.mul h₀).add (continuousOn_const.mul h₄)).add
        continuousOn_const
  apply hh.congr
  intro t ht
  exact selfsimilarHeatErrorIntegral_eq hK ht.1.le ht.2 hTb p W m A κ

end RicciFlow.Bamler.Structure
