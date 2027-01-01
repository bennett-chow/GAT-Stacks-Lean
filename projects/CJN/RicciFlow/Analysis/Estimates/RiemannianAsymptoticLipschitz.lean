/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.AsymptoticLipschitz
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound

/-! The local metric slope of a smooth scalar function is its actual Riemannian
gradient norm. Local path estimates avoid completeness and dimension restrictions.
The extended nonnegative integral identity retains possible infinite energy. -/

noncomputable section
open Set Metric Filter Bundle Manifold
open scoped NNReal ENNReal Manifold ContDiff Topology
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A neighborhood Lipschitz bound in the actual metric controls the classical
Riemannian gradient at its center. Extension preserves the local function germ. -/
theorem sqrt_normGradSq_le_of_lipschitzOn_nhds
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} {x : M} {U : Set M} (hU : U ∈ 𝓝 x)
    {L : ℝ≥0} (hf : LipschitzOnWith L f U) :
    Real.sqrt (normGradSqFun g f x) ≤ L := by
  obtain ⟨v, hv, hveq⟩ := hf.extend_real
  have heq : v =ᶠ[𝓝 x] f := by
    filter_upwards [hU] with y hy
    exact (hveq hy).symm
  have hgrad : gradFun g v x = gradFun g f x := by
    simp only [gradFun_def]
    rw [heq.mfderiv_eq]
    rfl
  have hbound := grad_norm_le_lip_all g (fun y z => by simpa only [← hmetric] using hv y z)
    (x := x)
  simpa only [normGradSqFun_def, hgrad] using hbound

/-- The classical derivative-based gradient is bounded by the metric local
asymptotic Lipschitz constant, with no smoothness premise. -/
theorem ofReal_sqrt_normGradSq_le_asymptoticLipschitz
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (f : M → ℝ) (x : M) :
    ENNReal.ofReal (Real.sqrt (normGradSqFun g f x)) ≤ Metric.asymptoticLipschitz f x := by
  apply le_iInf fun r => le_iInf fun hr => le_iInf fun K => le_iInf fun hK => ?_
  exact ENNReal.ofReal_le_coe.mpr
    (sqrt_normGradSq_le_of_lipschitzOn_nhds g hmetric (Metric.ball_mem_nhds x hr) hK)

/-- Actual derivative energy is bounded by the unrelaxed metric slope energy.
No integrability assumption is required for these nonnegative integrals. -/
theorem lintegral_normGradSq_le_lintegral_asymptoticLipschitz_sq
    [MeasurableSpace M] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (f : M → ℝ) (μ : MeasureTheory.Measure M) :
    (∫⁻ x, ENNReal.ofReal (normGradSqFun g f x) ∂μ) ≤
      ∫⁻ x, Metric.asymptoticLipschitz f x ^ 2 ∂μ := by
  apply MeasureTheory.lintegral_mono
  intro x
  have h := pow_le_pow_left' (ofReal_sqrt_normGradSq_le_asymptoticLipschitz g hmetric f x) 2
  rwa [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (normGradSqFun_nonneg g f x)] at h

/-- Every strict bound above the gradient norm is a Lipschitz bound on a
sufficiently small actual metric ball. -/
theorem exists_lipschitzOn_ball_of_sqrt_normGradSq_lt
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M)
    {c : ℝ} (hc : Real.sqrt (normGradSqFun g f x) < c) :
    ∃ r > 0, ∃ K : ℝ≥0, (K : ℝ) < c ∧ LipschitzOnWith K f (Metric.ball x r) := by
  let k := (Real.sqrt (normGradSqFun g f x) + c) / 2
  have hk0 : 0 ≤ k := by dsimp only [k]; linarith [Real.sqrt_nonneg (normGradSqFun g f x)]
  let K : ℝ≥0 := ⟨k, hk0⟩
  have hsk : Real.sqrt (normGradSqFun g f x) < K := by change _ < k; dsimp only [k]; linarith
  have hkc : (K : ℝ) < c := by change k < c; dsimp only [k]; linarith
  have hcont : Continuous (fun y => Real.sqrt (normGradSqFun g f y)) :=
    Real.continuous_sqrt.comp (normGradSqFun_continuous g hf)
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (Iio_mem_nhds hsk))
  refine ⟨ρ / 4, by positivity, K, hkc, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have hyx : dist y x < ρ / 4 := hy
  have hzx : dist z x < ρ / 4 := hz
  have hdyz : dist y z < ρ / 2 := by
    have ht := dist_triangle y x z
    rw [dist_comm x z] at ht
    linarith only [ht, hyx, hzx]
  have hbound (w : M) (hw : riemannianEDistOf g y w < ENNReal.ofReal (ρ / 2))
      (v : TangentSpace I w) :
      |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) f w v)| ≤ (K : ℝ) * Real.sqrt (g.inner w v v) := by
    have hwy : dist w y < ρ / 2 := by
      rw [← hmetric, edist_dist, dist_comm y w,
        ENNReal.ofReal_lt_ofReal_iff (half_pos hρ)] at hw
      exact hw
    have hwx : w ∈ Metric.ball x ρ := by
      have ht := dist_triangle w y x
      change dist w x < ρ
      linarith only [ht, hwy, hyx, hρ]
    have hgrad := (hρball hwx).le
    rw [← inner_gradFun g f w v]
    exact (abs_inner_le_sqrt_mul_sqrt g w (gradFun g f w) v).trans
      (mul_le_mul_of_nonneg_right hgrad (Real.sqrt_nonneg _))
  have hb := Geometry.abs_sub_le_mul_of_mfderiv_bound_on_ball g
    (hf.of_le (by simp)) y K.coe_nonneg hbound dist_nonneg hdyz
    (y := z) (by rw [← hmetric, edist_dist])
  simpa only [Real.dist_eq, abs_sub_comm] using hb

/-- On a smooth Riemannian member, the actual asymptotic Lipschitz
constant of a smooth scalar function equals its classical gradient norm. -/
theorem asymptoticLipschitz_eq_sqrt_normGradSq
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    Metric.asymptoticLipschitz f x = ENNReal.ofReal (Real.sqrt (normGradSqFun g f x)) := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _hfin
    have hεreal : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨r, hr, K, hK, hLip⟩ :=
      exists_lipschitzOn_ball_of_sqrt_normGradSq_lt g hmetric hf x
        (show Real.sqrt (normGradSqFun g f x) <
          Real.sqrt (normGradSqFun g f x) + (ε : ℝ) by linarith)
    have hh := Metric.asymptoticLipschitz_le_of_lipschitzOn hr hLip
    have hk := ENNReal.ofReal_le_ofReal hK.le
    rw [ENNReal.ofReal_coe_nnreal] at hk
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) hεreal.le,
      ENNReal.ofReal_coe_nnreal] at hk
    exact hh.trans hk
  · exact ofReal_sqrt_normGradSq_le_asymptoticLipschitz g hmetric f x

/-- The unrelaxed metric slope energy of a smooth function is its actual
Riemannian gradient energy, for every measure on the member. Both sides may
be infinite; no integrability is hidden in a totalized real integral. -/
theorem lintegral_asymptoticLipschitz_sq_eq_lintegral_normGradSq
    [MeasurableSpace M] (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (μ : MeasureTheory.Measure M) :
    (∫⁻ x, Metric.asymptoticLipschitz f x ^ 2 ∂μ) =
      ∫⁻ x, ENNReal.ofReal (normGradSqFun g f x) ∂μ := by
  apply MeasureTheory.lintegral_congr
  intro x
  rw [asymptoticLipschitz_eq_sqrt_normGradSq g hmetric hf x,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (normGradSqFun_nonneg g f x)]

end RicciFlow.Analysis.Estimates
