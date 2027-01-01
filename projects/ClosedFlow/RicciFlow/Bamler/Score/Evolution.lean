/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.EarlierCalculus
import RicciFlow.Analysis.Heat.Evolving.KernelDriftIntegral
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Operator.Gradient.InnerFamilyContinuity
import Mathlib.Analysis.Calculus.FDeriv.Extend
/-! # The actual Fisher scale equation and monotonicity

EntropyRevision iteration136, prop:fisher-scale (ER-SCORE-scale).
The same explicit K supplies the score, conjugate probability and Fisher form.
The pole and tangent vectors stay fixed. The signed equation needs no curvature
sign. Super-Ricci and the proved forward Poincare inequality give the sign and
monotonicity. Positive scale is essential; the physical initial-time boundary
is included using continuity and a derivative from within the scale interval.
No short-time derivative asymptotic, existence construction or pseudolocality
result is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open MeasureTheory DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Integral.Measure
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Metric
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (htb : t ≤ b)
include hK htb
/-- Earlier-time derivative of the actual mixed score moment. -/
theorem kernelScore_moment_earlier_hasDerivAt
    (hg : MetricFamilyLocallySmoothOn g a b) (hs : s ∈ Ioo a t)
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun r => ∫ y, kernelScore K t r x v y * kernelScore K t r x w y
      ∂conjugateKernelMeasure g K t x r)
      (2 * ∫ y, (g s).inner y (gradientFun (g s) (kernelScore K t s x v) y)
        (gradientFun (g s) (kernelScore K t s x w) y) ∂conjugateKernelMeasure g K t x s) s := by
  let := hK.isProbabilityMeasure_conjugate hs.1.le hs.2.le htb x
  have hvs := kernelScore_contMDiff hK hs.1.le hs.2 htb x v
  have hws := kernelScore_contMDiff hK hs.1.le hs.2 htb x w
  have hgv := gradientFun_smooth (g s) hvs
  have hgw := gradientFun_smooth (g s) hws
  have hinner := contMDiff_metric_inner (g s) ⟨_,hgv⟩ ⟨_,hgw⟩
  have hL1 : Integrable (fun y => (g s).inner y
      (gradientFun (g s) (kernelScore K t s x v) y)
      (gradientFun (g s) (kernelScore K t s x w) y)) (conjugateKernelMeasure g K t x s) :=
    hinner.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGreen := hK.conjugate_drift_integral htb hs.1.le hs.2 x
    (f := fun z => kernelScore K t s x v z * kernelScore K t s x w z) (hvs.mul hws)
  have hres (y : M) :
      deriv (fun r => kernelScore K t r x v y * kernelScore K t r x w y) s -
        laplacian (LeviCivita (g s)) (g s)
          (fun z => kernelScore K t s x v z * kernelScore K t s x w z) y =
      -2 * (laplacian (LeviCivita (g s)) (g s)
          (fun z => kernelScore K t s x v z * kernelScore K t s x w z) y +
        (g s).inner y (gradientFun (g s) (fun z => Real.log (K x t z s)) y)
          (gradientFun (g s) (fun z => kernelScore K t s x v z * kernelScore K t s x w z) y)) +
      2 * (g s).inner y (gradientFun (g s) (kernelScore K t s x v) y)
        (gradientFun (g s) (kernelScore K t s x w) y) := by
    have hd := (kernelScore_earlier_hasDerivAt hK htb hs x v y).mul
      (kernelScore_earlier_hasDerivAt hK htb hs x w y)
    simp only [Pi.mul_def] at hd
    rw [hd.deriv, laplacian_mul (LeviCivita (g s)) (g s)
      (hvs.mdifferentiable (by simp)) (hws.mdifferentiable (by simp))
      (hgv.mdifferentiable (by simp) y) (hgw.mdifferentiable (by simp) y)
      ((hvs.smul_section hgw).mdifferentiable (by simp) y)
      ((hws.smul_section hgv).mdifferentiable (by simp) y),
      gradientFun_mul (g s) (hvs.mdifferentiable (by simp) y) (hws.mdifferentiable (by simp) y)]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have h := kernelEvolution_moving_hasDerivAt hK hg (le_refl a) htb hs
    (fun r y => kernelScore K t r x v y * kernelScore K t r x w y)
    ((kernelScore_earlier_contMDiffOn hK htb x v).mul
      (kernelScore_earlier_contMDiffOn hK htb x w)) x
  rw [hK.kernelEvolution_eq_integral hs.1.le hs.2.le htb] at h
  simp_rw [hres] at h
  rw [integral_add (hGreen.1.const_mul _) (hL1.const_mul _),
    integral_const_mul, integral_const_mul, hGreen.2, mul_zero, zero_add] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
  exact (hK.kernelEvolution_eq_integral hr.1.le hr.2.le htb x _).symm

omit hK htb in
/-- The actual Fisher form as a scalar function of positive backward scale.
The pole and both tangent vectors are frozen before differentiation. -/
def kernelFisherScale (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (t : ℝ) (x : M) (v w : TangentSpace I x) (τ : ℝ) : ℝ :=
  2 * τ * ∫ y, kernelScore K t (t - τ) x v y * kernelScore K t (t - τ) x w y
    ∂conjugateKernelMeasure g K t x (t - τ)

omit [I.Boundaryless] in
/-- At a valid scale, this is exactly the canonical Fisher bilinear form. -/
theorem kernelFisherScale_eq {τ : ℝ} (hτ : τ ∈ Ioc 0 (t - a))
    (x : M) (v w : TangentSpace I x) :
    kernelFisherScale g K t x v w τ =
      kernelFisherForm hK (show a ≤ t - τ by linarith [hτ.2])
        (show t - τ < t by linarith [hτ.1]) htb x v w := by
  rw [kernelFisherForm_apply]
  unfold kernelFisherScale
  congr 1
  ring

/-- Exact signed Fisher scale equation, with no curvature sign assumption. -/
theorem kernelFisherScale_hasDerivAt
    (hg : MetricFamilyLocallySmoothOn g a b) {τ : ℝ} (hτ : τ ∈ Ioo 0 (t - a))
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt (kernelFisherScale g K t x v w)
      (kernelFisherScale g K t x v w τ / τ -
        4 * τ * ∫ y, (g (t - τ)).inner y
          (gradientFun (g (t - τ)) (kernelScore K t (t - τ) x v) y)
          (gradientFun (g (t - τ)) (kernelScore K t (t - τ) x w) y)
            ∂conjugateKernelMeasure g K t x (t - τ)) τ := by
  have hs : t - τ ∈ Ioo a t := by constructor <;> linarith [hτ.1,hτ.2]
  have ht : HasDerivAt (fun σ : ℝ => t - σ) (-1) τ := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using! (hasDerivAt_const τ t).sub (hasDerivAt_id τ)
  have h := (kernelScore_moment_earlier_hasDerivAt hK htb hg hs x v w).comp τ ht
  have hd := ((hasDerivAt_id τ).const_mul 2).mul h
  apply hd.congr_deriv
  dsimp only [kernelFisherScale, Function.comp_def, id_eq]
  field_simp [hτ.1.ne']
  ring

/-- Forward Poincare controls the actual initial score-gradient energy. -/
theorem kernelScore_moment_le_gradient
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (hst : s < t)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) (v : TangentSpace I x) :
    (∫ y, kernelScore K t s x v y * kernelScore K t s x v y
      ∂conjugateKernelMeasure g K t x s) ≤
      2 * (t - s) * ∫ y, (g s).inner y
        (gradientFun (g s) (kernelScore K t s x v) y)
        (gradientFun (g s) (kernelScore K t s x v) y) ∂conjugateKernelMeasure g K t x s := by
  have h := (kernelEvolution_two_poincare hK hg has hst htb
    (kernelScore K t s x v) (kernelScore_contMDiff hK has hst htb x v) hSR x).2
  rw [(kernelEvolution_frozen_score hK has hst htb x v).2.1] at h
  simpa only [pow_two] using h

/-- The scale derivative is a nonpositive quadratic form on the fixed tangent space. -/
theorem kernelFisherScale_deriv_nonpos
    (hg : MetricFamilyLocallySmoothOn g a b) {τ : ℝ} (hτ : τ ∈ Ioo 0 (t - a))
    (hSR : ∀ r ∈ Ioo (t - τ) t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) (v : TangentSpace I x) :
    deriv (kernelFisherScale g K t x v v) τ ≤ 0 := by
  rw [(kernelFisherScale_hasDerivAt hK htb hg hτ x v v).deriv]
  have h := kernelScore_moment_le_gradient hK htb hg
    (show a ≤ t - τ by linarith [hτ.2]) (show t - τ < t by linarith [hτ.1]) hSR x v
  have he : t - (t - τ) = τ := by ring
  rw [he] at h
  unfold kernelFisherScale
  have he' (z : ℝ) : 2 * τ * z / τ = 2 * z := by field_simp [hτ.1.ne']
  rw [he']
  linarith

/-- Fisher forms decrease with backward scale on the open physical scale interval. -/
theorem kernelFisherScale_antitoneOn
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo a t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) (v : TangentSpace I x) :
    AntitoneOn (kernelFisherScale g K t x v v) (Ioo 0 (t - a)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · intro τ hτ
    exact (kernelFisherScale_hasDerivAt hK htb hg hτ x v v).continuousAt.continuousWithinAt
  · intro τ hτ
    rw [interior_Ioo] at hτ
    exact (kernelFisherScale_hasDerivAt hK htb hg hτ x v v).differentiableAt.differentiableWithinAt
  · intro τ hτ
    rw [interior_Ioo] at hτ
    exact kernelFisherScale_deriv_nonpos hK htb hg hτ
      (fun r hr => hSR r ⟨by linarith [hτ.2,hr.1], hr.2⟩) x v

omit [I.Boundaryless] in
/-- Actual Fisher forms vary continuously up to the physical initial-time boundary. -/
theorem kernelFisherScale_continuousOn (hg : MetricFamilyLocallySmoothOn g a b)
    (hat : a < t) (x : M) (v w : TangentSpace I x) :
    ContinuousOn (kernelFisherScale g K t x v w) (Ioc 0 (t - a)) := by
  have hm := hK.continuousOn_conjugate_moving_integral hg hat htb x
    (J := Ico a t) Ico_subset_Icc_self
    (fun r y => kernelScore K t r x v y * kernelScore K t r x w y)
    ((kernelScore_earlier_contMDiffOn_Ico hK htb x v).continuousOn.mul
      (kernelScore_earlier_contMDiffOn_Ico hK htb x w).continuousOn)
  have htime : Continuous (fun r : ℝ => t - r) := continuous_const.sub continuous_id
  have hc := hm.comp htime.continuousOn
    (s := Ioc 0 (t - a)) (fun r hr => by constructor <;> linarith [hr.1,hr.2])
  exact (continuousOn_const.mul continuousOn_id).mul hc

/-- Actual mixed score-gradient expectations are continuous at the physical initial time. -/
theorem kernelScore_gradient_moment_continuousOn (hg : MetricFamilyLocallySmoothOn g a b)
    (hat : a < t) (x : M) (v w : TangentSpace I x) :
    ContinuousOn (fun s => ∫ y, (g s).inner y
      (gradientFun (g s) (kernelScore K t s x v) y)
      (gradientFun (g s) (kernelScore K t s x w) y) ∂conjugateKernelMeasure g K t x s) (Ico a t) :=
  hK.continuousOn_conjugate_moving_integral hg hat htb x Ico_subset_Icc_self _
    (gradient_inner_continuousOn_family g
      (hg.contMDiffOn.mono (fun _p hp => ⟨⟨hp.1.1,hp.1.2.le.trans htb⟩,hp.2⟩))
      (fun r => kernelScore K t r x v) (fun r => kernelScore K t r x w)
      (kernelScore_earlier_contMDiffOn_Ico hK htb x v)
      (kernelScore_earlier_contMDiffOn_Ico hK htb x w))

/-- The full physical scale derivative is taken within the scale interval at its outer boundary. -/
theorem kernelFisherScale_hasDerivWithinAt
    (hg : MetricFamilyLocallySmoothOn g a b) {τ : ℝ} (hτ : τ ∈ Ioc 0 (t - a))
    (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (kernelFisherScale g K t x v w)
      (kernelFisherScale g K t x v w τ / τ -
        4 * τ * ∫ y, (g (t - τ)).inner y
          (gradientFun (g (t - τ)) (kernelScore K t (t - τ) x v) y)
          (gradientFun (g (t - τ)) (kernelScore K t (t - τ) x w) y)
            ∂conjugateKernelMeasure g K t x (t - τ)) (Ioc 0 (t - a)) τ := by
  have hat : a < t := by linarith [hτ.1,hτ.2]
  rcases hτ.2.eq_or_lt with he | hlt
  · subst τ
    have hp : 0 < t - a := sub_pos.mpr hat
    let D : ℝ → ℝ := fun σ => kernelFisherScale g K t x v w σ / σ -
      4 * σ * ∫ y, (g (t - σ)).inner y
        (gradientFun (g (t - σ)) (kernelScore K t (t - σ) x v) y)
        (gradientFun (g (t - σ)) (kernelScore K t (t - σ) x w) y)
          ∂conjugateKernelMeasure g K t x (t - σ)
    have hF := kernelFisherScale_continuousOn hK htb hg hat x v w
    have htime : Continuous (fun r : ℝ => t - r) := continuous_const.sub continuous_id
    have hG := (kernelScore_gradient_moment_continuousOn hK htb hg hat x v w).comp
      htime.continuousOn (s := Ioc 0 (t - a))
      (fun r hr => by constructor <;> linarith [hr.1,hr.2])
    have hD : ContinuousOn D (Ioc 0 (t - a)) :=
      (hF.div continuousOn_id (fun _ hr => hr.1.ne')).sub
        ((continuousOn_const.mul continuousOn_id).mul hG)
    have hlim : Tendsto D (𝓝[<] (t - a)) (𝓝 (D (t - a))) :=
      (hD (t - a) ⟨hp,le_rfl⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [Ioo_mem_nhdsLT hp] with r hr
        exact ⟨hr.1,hr.2.le⟩)
    have hdl : Tendsto (deriv (kernelFisherScale g K t x v w))
        (𝓝[<] (t - a)) (𝓝 (D (t - a))) := by
      apply hlim.congr'
      filter_upwards [Ioo_mem_nhdsLT hp] with r hr
      exact (kernelFisherScale_hasDerivAt hK htb hg hr x v w).deriv.symm
    have hh := hasDerivWithinAt_Iic_of_tendsto_deriv
      (s := Ioo 0 (t - a))
      (fun r hr =>
        (kernelFisherScale_hasDerivAt hK htb hg hr x v w).differentiableAt.differentiableWithinAt)
      ((hF (t - a) ⟨hp,le_rfl⟩).mono Ioo_subset_Ioc_self) (Ioo_mem_nhdsLT hp) hdl
    exact hh.mono Ioc_subset_Iic_self
  · exact (kernelFisherScale_hasDerivAt hK htb hg ⟨hτ.1,hlt⟩ x v w).hasDerivWithinAt

/-- Fisher quadratic forms decrease on the entire physical positive-scale interval. -/
theorem kernelFisherScale_antitoneOn_Ioc (hg : MetricFamilyLocallySmoothOn g a b)
    (hat : a < t)
    (hSR : ∀ r ∈ Ioo a t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) (v : TangentSpace I x) :
    AntitoneOn (kernelFisherScale g K t x v v) (Ioc 0 (t - a)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    (kernelFisherScale_continuousOn hK htb hg hat x v v)
  · intro τ hτ
    rw [interior_Ioc] at hτ
    exact (kernelFisherScale_hasDerivAt hK htb hg hτ x v v).differentiableAt.differentiableWithinAt
  · intro τ hτ
    rw [interior_Ioc] at hτ
    exact kernelFisherScale_deriv_nonpos hK htb hg hτ
      (fun r hr => hSR r ⟨by linarith [hτ.2,hr.1],hr.2⟩) x v

/-- The scale derivative is a nonpositive quadratic form on the fixed tangent space. -/
theorem kernelFisherScale_derivWithin_nonpos
    (hg : MetricFamilyLocallySmoothOn g a b) {τ : ℝ} (hτ : τ ∈ Ioc 0 (t - a))
    (hSR : ∀ r ∈ Ioo (t - τ) t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x : M) (v : TangentSpace I x) :
    derivWithin (kernelFisherScale g K t x v v) (Ioc 0 (t - a)) τ ≤ 0 := by
  rw [(kernelFisherScale_hasDerivWithinAt hK htb hg hτ x v v).derivWithin
    (uniqueDiffOn_Ioc 0 (t - a) τ hτ)]
  have h := kernelScore_moment_le_gradient hK htb hg
    (show a ≤ t - τ by linarith [hτ.2]) (show t - τ < t by linarith [hτ.1]) hSR x v
  have he : t - (t - τ) = τ := by ring
  rw [he] at h
  unfold kernelFisherScale
  have he' (z : ℝ) : 2 * τ * z / τ = 2 * z := by field_simp [hτ.1.ne']
  rw [he']
  linarith


end RicciFlow.Bamler.Score
