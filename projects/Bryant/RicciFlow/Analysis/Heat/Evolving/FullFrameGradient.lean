/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.LinearAlgebra.BilinearForm.FullFrameError

/-! # First gradient moments controlled by a full family

A continuous Gram-error bound and space-time Cauchy--Schwarz control the
actual first gradient moment without introducing a bad-set indicator.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual first gradient moment is controlled by its pairings with a
full finite family and the family's integrated absolute Gram error. -/
theorem full_frame_gradient_l1_integrable_and_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (u : ℝ → M → ℝ) (y : ι → ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
      (Icc s d ×ˢ univ))
    (hdim : Fintype.card ι = Module.finrank ℝ E) (p : M) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let Q := fun t x => normGradSqFun (g t) (u t) x
    let P := fun i t x => (g t).inner x (gradientFun (g t) (u t) x)
      (gradientFun (g t) (y i t) x)
    let G := fun t x => ∑ i, ∑ j,
      |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
        (if i = j then 1 else 0)|
    let A := fun f => ∫ t in s..d, ∫ x, f t x ∂ν t
    let F := fun t => ∫ x, Real.sqrt (Q t x) ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ Real.sqrt 2 * ∑ i, A (fun t x => |P i t x|) +
        Real.sqrt (2 * A G) * Real.sqrt (A Q) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Q := fun t x => normGradSqFun (g t) (u t) x
  let P := fun i t x => (g t).inner x (gradientFun (g t) (u t) x)
    (gradientFun (g t) (y i t) x)
  let G := fun t x => ∑ i, ∑ j,
    |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
      (if i = j then 1 else 0)|
  let U := fun t x => Real.sqrt (2 * G t x)
  let V := fun t x => Real.sqrt (Q t x)
  let W := fun t x => |U t x * V t x|
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQ : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := u) hm hu).continuousOn
  have hP (i : ι) : ContinuousOn (Function.uncurry (P i)) (Icc s d ×ˢ univ) :=
    (gradient_pairing_contMDiffOn_family g hm u (y i) hu (hy i)).continuousOn
  have hG : ContinuousOn (Function.uncurry G) (Icc s d ×ˢ univ) :=
    continuousOn_finsetSum Finset.univ (fun i _ =>
      continuousOn_finsetSum Finset.univ (fun j _ =>
        ((gradient_pairing_contMDiffOn_family g hm (y i) (y j) (hy i) (hy j)).continuousOn.sub
          continuousOn_const).abs))
  have hG0 (t : ℝ) (x : M) : 0 ≤ G t x :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have hU : ContinuousOn (Function.uncurry U) (Icc s d ×ˢ univ) :=
    (continuousOn_const.mul hG).sqrt
  have hV : ContinuousOn (Function.uncurry V) (Icc s d ×ˢ univ) := hQ.sqrt
  have hW : ContinuousOn (Function.uncurry W) (Icc s d ×ˢ univ) := (hU.mul hV).abs
  have hmov (f : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime f hc
  have hVi := (hmov V hV).intervalIntegrable_of_Icc (μ := volume) hsd
  have hWi := (hmov W hW).intervalIntegrable_of_Icc (μ := volume) hsd
  have hPi (i : ι) := (hmov (fun t x => |P i t x|) (hP i).abs).intervalIntegrable_of_Icc
    (μ := volume) hsd
  have hsumI : IntervalIntegrable (fun t => ∑ i, ∫ x, |P i t x| ∂ν t) volume s d := by
    have he : (∑ i, (fun t => ∫ x, |P i t x| ∂ν t)) =
        (fun t => ∑ i, ∫ x, |P i t x| ∂ν t) := by ext t; simp
    rw [← he]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => hPi i)
  have hp (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, V t x ∂ν t) ≤
      Real.sqrt 2 * ∑ i, ∫ x, |P i t x| ∂ν t + ∫ x, W t x ∂ν t := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi (f : ℝ → M → ℝ)
        (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) : Integrable (f t) (ν t) :=
      (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum : Integrable (fun x => ∑ i, |P i t x|) (ν t) :=
      integrable_finsetSum Finset.univ (fun i _ => hi (fun t x => |P i t x|) (hP i).abs)
    have hpoint (x : M) : V t x ≤ Real.sqrt 2 * ∑ i, |P i t x| + W t x := by
      have hh := LinearMap.BilinForm.sqrt_apply_self_le_sum_abs_add_gram_error
        ((g t).inner x).toBilinForm (fun i => gradientFun (g t) (y i t) x)
        hdim (gradientFun (g t) (u t) x)
      have he : gradientFun (g t) (u t) x = gradFun (g t) (u t) x := rfl
      have hw : W t x = U t x * V t x :=
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      rw [hw]
      simpa only [ContinuousLinearMap.toBilinForm_apply, Q, P, G, U, V,
        normGradSqFun, he] using hh
    have hb := integral_mono (hi V hV) ((hsum.const_mul _).add (hi W hW)) hpoint
    simp only [Pi.add_apply] at hb
    rw [integral_add (hsum.const_mul _) (hi W hW), integral_const_mul,
      integral_finsetSum _ (fun i _ => hi (fun t x => |P i t x|) (hP i).abs)] at hb
    exact hb
  have hb := intervalIntegral.integral_mono_on (μ := volume) hsd hVi
    ((hsumI.const_mul _).add hWi) hp
  rw [intervalIntegral.integral_add (hsumI.const_mul _) hWi,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ => hPi i)] at hb
  have hcs := (abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd hdT hTb
    p U V hU hV).2
  have hUsq (t : ℝ) (x : M) : U t x ^ 2 = 2 * G t x :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (hG0 t x))
  have hVsq (t : ℝ) (x : M) : V t x ^ 2 = Q t x :=
    Real.sq_sqrt (normGradSqFun_nonneg _ _ _)
  simp_rw [hUsq, hVsq] at hcs
  simp only [integral_const_mul, intervalIntegral.integral_const_mul] at hcs
  exact ⟨(hmov V hV).integrableOn_Icc, hb.trans (add_le_add le_rfl hcs)⟩

end RicciFlow.Analysis.Heat.Evolving
