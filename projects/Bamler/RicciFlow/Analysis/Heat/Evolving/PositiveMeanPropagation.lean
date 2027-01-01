/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.MeanVariation
import RicciFlow.Analysis.Heat.Evolving.AbsoluteEnergyDefect
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # An actual positive average forces a lower bound at another time

The drift is averaged over the full interval [T-2τ,T-τ], so its mean
backward time is 3τ/2. All errors use the original closed outer band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Propagate the actual positive-part average to any anchor in the original
band. The actual heat residual and gradient defect control the loss, with
no prescribed sign for the drift coefficient or the anchor radius parameter. -/
theorem conjugate_mean_ge_positive_average_sub_errors
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T τ ρ c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hτ : 0 < τ) (hsτ : s ≤ T - 2 * τ) (hτd : T - τ ≤ d)
    (hρ : T - ρ ^ 2 ∈ Icc s d) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let B := ∫ t in s..d, ∫ x,
      |derivWithin (fun v => u v x) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (u t) x + c| ∂ν t
    let E := ∫ t in s..d, ∫ x,
      |normGradSqFun (g t) (u t) x - 4 * u t x| ∂ν t
    (τ⁻¹ * ∫ t in (T - 2 * τ)..(T - τ), ∫ x, max (u t x) 0 ∂ν t) -
      c * (3 * τ / 2 - ρ ^ 2) - B - (4 * τ)⁻¹ * E ≤
        ∫ x, u (T - ρ ^ 2) x ∂ν (T - ρ ^ 2) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let w := T - ρ ^ 2
  let l := T - 2 * τ
  let h := T - τ
  let v := fun t x => u t x - c * (T - t)
  let D := fun t x => |normGradSqFun (g t) (u t) x - 4 * u t x|
  let B := ∫ t in s..d, ∫ x,
    |derivWithin (fun z => u z x) (Icc s d) t -
      laplacian (LeviCivita (g t)) (g t) (u t) x + c| ∂ν t
  let E := ∫ t in s..d, ∫ x, D t x ∂ν t
  let m := fun t => ∫ x, u t x ∂ν t
  let P := fun t => ∫ x, max (u t x) 0 ∂ν t
  let e := fun t => ∫ x, D t x ∂ν t
  have hlh : l < h := by dsimp only [l, h]; linarith only [hτ]
  have hsd : s < d := hsτ.trans_lt (hlh.trans_le hτd)
  have hsub : Icc l h ⊆ Icc s d := Icc_subset_Icc hsτ hτd
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQ := contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := u) hm hu
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (hQ.continuousOn.sub (continuousOn_const.mul hu.continuousOn)).abs
  have hPc : ContinuousOn (Function.uncurry (fun t x => max (u t x) 0))
      (Icc s d ×ˢ univ) := hu.continuousOn.sup continuousOn_const
  have hmov (f : ℝ → M → ℝ)
      (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans hdT))
      hTb p htime f hf
  have hPi : IntervalIntegrable P volume l h :=
    ((hmov (fun t x => max (u t x) 0) hPc).mono hsub).intervalIntegrable_of_Icc hlh.le
  have hec : ContinuousOn e (Icc s d) := hmov D hDc
  have hei : IntervalIntegrable e volume s d := hec.intervalIntegrable_of_Icc hsd.le
  have heiSmall : IntervalIntegrable e volume l h :=
    (hec.mono hsub).intervalIntegrable_of_Icc hlh.le
  have hspace (f : ℝ → M → ℝ)
      (hf : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : Integrable (f t) (ν t) := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    exact (continuousOn_univ.mp (hf.uncurry_left t ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hus (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ) :=
    hu.sub (contMDiffOn_const.mul (contMDiffOn_const.sub contMDiffOn_fst))
  have hres (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      derivWithin (fun z => v z x) (Icc s d) t -
          laplacian (LeviCivita (g t)) (g t) (v t) x =
        derivWithin (fun z => u z x) (Icc s d) t -
          laplacian (LeviCivita (g t)) (g t) (u t) x + c := by
    have huc : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun z => u z x) (Icc s d) :=
      hu.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun z hz => ⟨hz, mem_univ x⟩)
    have hdu := (huc.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt
    have hdv := (hdu.sub (((hasDerivWithinAt_id t (Icc s d)).const_sub T).const_mul c)).derivWithin
      ((uniqueDiffOn_Icc hsd) t ht)
    change derivWithin (fun z => v z x) (Icc s d) t = _ at hdv
    rw [hdv]
    change _ - laplacian (LeviCivita (g t)) (g t) (fun z => u t z - c * (T - t)) x = _
    rw [laplacian_sub_const _ _ _ ((hus t ht).mdifferentiable (by simp))]
    ring
  have hmean (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, v t x ∂ν t) = m t - c * (T - t) := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    change (∫ x, u t x - c * (T - t) ∂ν t) = _
    rw [integral_sub (hspace u hu.continuousOn t ht) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hvariation (t : ℝ) (ht : t ∈ Icc s d) :
      m t + c * (t - w) - B ≤ m w := by
    have hh := abs_conjugate_integral_sub_le_heat_residual hK hg has hdT hTb p v hv ht hρ
    change |(∫ x, v t x ∂ν t) - ∫ x, v w x ∂ν w| ≤ _ at hh
    have heq : (∫ z in s..d, ∫ x,
        |derivWithin (fun z' => v z' x) (Icc s d) z -
          laplacian (LeviCivita (g z)) (g z) (v z) x| ∂ν z) = B := by
      apply intervalIntegral.integral_congr
      intro z hz
      have hz' : z ∈ Icc s d := by simpa only [uIcc_of_le hsd.le] using hz
      exact integral_congr_ae (Filter.Eventually.of_forall
        (fun x => congrArg abs (hres z hz' x)))
    rw [heq, hmean t ht, hmean w hρ] at hh
    have hl := (le_abs_self _).trans hh
    nlinarith only [hl]
  have hpositive (t : ℝ) (ht : t ∈ Icc s d) : P t ≤ m t + e t / 4 := by
    have hp (x : M) : max (u t x) 0 ≤ u t x + D t x / 4 := by
      have hQ0 := normGradSqFun_nonneg (g t) (u t) x
      have habs := le_abs_self (normGradSqFun (g t) (u t) x - 4 * u t x)
      apply max_le
      · dsimp only [D]
        linarith only [abs_nonneg (normGradSqFun (g t) (u t) x - 4 * u t x)]
      · dsimp only [D]
        linarith only [hQ0, habs]
    have hh := integral_mono (hspace _ hPc t ht)
      ((hspace u hu.continuousOn t ht).add ((hspace D hDc t ht).div_const 4)) hp
    change P t ≤ ∫ x, u t x + D t x / 4 ∂ν t at hh
    rw [integral_add (hspace u hu.continuousOn t ht) ((hspace D hDc t ht).div_const 4),
      integral_div] at hh
    exact hh
  have hrestrict : (∫ t in l..h, e t) ≤ E :=
    intervalIntegral.integral_mono_interval hsτ hlh.le hτd
      (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => abs_nonneg _))) hei
  have hconstant : IntervalIntegrable (fun _t : ℝ => m w + B) volume l h :=
    intervalIntegrable_const
  have hdrift : IntervalIntegrable (fun t : ℝ => c * (t - w)) volume l h :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hbound := intervalIntegral.integral_mono_on hlh.le hPi
    ((hconstant.sub hdrift).add (heiSmall.div_const 4)) (fun t ht => by
      have hh := hpositive t (hsub ht)
      have hm' := hvariation t (hsub ht)
      change P t ≤ (m w + B - c * (t - w)) + e t / 4
      linarith only [hh, hm'])
  change (∫ t in l..h, P t) ≤ ∫ t in l..h, (m w + B - c * (t - w)) + e t / 4 at hbound
  rw [intervalIntegral.integral_add (hconstant.sub hdrift) (heiSmall.div_const 4),
    intervalIntegral.integral_sub hconstant hdrift, intervalIntegral.integral_div,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ => w)
      (continuous_id.intervalIntegrable l h) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul] at hbound
  have hmoment : (∫ t in l..h, P t) ≤
      τ * (m w + B - c * (ρ ^ 2 - 3 * τ / 2)) + E / 4 := by
    have he := div_le_div_of_nonneg_right hrestrict (by norm_num : (0 : ℝ) ≤ 4)
    dsimp only [l, h, w] at hbound
    nlinarith only [hbound, he]
  change τ⁻¹ * (∫ t in l..h, P t) - c * (3 * τ / 2 - ρ ^ 2) - B - (4 * τ)⁻¹ * E ≤ m w
  have hdivide := div_le_div_of_nonneg_right hmoment hτ.le
  have heq : (τ * (m w + B - c * (ρ ^ 2 - 3 * τ / 2)) + E / 4) / τ =
      m w + B + c * (3 * τ / 2 - ρ ^ 2) + (4 * τ)⁻¹ * E := by
    field_simp [hτ.ne']
    ring
  rw [heq] at hdivide
  rw [div_eq_mul_inv, mul_comm (∫ t in l..h, P t)] at hdivide
  linarith only [hdivide]

end RicciFlow.Analysis.Heat.Evolving
