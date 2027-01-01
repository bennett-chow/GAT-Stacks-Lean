/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPairingPoincare
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Geometry.Operator.Hessian.GradientEnergyDefect
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # The actual radial energy defect reduced to its errors

Bamler III `eq_nabq2_4q_small_proof`: sharp first-moment Poincare and actual
Hessian/gradient energies, with both signed mean defects retained explicitly.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual absolute radial energy defect is integrable and controlled by
Hessian/gradient energies, weighted pairings and its two actual mean defects. -/
theorem IsStrongSplittingMap.almostRadial_energy_defect_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε) (hr : 0 < r) :
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let q := almostRadialPotential g K T r p y
    let Qq := fun t x => normGradSqFun (g t) (q t) x
    let Q := fun i t x => normGradSqFun (g t) (y i t) x
    let P := fun i t x => (g t).inner x (gradientFun (g t) (q t) x)
      (gradientFun (g t) (y i t) x)
    let D := fun t x => normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
        (differential1FormFun (I := I) (y j t) x).product
          (differential1FormFun (I := I) (y j t) x)))
    let A := fun f => ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x, f t x ∂ν t
    let B := fun t => 8 * (T - t) * ((Module.finrank ℝ E : ℝ) - (k : ℝ))
    let F := fun t => ∫ x, |Qq t x - 4 * q t x| ∂ν t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        Real.sqrt (Real.pi * (r ^ 2 / ε)) *
          (2 * Real.sqrt (A D) * Real.sqrt (A Qq) +
            4 * ∑ i : Fin k, A (fun t x => |P i t x| * Real.sqrt (Q i t x))) +
        (∫ t in (splittingStart T ε r)..(splittingEnd T ε r),
          |∫ x, Qq t x - B t ∂ν t|) +
        ∫ t in (splittingStart T ε r)..(splittingEnd T ε r),
          |∫ x, 4 * q t x - B t ∂ν t| := by
  classical
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let q := almostRadialPotential g K T r p y
  let Qq := fun t x => normGradSqFun (g t) (q t) x
  let Q := fun i t x => normGradSqFun (g t) (y i t) x
  let P := fun i t x => (g t).inner x (gradientFun (g t) (q t) x)
    (gradientFun (g t) (y i t) x)
  let D := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
      (differential1FormFun (I := I) (y j t) x).product
        (differential1FormFun (I := I) (y j t) x)))
  let V := fun t x => Qq t x - 4 * q t x
  let W := fun t x => Real.sqrt (normGradSqFun (g t) (V t) x)
  let U := fun t x => Real.sqrt (D t x) * Real.sqrt (Qq t x)
  let C := fun i t x => |P i t x| * Real.sqrt (Q i t x)
  let B := fun t => 8 * (T - t) * ((Module.finrank ℝ E : ℝ) - (k : ℝ))
  let B₁ := fun t x => Qq t x - B t
  let B₂ := fun t x => 4 * q t x - B t
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have hbefore : Icc s d ⊆ Ico a T := fun t ht => ⟨(htime ht).1, ht.2.trans_lt ho.2⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hq := almostRadialPotential_contMDiffOn hK hTb hbefore hys r p
  have hQq : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Qq)
      (Icc s d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := q) hm hq
  have hV : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry V)
      (Icc s d ×ˢ univ) := hQq.sub (contMDiffOn_const.mul hq)
  have hW : ContinuousOn (Function.uncurry W) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := V) hm hV).continuousOn.sqrt
  have hD : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    almostRadialPotential_hessian_error_sq_continuousOn S hS hK hg (ha.trans hstart)
      ho.1 ho.2 hTb (hsub.trans hcarrier) hys r p
  have hU : ContinuousOn (Function.uncurry U) (Icc s d ×ˢ univ) :=
    hD.sqrt.mul hQq.continuousOn.sqrt
  have hC (i : Fin k) : ContinuousOn (Function.uncurry (C i)) (Icc s d ×ˢ univ) :=
    (gradient_pairing_contMDiffOn_family g hm q (y i) hq (hys i)).continuousOn.abs.mul
      (contMDiffOn_gradient_energy_of_joint_metric_within_normed g
        (u := y i) hm (hys i)).continuousOn.sqrt
  have hB : ContinuousOn (fun z : ℝ × M => B z.1) (Icc s d ×ˢ univ) :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).mul continuousOn_const
  have hB₁ : ContinuousOn (Function.uncurry B₁) (Icc s d ×ˢ univ) :=
    hQq.continuousOn.sub hB
  have hB₂ : ContinuousOn (Function.uncurry B₂) (Icc s d ×ˢ univ) :=
    (continuousOn_const.mul hq.continuousOn).sub hB
  have hmov (f : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (ho.1.trans ho.2)) hTb p htime f hc
  have hWi := (hmov W hW).intervalIntegrable_of_Icc (μ := volume) ho.1.le
  have hUi := (hmov U hU).intervalIntegrable_of_Icc (μ := volume) ho.1.le
  have hCi (i : Fin k) := (hmov (C i) (hC i)).intervalIntegrable_of_Icc (μ := volume) ho.1.le
  have hp (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, W t x ∂ν t) ≤
      2 * (∫ x, U t x ∂ν t) + 4 * ∑ i, ∫ x, C i t x ∂ν t := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi (f : ℝ → M → ℝ)
        (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) : Integrable (f t) (ν t) :=
      (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hqs : ContMDiff I 𝓘(ℝ) ∞ (q t) := contMDiffOn_univ.mp
      (hq.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun x _ => ⟨ht, mem_univ x⟩))
    have hs : Integrable (fun x => ∑ i, C i t x) (ν t) :=
      integrable_finsetSum Finset.univ (fun i _ => hi (C i) (hC i))
    have hu : Integrable (fun x => 2 * U t x) (ν t) := (hi U hU).const_mul 2
    have hh := integral_mono (hi W hW) (hu.add (hs.const_mul 4)) (fun x => by
      change W t x ≤ 2 * U t x + 4 * ∑ i, C i t x
      dsimp only [W, V, U, C, Qq, Q, P, D]
      have he := sqrt_normGradSq_gradient_energy_sub_le_hessian_defect
        (g t) hqs (fun i => y i t) 2 x
      simpa only [show (2 : ℝ) * 2 = 4 by norm_num,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc] using he)
    simp only [Pi.add_apply] at hh
    rw [integral_add hu (hs.const_mul 4), integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ (fun i _ => hi (C i) (hC i))] at hh
    exact hh
  have hsumI : IntervalIntegrable (fun t => ∑ i, ∫ x, C i t x ∂ν t) volume s d := by
    have he : (∑ i, (fun t => ∫ x, C i t x ∂ν t)) =
        (fun t => ∑ i, ∫ x, C i t x ∂ν t) := by ext t; simp
    rw [← he]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => hCi i)
  have hgrad := intervalIntegral.integral_mono_on (μ := volume) ho.1.le hWi
    ((hUi.const_mul 2).add (hsumI.const_mul 4)) hp
  rw [intervalIntegral.integral_add (hUi.const_mul 2) (hsumI.const_mul 4)] at hgrad
  simp only [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ => hCi i)] at hgrad
  have hD0 (t : ℝ) (x : M) : 0 ≤ D t x := normSq0S_nonneg _ _ _ _
  have hQq0 (t : ℝ) (x : M) : 0 ≤ Qq t x := normGradSqFun_nonneg _ _ _
  have hcs := (abs_product_time_integrable_and_le_sqrt_energies hK hg (ha.trans hstart)
    ho.1.le ho.2 hTb p (fun t x => Real.sqrt (D t x)) (fun t x => Real.sqrt (Qq t x))
    hD.sqrt hQq.continuousOn.sqrt).2
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hD0 _ _), Real.sq_sqrt (hQq0 _ _)] at hcs
  have hgradBound : (∫ t in s..d, ∫ x, W t x ∂ν t) ≤
      2 * Real.sqrt (∫ t in s..d, ∫ x, D t x ∂ν t) *
        Real.sqrt (∫ t in s..d, ∫ x, Qq t x ∂ν t) +
      4 * ∑ i, ∫ t in s..d, ∫ x, C i t x ∂ν t := by
    apply hgrad.trans
    exact add_le_add (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
  have hM₁ := (hmov B₁ hB₁).abs.intervalIntegrable_of_Icc (μ := volume) ho.1.le
  have hM₂ := (hmov B₂ hB₂).abs.intervalIntegrable_of_Icc (μ := volume) ho.1.le
  have hMean := intervalIntegral.integral_mono_on (μ := volume) ho.1.le
    ((hmov V hV.continuousOn).abs.intervalIntegrable_of_Icc ho.1.le) (hM₁.add hM₂)
    (fun t ht => by
      let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
      have hi (f : ℝ → M → ℝ)
          (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
          Integrable (f t) (ν t) :=
        (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have he : (∫ x, V t x ∂ν t) = (∫ x, B₁ t x ∂ν t) - (∫ x, B₂ t x ∂ν t) := by
        rw [← integral_sub (hi B₁ hB₁) (hi B₂ hB₂)]
        apply integral_congr_ae
        filter_upwards with x
        dsimp only [V, B₁, B₂]
        ring
      rw [he]
      exact abs_sub _ _)
  rw [intervalIntegral.integral_add hM₁ hM₂] at hMean
  have hSR (t : ℝ) (ht : t ∈ Ioo s T) (x : M) (Z : TangentSpace I x) :
      -2 * ricciTensor (g t) x Z Z ≤ deriv (fun v => (g v).inner x Z Z) t := by
    have hh := metricDerivAt S hS ⟨t, hflow ⟨hstart.trans_lt ht.1, ht.2⟩⟩ x Z Z
    change HasDerivAt _ (-2 * metricRicciAt (g t) x (vec2 Z Z)) t at hh
    simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  have hpoincare := moving_l1_poincare_integrable_and_le hK hg (ha.trans hstart)
    ho.1.le ho.2 hTb V hV hSR p
  have he : T - s = r ^ 2 / ε := by dsimp only [s, splittingStart]; ring
  rw [he] at hpoincare
  refine ⟨hpoincare.1, hpoincare.2.trans ?_⟩
  have hb := add_le_add
    (mul_le_mul_of_nonneg_left hgradBound (Real.sqrt_nonneg (Real.pi * (r ^ 2 / ε)))) hMean
  simpa only [add_assoc] using hb

end RicciFlow.Bamler.Structure
