/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPairingGradientBound
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Bamler.Structure.Splitting
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import RicciFlow.Geometry.Operator.Hessian.NormContinuity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # Actual radial-pairing gradient controlled by space-time energies

The Cauchy--Schwarz reduction in Bamler III `eq_nabq_nabyi_computation`.
Every integrand uses the actual q and original coordinates on their closed band.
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

/-- The first gradient moment of the actual radial pairing is integrable
and bounded by actual Hessian, gradient and Gram second time moments. -/
theorem IsStrongSplittingMap.almostRadial_pairing_gradient_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε) (hr : 0 < r) (i : Fin k) :
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let q := almostRadialPotential g K T r p y
    let P := fun t x => (g t).inner x (gradientFun (g t) (q t) x)
      (gradientFun (g t) (y i t) x)
    let D := fun t x => normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
        (differential1FormFun (I := I) (y j t) x).product
          (differential1FormFun (I := I) (y j t) x)))
    let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
    let Q := fun j t x => normGradSqFun (g t) (y j t) x
    let G := fun j t x => (g t).inner x (gradientFun (g t) (y j t) x)
      (gradientFun (g t) (y i t) x) - (if j = i then 1 else 0)
    let A := fun f => ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x, f t x ∂ν t
    let F := fun t => ∫ x, Real.sqrt (normGradSqFun (g t) (P t) x) ∂ν t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        Real.sqrt (A D) * Real.sqrt (A (Q i)) +
        Real.sqrt (A H) * Real.sqrt (A (fun t x => normGradSqFun (g t) (q t) x)) +
        2 * ∑ j : Fin k, Real.sqrt (A (fun t x => G j t x ^ 2)) * Real.sqrt (A (Q j)) := by
  classical
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let ν := fun t => conjugateKernelMeasure g K T p t
  let q := almostRadialPotential g K T r p y
  let P := fun t x => (g t).inner x (gradientFun (g t) (q t) x)
    (gradientFun (g t) (y i t) x)
  let D := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
      (differential1FormFun (I := I) (y j t) x).product
        (differential1FormFun (I := I) (y j t) x)))
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let Q := fun j t x => normGradSqFun (g t) (y j t) x
  let Qq := fun t x => normGradSqFun (g t) (q t) x
  let G := fun j t x => (g t).inner x (gradientFun (g t) (y j t) x)
    (gradientFun (g t) (y i t) x) - (if j = i then 1 else 0)
  let W := fun t x => Real.sqrt (normGradSqFun (g t) (P t) x)
  let U := fun t x => Real.sqrt (D t x) * Real.sqrt (Q i t x)
  let V := fun t x => Real.sqrt (H t x) * Real.sqrt (Qq t x)
  let C := fun j t x => |G j t x| * Real.sqrt (Q j t x)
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
  have hys (j : Fin k) := (hy.smooth j).mono (prod_mono hsub Subset.rfl)
  have hq := almostRadialPotential_contMDiffOn hK hTb hbefore hys r p
  have hP := gradient_pairing_contMDiffOn_family g hm _ _ hq (hys i)
  have hW : ContinuousOn (Function.uncurry W) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := P) hm hP).continuousOn.sqrt
  have hD : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    almostRadialPotential_hessian_error_sq_continuousOn S hS hK hg (ha.trans hstart)
      ho.1 ho.2 hTb (hsub.trans hcarrier) hys r p
  have hH : ContinuousOn (Function.uncurry H) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc ho.1) hm
      (hS.smoothMetric.metricTensor_cont.mono (hsub.trans hcarrier)) (y i) (hys i)
  have hQ (j : Fin k) : ContinuousOn (Function.uncurry (Q j)) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := y j) hm (hys j)).continuousOn
  have hQq : ContinuousOn (Function.uncurry Qq) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := q) hm hq).continuousOn
  have hG (j : Fin k) : ContinuousOn (Function.uncurry (G j)) (Icc s d ×ˢ univ) :=
    (gradient_pairing_contMDiffOn_family g hm (y j) (y i) (hys j) (hys i)).continuousOn.sub
      continuousOn_const
  have hU : ContinuousOn (Function.uncurry U) (Icc s d ×ˢ univ) := hD.sqrt.mul (hQ i).sqrt
  have hV : ContinuousOn (Function.uncurry V) (Icc s d ×ˢ univ) := hH.sqrt.mul hQq.sqrt
  have hC (j : Fin k) : ContinuousOn (Function.uncurry (C j)) (Icc s d ×ˢ univ) :=
    (hG j).abs.mul (hQ j).sqrt
  have hmov (f : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (ho.1.trans ho.2)) hTb p htime f hc
  have hUi := (hmov U hU).intervalIntegrable_of_Icc (μ := volume) ho.1.le
  have hVi := (hmov V hV).intervalIntegrable_of_Icc (μ := volume) ho.1.le
  have hCi (j : Fin k) := (hmov (C j) (hC j)).intervalIntegrable_of_Icc (μ := volume) ho.1.le
  have hFi := (hmov W hW).intervalIntegrable_of_Icc (μ := volume) ho.1.le
  have hp (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, W t x ∂ν t) ≤
      (∫ x, U t x ∂ν t) + (∫ x, V t x ∂ν t) + 2 * ∑ j, ∫ x, C j t x ∂ν t := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi (f : ℝ → M → ℝ)
        (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) : Integrable (f t) (ν t) :=
      (continuousOn_univ.mp (hc.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x _ => ⟨ht, mem_univ x⟩))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hySlice (j : Fin k) : ContMDiff I 𝓘(ℝ) ∞ (y j t) := contMDiffOn_univ.mp
      ((hys j).comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun x _ => ⟨ht, mem_univ x⟩))
    have hsum : Integrable (fun x => ∑ j, C j t x) (ν t) :=
      integrable_finsetSum Finset.univ (fun j _ => hi (C j) (hC j))
    have hUV : Integrable (fun x => U t x + V t x) (ν t) := (hi U hU).add (hi V hV)
    have hh := integral_mono (hi W hW)
      (hUV.add (hsum.const_mul 2))
      (fun x => almostRadialPotential_gradient_pairing_gradient_le hK hTb
        (hbefore ht) hySlice r p x i)
    simp only [Pi.add_apply] at hh
    rw [integral_add hUV (hsum.const_mul 2),
      integral_add (hi U hU) (hi V hV), integral_const_mul,
      integral_finsetSum _ (fun j _ => hi (C j) (hC j))] at hh
    exact hh
  have hsumI : IntervalIntegrable (fun t => ∑ j, ∫ x, C j t x ∂ν t) volume s d := by
    have he : (∑ j, (fun t => ∫ x, C j t x ∂ν t)) =
        (fun t => ∑ j, ∫ x, C j t x ∂ν t) := by ext t; simp
    rw [← he]
    exact IntervalIntegrable.sum Finset.univ (fun j _ => hCi j)
  have hb := intervalIntegral.integral_mono_on (μ := volume) ho.1.le hFi
    ((hUi.add hVi).add (hsumI.const_mul 2)) hp
  rw [intervalIntegral.integral_add (hUi.add hVi) (hsumI.const_mul 2),
    intervalIntegral.integral_add hUi hVi, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => hCi j)] at hb
  have hcs (u v : ℝ → M → ℝ)
      (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ))
      (hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ))
      (hu0 : ∀ t x, 0 ≤ u t x) (hv0 : ∀ t x, 0 ≤ v t x) :
      (∫ t in s..d, ∫ x, Real.sqrt (u t x) * Real.sqrt (v t x) ∂ν t) ≤
        Real.sqrt (∫ t in s..d, ∫ x, u t x ∂ν t) *
        Real.sqrt (∫ t in s..d, ∫ x, v t x ∂ν t) := by
    have hh := (abs_product_time_integrable_and_le_sqrt_energies hK hg
      (ha.trans hstart) ho.1.le ho.2 hTb p
      (fun t x => Real.sqrt (u t x)) (fun t x => Real.sqrt (v t x)) hu.sqrt hv.sqrt).2
    simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hu0 _ _),
      Real.sq_sqrt (hv0 _ _)] using hh
  refine ⟨(hmov W hW).integrableOn_Icc, hb.trans ?_⟩
  apply add_le_add
  · exact add_le_add
      (hcs D (Q i) hD (hQ i) (fun _ _ => normSq0S_nonneg _ _ _ _)
        (fun _ _ => normGradSqFun_nonneg _ _ _))
      (hcs H Qq hH hQq (fun _ _ => normSq0S_nonneg _ _ _ _)
        (fun _ _ => normGradSqFun_nonneg _ _ _))
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply Finset.sum_le_sum
    intro j _
    have hGsq : ContinuousOn (Function.uncurry (fun t x => G j t x ^ 2))
        (Icc s d ×ˢ univ) := (hG j).pow 2
    have hh := hcs (fun t x => G j t x ^ 2) (Q j) hGsq (hQ j)
      (fun _ _ => sq_nonneg _) (fun _ _ => normGradSqFun_nonneg _ _ _)
    simpa only [Real.sqrt_sq_eq_abs] using hh

end RicciFlow.Bamler.Structure
