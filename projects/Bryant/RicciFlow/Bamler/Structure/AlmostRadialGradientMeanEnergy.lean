/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialGradientMeanBound
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Bamler.Structure.Splitting
import RicciFlow.Geometry.Operator.Hessian.SplittingTrace
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # Actual radial-gradient mean controlled by space-time errors

The time-integrated reduction in Bamler III `eq_nabq_8nk`. Hessian, diagonal
Gram and coordinate-weighted pairing errors remain actual integrals, not budgets.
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

/-- The actual radial-gradient mean defect is integrable and controlled by
the actual Hessian energy, diagonal Gram errors and weighted pairings. -/
theorem IsStrongSplittingMap.almostRadial_gradient_mean_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε) (hr : 0 < r) :
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let q := almostRadialPotential g K T r p y
    let Q := fun i t x => normGradSqFun (g t) (y i t) x
    let P := fun i t x => (g t).inner x (gradientFun (g t) (q t) x)
      (gradientFun (g t) (y i t) x)
    let D := fun t x => normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
        (differential1FormFun (I := I) (y j t) x).product
          (differential1FormFun (I := I) (y j t) x)))
    let A := fun f => ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x, f t x ∂ν t
    let F := fun t => |∫ x, normGradSqFun (g t) (q t) x -
      8 * (T - t) * ((Module.finrank ℝ E : ℝ) - (k : ℝ)) ∂ν t|
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        4 * (r ^ 2 / ε) * Real.sqrt ((Module.finrank ℝ E : ℝ) * (r ^ 2 / ε)) *
          Real.sqrt (A D) +
        8 * (r ^ 2 / ε) * ∑ i : Fin k, A (fun t x => |Q i t x - 1|) +
        2 * ∑ i : Fin k, A (fun t x => |y i t x| * |P i t x|) := by
  classical
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let U := r ^ 2 / ε
  let n := (Module.finrank ℝ E : ℝ)
  let ν := fun t => conjugateKernelMeasure g K T p t
  let q := almostRadialPotential g K T r p y
  let Q := fun i t x => normGradSqFun (g t) (y i t) x
  let P := fun i t x => (g t).inner x (gradientFun (g t) (q t) x)
    (gradientFun (g t) (y i t) x)
  let D := fun t x => normSq0S (g t) x 2
    (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
      (differential1FormFun (I := I) (y j t) x).product
        (differential1FormFun (I := I) (y j t) x)))
  let L := fun t x => laplacian (LeviCivita (g t)) (g t) (q t) x -
    2 * (n - ∑ i : Fin k, Q i t x)
  let G := fun i t x => |Q i t x - 1|
  let C := fun i t x => |y i t x| * |P i t x|
  let R := fun t => ∫ x, Real.sqrt (D t x) ∂ν t
  let F := fun t => |∫ x, normGradSqFun (g t) (q t) x -
    8 * (T - t) * (n - (k : ℝ)) ∂ν t|
  have hε0 := hε.1
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hU : 0 ≤ U := div_nonneg (sq_nonneg r) hε0.le
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsd : s ≤ d := ho.1.le
  have hD0 (t : ℝ) (x : M) : 0 ≤ D t x := normSq0S_nonneg _ _ _ _
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have hbefore : Icc s d ⊆ Ico a T := fun t ht => ⟨(htime ht).1, ht.2.trans_lt ho.2⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hq := almostRadialPotential_contMDiffOn hK hTb hbefore hys r p
  have hD : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    almostRadialPotential_hessian_error_sq_continuousOn S hS hK hg (ha.trans hstart)
      ho.1 ho.2 hTb (hsub.trans hcarrier) hys r p
  have hQ (i : Fin k) : ContinuousOn (Function.uncurry (Q i)) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := y i) hm (hys i)).continuousOn
  have hG (i : Fin k) : ContinuousOn (Function.uncurry (G i)) (Icc s d ×ˢ univ) :=
    ((hQ i).sub continuousOn_const).abs
  have hC (i : Fin k) : ContinuousOn (Function.uncurry (C i)) (Icc s d ×ˢ univ) :=
    (hys i).continuousOn.abs.mul
      (gradient_pairing_contMDiffOn_family g hm q (y i) hq (hys i)).continuousOn.abs
  have hL : ContinuousOn (Function.uncurry L) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed g hm hq).continuousOn.sub
      (continuousOn_const.mul (continuousOn_const.sub
        (continuousOn_finsetSum Finset.univ (fun i _ => hQ i))))
  have hfield : ContinuousOn
      (fun z : ℝ × M => normGradSqFun (g z.1) (q z.1) z.2 -
        8 * (T - z.1) * (n - (k : ℝ))) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := q) hm hq).continuousOn.sub
      ((continuousOn_const.mul (continuousOn_const.sub continuousOn_fst)).mul continuousOn_const)
  have hmov (f : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (ho.1.trans ho.2)) hTb p htime f hc
  have hFc : ContinuousOn F (Icc s d) :=
    (hmov (fun t x => normGradSqFun (g t) (q t) x -
      8 * (T - t) * (n - (k : ℝ))) hfield).abs
  have hRi := (hmov (fun t x => Real.sqrt (D t x)) hD.sqrt).intervalIntegrable_of_Icc
    (μ := volume) ho.1.le
  have hGi (i : Fin k) := (hmov (G i) (hG i)).intervalIntegrable_of_Icc (μ := volume) ho.1.le
  have hCi (i : Fin k) := (hmov (C i) (hC i)).intervalIntegrable_of_Icc (μ := volume) ho.1.le
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤
      (4 * U * Real.sqrt n) * R t + 8 * U * ∑ i, ∫ x, G i t x ∂ν t +
        2 * ∑ i, ∫ x, C i t x ∂ν t := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi (f : ℝ → M → ℝ)
        (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) : Integrable (f t) (ν t) :=
      (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hqs : ContMDiff I 𝓘(ℝ) ∞ (q t) := contMDiffOn_univ.mp
      (hq.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun x _ => ⟨ht, mem_univ x⟩))
    have hyslice (i : Fin k) : ContMDiff I 𝓘(ℝ) ∞ (y i t) := contMDiffOn_univ.mp
      ((hys i).comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun x _ => ⟨ht, mem_univ x⟩))
    have htrace (x : M) : |L t x| ≤ Real.sqrt n * Real.sqrt (D t x) := by
      have hh := Real.sqrt_le_sqrt
        (laplacian_splitting_defect_sq_le (g t) hqs (fun i => y i t) 2 x)
      change Real.sqrt (L t x ^ 2) ≤ Real.sqrt (n * D t x) at hh
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_mul hn] using hh
    have hmean : (∫ x, |L t x| ∂ν t) ≤ Real.sqrt n * R t := by
      have hh := integral_mono (hi (fun t x => |L t x|) hL.abs)
        ((hi (fun t x => Real.sqrt (D t x)) hD.sqrt).const_mul (Real.sqrt n)) htrace
      rwa [integral_const_mul] at hh
    have hτ : 0 ≤ T - t := sub_nonneg.mpr (htime ht).2
    have hτU : T - t ≤ U := by
      have hh := ht.1
      dsimp only [s, splittingStart] at hh
      dsimp only [U]
      rw [div_eq_mul_inv]
      linarith only [hh]
    have hbound := almostRadialPotential_gradient_mean_defect_abs_le
      hK hTb (hbefore ht) hyslice r p
    change F t ≤ 4 * (T - t) * (∫ x, |L t x| ∂ν t) +
      8 * (T - t) * ∑ i, ∫ x, G i t x ∂ν t + 2 * ∑ i, ∫ x, C i t x ∂ν t at hbound
    refine hbound.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
    · calc
        _ ≤ (4 * (T - t)) * (Real.sqrt n * R t) :=
          mul_le_mul_of_nonneg_left hmean (by positivity)
        _ ≤ (4 * U) * (Real.sqrt n * R t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτU (by norm_num))
            (mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg (fun _ => Real.sqrt_nonneg _)))
        _ = _ := by ring
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hτU (by norm_num))
        (Finset.sum_nonneg (fun i _ => integral_nonneg (fun x => abs_nonneg _)))
  have hsumI (f : Fin k → ℝ → ℝ) (hf : ∀ i, IntervalIntegrable (f i) volume s d) :
      IntervalIntegrable (fun t => ∑ i, f i t) volume s d := by
    have he : (∑ i, f i) = (fun t => ∑ i, f i t) := by ext t; simp
    rw [← he]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => hf i)
  have hGsum := hsumI (fun i t => ∫ x, G i t x ∂ν t) hGi
  have hCsum := hsumI (fun i t => ∫ x, C i t x ∂ν t) hCi
  have hb := intervalIntegral.integral_mono_on (μ := volume) ho.1.le
    (hFc.intervalIntegrable_of_Icc ho.1.le)
    (((hRi.const_mul (4 * U * Real.sqrt n)).add (hGsum.const_mul (8 * U))).add
      (hCsum.const_mul 2)) hp
  rw [intervalIntegral.integral_add
    ((hRi.const_mul (4 * U * Real.sqrt n)).add (hGsum.const_mul (8 * U)))
      (hCsum.const_mul 2),
    intervalIntegral.integral_add (hRi.const_mul (4 * U * Real.sqrt n))
      (hGsum.const_mul (8 * U))] at hb
  simp only [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ => hGi i),
    intervalIntegral.integral_finsetSum (fun i _ => hCi i)] at hb
  have hcs := (abs_product_time_integrable_and_le_sqrt_energies hK hg (ha.trans hstart)
    ho.1.le ho.2 hTb p (fun _ _ => 1) (fun t x => Real.sqrt (D t x))
    continuousOn_const hD.sqrt).2
  have hOne : (∫ t in s..d, ∫ _x : M, (1 : ℝ) ^ 2 ∂ν t) = d - s := by
    have heq : (∫ t in s..d, ∫ _x : M, (1 : ℝ) ^ 2 ∂ν t) = ∫ _t in s..d, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
      let : IsProbabilityMeasure (ν t) :=
        hK.isProbabilityMeasure_conjugate (htime ht').1 (htime ht').2 hTb p
      simp
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using heq
  simp only [one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hD0 _ _)] at hcs
  rw [hOne] at hcs
  have hlen : d - s ≤ U := by
    dsimp only [s, d, U, splittingStart, splittingEnd]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hRbound := hcs.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt hlen) (Real.sqrt_nonneg _))
  refine ⟨hFc.integrableOn_Icc, hb.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)⟩
  calc
    _ ≤ (4 * U * Real.sqrt n) *
        (Real.sqrt U * Real.sqrt (∫ t in s..d, ∫ x, D t x ∂ν t)) :=
      mul_le_mul_of_nonneg_left hRbound (by positivity)
    _ = _ := by rw [Real.sqrt_mul hn]; ring

end RicciFlow.Bamler.Structure
