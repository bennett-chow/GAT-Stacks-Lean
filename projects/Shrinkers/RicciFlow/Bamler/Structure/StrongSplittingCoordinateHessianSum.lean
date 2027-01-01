/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateHessianSmall
import RicciFlow.Analysis.Heat.Evolving.FiniteSumAbsoluteIntegral

/-! # Summed coordinate-weighted Hessian energy

The natural even-weight estimate is summed over both original coordinate
indices. Its n=0 case controls the Hessian remainder of the almost-radial
function in Bamler III `eq_nab2_q_computation`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All pairs of coordinates have a summed, integrable Hessian energy that
vanishes with delta; the radius and finite coordinate count remain explicit. -/
theorem IsStrongSplittingMap.coordinate_hessian_sum_energy_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ)
    (hsmall : δ ≤ (min ε (16 * (n + 1 : ℝ))⁻¹) ^ 2 / 2) :
    let F := fun t => ∫ x,
      (∑ i : Fin k, normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x)) *
        (∑ j : Fin k, y j t x ^ (2 * n + 2)) ∂conjugateKernelMeasure S.base.metric K T z t
    IntervalIntegrable F volume (splittingStart T ε r) (splittingEnd T ε r) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (k : ℝ) ^ 2 * Real.sqrt (2 * δ / ε) *
          Real.sqrt ((128 * (n + 1 : ℝ) * (2 * n + 3) / ε) *
            (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)) * r ^ (2 * n + 2) := by
  classical
  dsimp only
  let η := min ε (16 * (n + 1 : ℝ))⁻¹
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let H := fun (i : Fin k) t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let v := fun (j : Fin k) t x => y j t x ^ (2 * n + 2)
  let C := (128 * (n + 1 : ℝ) * (2 * n + 3) / ε) * (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)
  have hη0 : 0 < η := lt_min hε.1 (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hηsq, hηε, hε.1]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hHc (i : Fin k) : ContinuousOn (Function.uncurry (H i)) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc horder.1)
      hmetric (hS.smoothMetric.metricTensor_cont.mono (hsub.trans hcarrier)) (y i)
      ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have hvc (j : Fin k) : ContinuousOn (Function.uncurry (v j)) (Icc s d ×ˢ univ) :=
    (((hy.smooth j).mono (prod_mono hsub Subset.rfl)).continuousOn).pow _
  have hFc : ContinuousOn (fun p : ℝ × M => (∑ i, H i p.1 p.2) * (∑ j, v j p.1 p.2))
      (Icc s d ×ˢ univ) :=
    (continuousOn_finsetSum Finset.univ (fun i _ => hHc i)).mul
      (continuousOn_finsetSum Finset.univ (fun j _ => hvc j))
  have hFi := (hK.continuousOn_conjugate_moving_integral hg
    ((ha.trans hstart).trans_lt (horder.1.trans horder.2)) hTb z htime
    (fun t x => (∑ i, H i t x) * (∑ j, v j t x)) hFc).intervalIntegrable_of_Icc
      (μ := volume) horder.1.le
  refine ⟨hFi, ?_⟩
  let G := fun (a : Fin k × Fin k) t x => H a.1 t x * v a.2 t x
  have hGc (a : Fin k × Fin k) : ContinuousOn (Function.uncurry (G a)) (Icc s d ×ˢ univ) :=
    (hHc a.1).mul (hvc a.2)
  have hG0 (a : Fin k × Fin k) (t : ℝ) (x : M) : 0 ≤ G a t x := by
    apply mul_nonneg (normSq0S_nonneg _ _ _ _)
    dsimp only [v]
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have heq (t : ℝ) (x : M) : (∑ a : Fin k × Fin k, G a t x) =
      (∑ i, H i t x) * (∑ j, v j t x) := by
    simp only [G, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hsum := moving_absolute_integral_sum_mul_le hK hg (ha.trans hstart)
    horder.1.le horder.2 hTb z G hGc (fun _ => 1)
  simp only [abs_one, one_mul, abs_of_nonneg (hG0 _ _ _)] at hsum
  calc
    _ = ∫ t in s..d, ∫ x, |∑ a : Fin k × Fin k, G a t x| ∂ν t := by
      apply intervalIntegral.integral_congr
      intro t _
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← heq]
      exact (abs_of_nonneg (Finset.sum_nonneg (fun a _ => hG0 a t x))).symm
    _ ≤ ∑ a : Fin k × Fin k, ∫ t in s..d, ∫ x, G a t x ∂ν t := hsum
    _ ≤ ∑ _a : Fin k × Fin k, Real.sqrt (2 * δ / ε) * Real.sqrt C * r ^ (2 * n + 2) := by
      apply Finset.sum_le_sum
      intro a _
      exact hy.coordinate_hessian_energy_le_sqrt_delta hS hK hg ha hTb hflow hcarrier
        hδ hε hr n hsmall a.1 a.2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring

end RicciFlow.Bamler.Structure
