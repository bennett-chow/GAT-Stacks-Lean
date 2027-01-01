/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingSecondTimeMoments
import RicciFlow.Bamler.Structure.StrongSplittingLaplacianEnergy

/-! # Time derivative of a squared strong splitting coordinate

Bamler III `eq_partialt_yi2`, on the original closed epsilon band at every
positive radius. Strict inclusion in the original open delta band justifies
the ambient time derivative at both epsilon faces.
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

/-- The actual time derivative of a squared coordinate has an integrable
kernel mean and the explicit r² bound, including both closed-band faces. -/
theorem IsStrongSplittingMap.coordinate_square_time_derivative_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ (min ε (1 / 2)) ^ 2 / 32) (i : Fin k) :
    let F := fun t => ∫ x, |deriv (fun s => y i s x ^ 2) t|
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        4 * Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * δ / ε) / ε * r ^ 2 := by
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let L := fun t => laplacian (LeviCivita (g t)) (g t) (y i t)
  let G := fun t => ∫ x, |y i t x * L t x| ∂ν t
  let F := fun t => ∫ x, |deriv (fun q => y i q x ^ 2) t| ∂ν t
  change IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤ _
  have hη0 : 0 < min ε (1 / 2) := lt_min hε.1 (by norm_num)
  have hη1 : min ε (1 / 2) < 1 := (min_le_left _ _).trans_lt hε.2
  have hηsq : (min ε (1 / 2)) ^ 2 ≤ min ε (1 / 2) := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδε : δ ≤ ε / 2 := by
    have hm := min_le_left ε (1 / 2)
    linarith only [hsmall, hηsq, hm, hε.1]
  have hδε' : δ < ε := by linarith only [hδε, hε.1]
  have hs : splittingStart T δ r < s :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 hδ).mpr hδε') (sq_pos_of_pos hr)) T
  have hd : d < splittingEnd T δ r :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right hδε' (sq_pos_of_pos hr)) T
  have hsubo : Icc s d ⊆ Ioo (splittingStart T δ r) (splittingEnd T δ r) :=
    fun t ht => ⟨hs.trans_le ht.1, ht.2.trans_lt hd⟩
  have hsub : Icc s d ⊆ Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    hsubo.trans Ioo_subset_Icc_self
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsd : s ≤ d := ho.1.le
  have hoδ := splitting_time_order (T := T) hδ (hδε'.trans hε.2) hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have hys := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hLc : ContinuousOn (Function.uncurry L) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed g hmetric hys).continuousOn
  have hderiv (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      deriv (fun q => y i q x ^ 2) t = 2 * y i t x * L t x := by
    have hh := (hy.heat i t (hsub ht) x).hasDerivAt
      (Icc_mem_nhds (hsubo ht).1 (hsubo ht).2)
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_def, sliceLaplacian, L, g]
      using (hh.pow 2).deriv
  have hp := abs_product_time_integrable_and_le_sqrt_energies hK hg (ha.trans hs.le)
    ho.1.le ho.2 hTb p (y i) L hys.continuousOn hLc
  have heq (t : ℝ) (ht : t ∈ Icc s d) : F t = 2 * G t := by
    dsimp only [F, G]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      change |deriv (fun q => y i q x ^ 2) t| = 2 * |y i t x * L t x|
      rw [hderiv t ht x, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hFi : IntegrableOn F (Icc s d) :=
    IntegrableOn.congr_fun (f := fun t => 2 * G t) (hp.1.const_mul 2)
      (fun t ht => (heq t ht).symm) measurableSet_Icc
  have hY := hy.coordinate_second_time_moment_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hδ hε hr hsmall i
  have hL := hy.laplacian_energy_integrable_and_le hS hK hg ha hTb
    ((Ioo_subset_Ioo le_rfl hoδ.2.le).trans hflow) hcarrier hδ hε hδε hr i
  have hroot : Real.sqrt (4 * r ^ 4 / ε ^ 2) = 2 * r ^ 2 / ε := by
    rw [show 4 * r ^ 4 / ε ^ 2 = (2 * r ^ 2 / ε) ^ 2 by ring,
      Real.sqrt_sq (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) hε.1.le)]
  refine ⟨hFi, ?_⟩
  calc
    (∫ t in s..d, F t) = ∫ t in s..d, 2 * G t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact heq t (by simpa only [uIcc_of_le hsd] using ht)
    _ = 2 * ∫ t in s..d, G t := intervalIntegral.integral_const_mul _ _
    _ ≤ 2 * (Real.sqrt (∫ t in s..d, ∫ x, y i t x ^ 2 ∂ν t) *
        Real.sqrt (∫ t in s..d, ∫ x, L t x ^ 2 ∂ν t)) :=
      mul_le_mul_of_nonneg_left hp.2 (by norm_num)
    _ ≤ 2 * (Real.sqrt (4 * r ^ 4 / ε ^ 2) *
        Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * δ / ε)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt hY.2) (Real.sqrt_le_sqrt hL.2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
    _ = 4 * Real.sqrt (2 * (Module.finrank ℝ E : ℝ) * δ / ε) / ε * r ^ 2 := by
      rw [hroot]
      ring

end RicciFlow.Bamler.Structure
