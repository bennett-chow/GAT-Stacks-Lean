/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateHessianEnergy
import RicciFlow.Bamler.Structure.StrongSplittingHessianEnergy
import RicciFlow.Analysis.Heat.Evolving.WeightedEnergyInterpolation

/-! # Small coordinate-weighted Hessian energy

The uniform doubled-coordinate-weight estimate and small unweighted Hessian
energy give a quantitative bound tending to zero with the splitting error.
This is the unweighted even-coordinate-power reduction in Bamler III
`eq_nab2_y_y_p_e_alph`, with the radius degree retained explicitly.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Even coordinate-weighted Hessian energy tends to zero with the splitting error,
uniformly in the radius after dividing by its displayed homogeneous degree. -/
theorem IsStrongSplittingMap.coordinate_hessian_energy_le_sqrt_delta
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ)
    (hsmall : δ ≤ (min ε (16 * (n + 1 : ℝ))⁻¹) ^ 2 / 2) (i j : Fin k) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x) *
        y j t x ^ (2 * n + 2) ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      Real.sqrt (2 * δ / ε) *
        Real.sqrt ((128 * (n + 1 : ℝ) * (2 * n + 3) / ε) *
          (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)) * r ^ (2 * n + 2) := by
  let η := min ε (16 * (n + 1 : ℝ))⁻¹
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let w := fun t x => y j t x ^ (2 * n + 2)
  let C := (128 * (n + 1 : ℝ) * (2 * n + 3) / ε) * (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)
  have hε0 := hε.1
  have hC : 0 ≤ C := by positivity
  have hη0 : 0 < η := lt_min hε.1 (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδε2 : δ ≤ ε / 2 := by linarith only [hsmall, hηsq, hηε]
  have hδε : δ ≤ ε := by linarith only [hδε2, hε0]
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
  have hHi := hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc horder.1)
    hmetric (hS.smoothMetric.metricTensor_cont.mono (hsub.trans hcarrier)) (y i)
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have hw := ((hy.smooth j).mono (prod_mono hsub Subset.rfl)).continuousOn.pow (2 * n + 2)
  have hH0 (t : ℝ) (x : M) : 0 ≤ H t x := normSq0S_nonneg _ _ _ _
  have hw0 (t : ℝ) (x : M) : 0 ≤ w t x := by
    dsimp only [w]
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hcs := (weighted_product_time_integrable_and_le_sqrt_energies hK hg
    (ha.trans hstart) horder.1.le horder.2 hTb z H w hHi hw
    (fun t _ x => hH0 t x) (fun t _ x => hw0 t x)).2
  have h0 := hy.hessian_energy_le_on_epsilon_band hS hK hg ha hTb
    (fun t ht => hflow ⟨ht.1, ht.2.trans (splitting_time_order hδ (hδε.trans_lt hε.2) hr).2⟩)
    hcarrier hδ hε hδε2 hr i
  have hindex : 8 * ((2 * n + 1 : ℕ) + 1 : ℝ) = 16 * (n + 1 : ℝ) := by
    push_cast
    ring
  have hh := hy.coordinate_hessian_energy_le hS hK hg ha hTb hflow hcarrier hδ hε hr
    (2 * n + 1) (by simpa only [hindex] using hsmall) i j
  have hpow (v : ℝ) : (v ^ (2 * n + 2)) ^ 2 = v ^ (2 * (2 * n + 1) + 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hcoeff : (64 * ((2 * n + 1 : ℕ) + 1 : ℝ) * ((2 * n + 1 : ℕ) + 2) / ε) *
      (16 * ((2 * n + 1 : ℕ) + 1 : ℝ) / ε) ^ (2 * n + 1) = C := by
    push_cast
    dsimp only [C]
    congr 1
    · ring
    · congr 1
      ring
  rw [hcoeff] at hh
  have hhigh : (∫ t in s..d, ∫ x, H t x * w t x ^ 2 ∂ν t) ≤
      C * (r ^ (2 * n + 2)) ^ 2 := by
    simpa only [H, w, hpow] using hh
  have hb := mul_le_mul (Real.sqrt_le_sqrt h0) (Real.sqrt_le_sqrt hhigh)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrad : 0 ≤ r ^ (2 * n + 2) := pow_nonneg hr.le _
  rw [Real.sqrt_mul hC, Real.sqrt_sq hrad] at hb
  exact hcs.trans (by simpa only [C, H, g, ν, s, d, mul_assoc] using hb)

end RicciFlow.Bamler.Structure
