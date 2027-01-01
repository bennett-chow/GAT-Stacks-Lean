/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingDiagonalWeightedHessian
import RicciFlow.Bamler.Structure.StrongSplittingMixedWeightedGradientMoments
import RicciFlow.Bamler.Entropy.ConjugateHeatWeightedMixedGradientPowers

/-! # Uniform mixed exponential Hessian energies

The mixed natural-power case of Bamler III, arXiv:2009.03243v2,
`Prop_properties_splitting_map`, `eq_nab2yypealphC`. Original-band weighted
mixed dissipation, uniform diagonal energies and weighted gradient moments
give a bound depending only on dimension, epsilon and natural degree.
-/

set_option autoImplicit false
noncomputable section

namespace RicciFlow.Bamler.Structure

private theorem weighted_time_coefficient_le {N α η r : ℝ}
    (hN : 0 ≤ N) (hα : α ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) (hr : 0 < r) :
    (α * (N / (2 * (η * r ^ 2)) + 5 * N * η / r ^ 2)) * (r ^ 2 / η) ≤
      6 * N / η ^ 2 := by
  have hηsq : η ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1), hη1]
  have hf : α * (1 + 10 * η ^ 2) ≤ 12 :=
    (mul_le_mul_of_nonneg_right hα (by positivity)).trans (by nlinarith only [hηsq])
  calc
    _ = (α * (1 + 10 * η ^ 2)) * N / (2 * η ^ 2) := by
      field_simp
      ring
    _ ≤ 12 * N / (2 * η ^ 2) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf hN) (by positivity)
    _ = _ := by ring

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform mixed exponentially weighted Hessian energy for every coordinate pair. -/
theorem IsStrongSplittingMap.mixed_gradient_exp_hessian_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ)
    (hsmall : δ ≤ (min ε (8 * (n + 2 : ℝ))⁻¹) ^ 2 / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (i j : Fin k) :
    let η := min ε (8 * (n + 2 : ℝ))⁻¹
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x) *
        normGradSqFun (S.base.metric t) (y j t) x ^ (n + 2) *
        Real.exp (α * kernelPotential S.base.metric K t T z x)
        ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      ((2 : ℝ) ^ (n + 3) + 4 * (n + 2 : ℝ) * (2 ^ 2 + 2 ^ (2 * n + 4))) *
        Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ))) *
        (1 + 6 * (Module.finrank ℝ E : ℝ) / η ^ 2) / 2 := by
  let η := min ε (8 * (n + 2 : ℝ))⁻¹
  let s := splittingStart T η r
  let d := splittingEnd T η r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let Q := fun t => normGradSqFun (g t) (y i t)
  let P := fun t => normGradSqFun (g t) (y j t)
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let JH := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y j t) x)
  let w := fun t x => Real.exp (α * kernelPotential g K t T z x)
  let F := fun t => ∫ x, Q t x * P t x ^ (n + 2) * w t x ∂ν t
  let G := fun t => ∫ x, H t x * P t x ^ (n + 2) * w t x ∂ν t
  let G2 := fun t => ∫ x, Q t x * P t x ^ (n + 1) * JH t x * w t x ∂ν t
  let D1 := fun t => ∫ x, H t x * Q t x * w t x ∂ν t
  let D2 := fun t => ∫ x, JH t x * P t x ^ (2 * n + 3) * w t x ∂ν t
  let N : ℝ := Module.finrank ℝ E
  let D := Real.sqrt (Real.exp (11 * N))
  let A := (1 + δ) ^ (n + 3) * D
  let W := 1 + 6 * N / η ^ 2
  let B := 5 * N * η / r ^ 2
  let L := α * (N / (2 * (T - d)) + B)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hη0 : 0 < η := lt_min hε.1 (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδhalf : δ ≤ η / 2 := by linarith only [hsmall, hηsq]
  have hδη : δ ≤ η := by linarith only [hδhalf, hη0]
  have hδ1 : δ < 1 := hδη.trans_lt hη1
  have hαone : α ≤ 1 := by linarith only [hα.2]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδη) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδη (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have hsubi := Ioo_subset_Ioo hstart hend
  have horder := splitting_time_order (T := T) hη0 hη1 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  let R := Real.sqrt (r ^ 2 / η)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = r ^ 2 / η := Real.sq_sqrt (by positivity)
  have hinv : 2 / η ≤ δ⁻¹ := by
    have hh := inv_anti₀ hδ hδhalf
    convert hh using 1
    ring
  have houter : a ≤ T - 2 * R ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
    rw [hR2]
    dsimp only [splittingStart] at ha
    have he : (2 / η) * r ^ 2 = 2 * (r ^ 2 / η) := by ring
    rw [he] at hh
    linarith only [ha, hh]
  have hscalar (t : ℝ) (ht : t ∈ Ioo s d) (x : M) : -B ≤ metricScalarAt (g t) x := by
    have hinner : t ∈ Ico (T - (19 / 10) * R ^ 2) T := by
      refine ⟨?_, ht.2.trans horder.2⟩
      rw [hR2]
      have htlow : T - r ^ 2 / η ≤ t := by
        have hh := ht.1.le
        dsimp only [s, splittingStart] at hh
        convert hh using 1
        ring
      nlinarith only [htlow, div_nonneg (sq_nonneg r) hη0.le]
    have hh := scalar_curvature_ge_on_inner_slab S hS hflow hcarrier houter hRpos hinner x
    rw [hR2] at hh
    have heq : -5 * N / (r ^ 2 / η) = -B := by dsimp only [B]; field_simp
    change -5 * N / (r ^ 2 / η) ≤ metricScalarAt (g t) x at hh
    rwa [heq] at hh
  have he := conjugate_heat_mixed_gradient_power_exp_energy_integrable_and_le S hS hK hg
    (ha.trans hstart) horder.1.le horder.2 hTb hflow (htime.trans hcarrier) z (y i) (y j)
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
    ((hy.smooth j).mono (prod_mono hsub Subset.rfl))
    (fun t ht x => (hy.heat i t (hsub (Ioo_subset_Icc_self ht)) x).hasDerivAt
      (Icc_mem_nhds (hsubi ht).1 (hsubi ht).2))
    (fun t ht x => (hy.heat j t (hsub (Ioo_subset_Icc_self ht)) x).hasDerivAt
      (Icc_mem_nhds (hsubi ht).1 (hsubi ht).2)) n α B ⟨hα.1, hαone⟩ hscalar
  change IntervalIntegrable G volume s d ∧ IntervalIntegrable G2 volume s d ∧
    2 * (∫ t in s..d, G t) + 2 * (n + 2 : ℝ) * (∫ t in s..d, G2 t) ≤
      F s - F d + 4 * (n + 2 : ℝ) * ((∫ t in s..d, D1 t) + (∫ t in s..d, D2 t)) +
        L * (∫ t in s..d, F t) at he
  have hp : 8 * (n + 2 : ℝ) ≤ η⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hη0 (min_le_right ε (8 * (n + 2 : ℝ))⁻¹)
  have hmp : 8 * ((n + 2 : ℕ) : ℝ) ≤ η⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hp
  have hFs : F s ≤ A := hy.mixed_gradient_energy_exp_moment_le_on_epsilon_band hS hK hg
    ha hTb hflow hcarrier hδ ⟨hη0, hη1⟩ hsmall hr ⟨le_rfl, horder.1.le⟩
    (by omega) hmp hα i j
  have hFt := (hy.mixed_gradient_energy_exp_moment_time_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hδ ⟨hη0, hη1⟩ hsmall hr (by omega : 1 ≤ n + 2) hmp hα i j).2
  change (∫ t in s..d, F t) ≤ r ^ 2 / η * A at hFt
  have hFd0 : 0 ≤ F d := integral_nonneg (fun x => mul_nonneg
    (mul_nonneg (normGradSqFun_nonneg _ _ _)
      (pow_nonneg (normGradSqFun_nonneg _ _ _) _)) (Real.exp_pos _).le)
  have hA0 : 0 ≤ A := mul_nonneg (pow_nonneg (by linarith only [hδ]) _) (Real.sqrt_nonneg _)
  have hW0 : 0 ≤ W := by dsimp only [W]; positivity
  have hTd : T - d = η * r ^ 2 := by dsimp only [d, splittingEnd]; ring
  have hL0 : 0 ≤ L := by
    dsimp only [L, B]
    rw [hTd]
    exact mul_nonneg hα.1 (add_nonneg (by positivity) (by positivity))
  have hcoef : L * (r ^ 2 / η) ≤ 6 * N / η ^ 2 := by
    dsimp only [L, B]
    rw [hTd]
    exact weighted_time_coefficient_le hN hαone hη0 hη1.le hr
  have hcap1 : min η (4 * (1 + 1 : ℝ))⁻¹ = η := by
    apply min_eq_left
    exact (min_le_right ε _).trans
      (inv_anti₀ (by norm_num) (by nlinarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hecap : (4 * ((2 * n + 3 : ℕ) + 1 : ℝ))⁻¹ = (8 * (n + 2 : ℝ))⁻¹ := by
    congr 1
    push_cast
    ring
  have hcap2 : min η (4 * ((2 * n + 3 : ℕ) + 1 : ℝ))⁻¹ = η := by
    rw [hecap]
    exact min_eq_left (min_le_right ε _)
  have hD1 : (∫ t in s..d, D1 t) ≤ (2 : ℝ) ^ 2 * D * W := by
    have hh := hy.diagonal_gradient_exp_hessian_energy_le hS hK hg ha hTb hflow hcarrier
      hδ ⟨hη0, hη1⟩ hr 1 (by simpa only [Nat.cast_one, hcap1] using hsmall) hα i
    simp only [hcap1, pow_one, Nat.cast_one] at hh
    change (∫ t in s..d, D1 t) ≤ (2 : ℝ) ^ 2 * D * W / (2 * (1 + 1 : ℝ)) at hh
    exact hh.trans (div_le_self (by positivity) (by norm_num))
  have hD2 : (∫ t in s..d, D2 t) ≤ (2 : ℝ) ^ (2 * n + 4) * D * W := by
    have hh := hy.diagonal_gradient_exp_hessian_energy_le hS hK hg ha hTb hflow hcarrier
      hδ ⟨hη0, hη1⟩ hr (2 * n + 3) (by simpa only [hcap2] using hsmall) hα j
    simp only [hcap2] at hh
    change (∫ t in s..d, D2 t) ≤ (2 : ℝ) ^ (2 * n + 4) * D * W /
      (2 * ((2 * n + 3 : ℕ) + 1 : ℝ)) at hh
    exact hh.trans (div_le_self (by positivity) (by
      push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hG20 : 0 ≤ ∫ t in s..d, G2 t := intervalIntegral.integral_nonneg horder.1.le
    (fun t _ => integral_nonneg (fun x => mul_nonneg
      (mul_nonneg (mul_nonneg (normGradSqFun_nonneg _ _ _)
        (pow_nonneg (normGradSqFun_nonneg _ _ _) _)) (normSq0S_nonneg _ _ _ _))
      (Real.exp_pos _).le))
  have hb : 2 * (∫ t in s..d, G t) ≤
      A * W + 4 * (n + 2 : ℝ) * (((2 : ℝ) ^ 2 + 2 ^ (2 * n + 4)) * D * W) := by
    have hdrop : 2 * (∫ t in s..d, G t) ≤ F s - F d +
        4 * (n + 2 : ℝ) * ((∫ t in s..d, D1 t) + (∫ t in s..d, D2 t)) +
        L * (∫ t in s..d, F t) := by
      linarith only [he.2.2, mul_nonneg (show 0 ≤ 2 * (n + 2 : ℝ) by positivity) hG20]
    have hdia := mul_le_mul_of_nonneg_left (add_le_add hD1 hD2)
      (show 0 ≤ 4 * (n + 2 : ℝ) by positivity)
    have hsource := mul_le_mul_of_nonneg_left hFt hL0
    have hnum := mul_le_mul_of_nonneg_right hcoef hA0
    dsimp only [W]
    nlinarith only [hdrop, hFs, hFd0, hdia, hsource, hnum]
  have hstartε : s ≤ splittingStart T ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη0 hηε) (sq_nonneg r)) T
  have hendε : splittingEnd T ε r ≤ d :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T
  have hG0 (t : ℝ) : 0 ≤ G t := integral_nonneg (fun x =>
    mul_nonneg (mul_nonneg (normSq0S_nonneg _ _ _ _)
      (pow_nonneg (normGradSqFun_nonneg _ _ _) _)) (Real.exp_pos _).le)
  have hrestrict := intervalIntegral.integral_mono_interval hstartε
    (splitting_time_order (T := T) hε.1 hε.2 hr).1.le hendε
    (Filter.Eventually.of_forall hG0) he.1
  change (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), G t) ≤
    ((2 : ℝ) ^ (n + 3) + 4 * (n + 2 : ℝ) * (2 ^ 2 + 2 ^ (2 * n + 4))) * D * W / 2
  apply hrestrict.trans
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have hpow : (1 + δ) ^ (n + 3) ≤ (2 : ℝ) ^ (n + 3) :=
    pow_le_pow_left₀ (by linarith only [hδ]) (by linarith only [hδ1]) _
  have hA := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg (Real.exp (11 * N)))) hW0
  change A * W ≤ (2 : ℝ) ^ (n + 3) * D * W at hA
  calc
    _ = 2 * (∫ t in s..d, G t) := mul_comm _ _
    _ ≤ A * W + 4 * (n + 2 : ℝ) * (((2 : ℝ) ^ 2 + 2 ^ (2 * n + 4)) * D * W) := hb
    _ ≤ _ := by nlinarith only [hA]

end RicciFlow.Bamler.Structure
