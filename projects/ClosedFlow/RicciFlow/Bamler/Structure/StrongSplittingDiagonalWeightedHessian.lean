/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingWeightedGradientMoments
import RicciFlow.Bamler.Entropy.ConjugateHeatWeightedGradientPowers

/-! # Uniform diagonal exponential Hessian energies

The diagonal component of Bamler III, arXiv:2009.03243v2,
`Prop_properties_splitting_map`, `eq_nab2yypealphC`, via the weighted adjoint
identity behind `eq_int_tauR_computation`. The universal scalar lower barrier
and weighted gradient moments give a constant depending only on dimension,
epsilon and the natural exponent, with no entropy hypothesis. This is a
uniform bound, not yet the final exponentially weighted smallness estimate.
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

/-- Uniform diagonal exponentially weighted Hessian energy, including the
plain Hessian mass at n=0. The constant is independent of delta and radius. -/
theorem IsStrongSplittingMap.diagonal_gradient_exp_hessian_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ)
    (hsmall : δ ≤ (min ε (4 * (n + 1 : ℝ))⁻¹) ^ 2 / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4)) (i : Fin k) :
    let η := min ε (4 * (n + 1 : ℝ))⁻¹
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x) *
        normGradSqFun (S.base.metric t) (y i t) x ^ n *
        Real.exp (α * kernelPotential S.base.metric K t T z x)
        ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      ((2 : ℝ) ^ (n + 1) * Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ)))) *
        (1 + 6 * (Module.finrank ℝ E : ℝ) / η ^ 2) / (2 * (n + 1 : ℝ)) := by
  let η := min ε (4 * (n + 1 : ℝ))⁻¹
  let s := splittingStart T η r
  let d := splittingEnd T η r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let Q := fun t => normGradSqFun (g t) (y i t)
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let w := fun t x => Real.exp (α * kernelPotential g K t T z x)
  let F := fun t => ∫ x, Q t x ^ (n + 1) * w t x ∂ν t
  let G := fun t => ∫ x, H t x * Q t x ^ n * w t x ∂ν t
  let N : ℝ := Module.finrank ℝ E
  let D := Real.sqrt (Real.exp (11 * N))
  let A := (1 + δ) ^ (n + 1) * D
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
  have he := conjugate_heat_gradient_power_exp_energy_integrable_and_le S hS hK hg
    (ha.trans hstart) horder.1.le horder.2 hTb hflow (htime.trans hcarrier) z (y i)
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
    (fun t ht x => (hy.heat i t (hsub (Ioo_subset_Icc_self ht)) x).hasDerivAt
      (Icc_mem_nhds (hsubi ht).1 (hsubi ht).2)) n α B ⟨hα.1, hαone⟩ hscalar
  change IntervalIntegrable G volume s d ∧
    2 * (n + 1 : ℝ) * (∫ t in s..d, G t) ≤ F s - F d + L * (∫ t in s..d, F t) at he
  have hp : 4 * (n + 1 : ℝ) ≤ η⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hη0 (min_le_right ε (4 * (n + 1 : ℝ))⁻¹)
  have hmp : 4 * ((n + 1 : ℕ) : ℝ) ≤ η⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_one] using hp
  have hFs : F s ≤ A := hy.gradient_energy_exp_moment_le_on_epsilon_band hS hK hg ha hTb
    hflow hcarrier hδ ⟨hη0, hη1⟩ hsmall hr ⟨le_rfl, horder.1.le⟩ (by omega) hmp hα i
  have hFt := (hy.gradient_energy_exp_moment_time_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hδ ⟨hη0, hη1⟩ hsmall hr (by omega : 1 ≤ n + 1) hmp hα i).2
  change (∫ t in s..d, F t) ≤ r ^ 2 / η * A at hFt
  have hFd0 : 0 ≤ F d := integral_nonneg (fun x => mul_nonneg
    (pow_nonneg (normGradSqFun_nonneg _ _ _) _) (Real.exp_pos _).le)
  have hA0 : 0 ≤ A := mul_nonneg (pow_nonneg (by linarith only [hδ]) _) (Real.sqrt_nonneg _)
  have hTd : T - d = η * r ^ 2 := by dsimp only [d, splittingEnd]; ring
  have hL0 : 0 ≤ L := by
    dsimp only [L, B]
    rw [hTd]
    exact mul_nonneg hα.1 (add_nonneg (by positivity) (by positivity))
  have hcoef : L * (r ^ 2 / η) ≤ 6 * N / η ^ 2 := by
    dsimp only [L, B]
    rw [hTd]
    exact weighted_time_coefficient_le hN hαone hη0 hη1.le hr
  have hb : 2 * (n + 1 : ℝ) * (∫ t in s..d, G t) ≤ A * (1 + 6 * N / η ^ 2) := by
    calc
      _ ≤ F s - F d + L * (∫ t in s..d, F t) := he.2
      _ ≤ A + L * (r ^ 2 / η * A) := by
        linarith only [hFs, hFd0, mul_le_mul_of_nonneg_left hFt hL0]
      _ = (1 + L * (r ^ 2 / η)) * A := by ring
      _ ≤ (1 + 6 * N / η ^ 2) * A :=
        mul_le_mul_of_nonneg_right (add_le_add_right hcoef 1) hA0
      _ = _ := mul_comm _ _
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
    ((2 : ℝ) ^ (n + 1) * D) * (1 + 6 * N / η ^ 2) / (2 * (n + 1 : ℝ))
  apply hrestrict.trans
  apply (le_div_iff₀ (show 0 < 2 * (n + 1 : ℝ) by positivity)).mpr
  have hpow : (1 + δ) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith only [hδ]) (by linarith only [hδ1]) _
  calc
    _ = 2 * (n + 1 : ℝ) * (∫ t in s..d, G t) := mul_comm _ _
    _ ≤ A * (1 + 6 * N / η ^ 2) := hb
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)) (by positivity)

end RicciFlow.Bamler.Structure
