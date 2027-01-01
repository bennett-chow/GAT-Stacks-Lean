/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateLp
import RicciFlow.Bamler.Structure.StrongSplittingGradientMoments
import RicciFlow.Bamler.Structure.StrongSplittingGramLp
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Second time moments on the original strong-splitting band

Existing slice moments and moving-kernel continuity give actual coordinate,
gradient and Gram-error time energies. The exponent parameter is at most one
half, while every final integral stays on the original epsilon band.
These are the second-moment inputs to Bamler III `eq_nabq_nabyi_computation`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure

private theorem second_moment_parameters {δ ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ (min ε (1 / 2)) ^ 2 / 32) :
    let η := min ε (1 / 2)
    η ∈ Ioo (0 : ℝ) 1 ∧ δ ≤ η ^ 2 / 2 ∧ δ ≤ ε ∧ δ ≤ 1 ∧ 2 ≤ η⁻¹ := by
  dsimp only
  have hη0 : 0 < min ε (1 / 2) := lt_min hε.1 (by norm_num)
  have hη1 : min ε (1 / 2) < 1 := (min_le_left _ _).trans_lt hε.2
  have hηsq : (min ε (1 / 2)) ^ 2 ≤ min ε (1 / 2) := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδη : δ ≤ min ε (1 / 2) := by linarith only [hsmall, hηsq, hη0]
  refine ⟨⟨hη0, hη1⟩, ?_, hδη.trans (min_le_left _ _), hδη.trans hη1.le, ?_⟩
  · linarith only [hsmall, sq_nonneg (min ε (1 / 2))]
  · simpa using inv_anti₀ hη0 (min_le_right ε (1 / 2))

private theorem second_moment_band_subset {T δ ε r : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
      Icc (splittingStart T δ r) (splittingEnd T δ r) :=
  Icc_subset_Icc
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T)

private theorem second_moment_time_bound {T ε r C : ℝ} {F : ℝ → ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (hC : 0 ≤ C)
    (hF : ContinuousOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)))
    (hb : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r), F t ≤ C) :
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ C * r ^ 2 / ε := by
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hlen : splittingEnd T ε r - splittingStart T ε r ≤ r ^ 2 / ε := by
    dsimp only [splittingStart, splittingEnd]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hh := intervalIntegral.integral_mono_on (μ := volume) ho.1.le
    (hF.intervalIntegrable_of_Icc ho.1.le) (intervalIntegrable_const (c := C)) hb
  rw [intervalIntegral.integral_const, smul_eq_mul] at hh
  refine ⟨hF.integrableOn_Icc, hh.trans ?_⟩
  calc
    _ ≤ (r ^ 2 / ε) * C := mul_le_mul_of_nonneg_right hlen hC
    _ = C * r ^ 2 / ε := by ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual coordinate square has an integrable time trace and a uniform r⁴ bound. -/
theorem IsStrongSplittingMap.coordinate_second_time_moment_integrable_and_le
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
    let F := fun t => ∫ x, y i t x ^ 2
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        4 * r ^ 4 / ε ^ 2 := by
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  obtain ⟨hη, hsmall', hδε, hδ1, htwo⟩ := second_moment_parameters hε hsmall
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsub := second_moment_band_subset (T := T) (r := r) hδ hδε
  have hηband := second_moment_band_subset (T := T) (r := r) hη.1 (min_le_left ε (1 / 2))
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have haT : a < T := (htime ⟨le_rfl, ho.1.le⟩).1.trans_lt (ho.1.trans ho.2)
  have hys (j : Fin k) := (hy.smooth j).mono (prod_mono hsub Subset.rfl)
  let F := fun t => ∫ x, y i t x ^ 2 ∂ν t
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => y i t x ^ 2) ((hys i).continuousOn.pow 2)
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ 4 * r ^ 2 / ε := by
    have hh := hy.even_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
      hδ hη hsmall' hr (hηband ht) (m := 1) (by omega) (by simpa using htwo) i
    have hτ0 : 0 ≤ T - t := sub_nonneg.mpr (htime ht).2
    have hτU : T - t ≤ r ^ 2 / ε := by
      have hleft := ht.1
      dsimp only [s, splittingStart] at hleft
      rw [div_eq_mul_inv]
      linarith only [hleft]
    norm_num only [Nat.cast_one, mul_one, pow_one] at hh
    change F t ≤ 2 * (T - t) * (1 + δ) at hh
    calc
      F t ≤ 2 * (T - t) * (1 + δ) := hh
      _ ≤ 4 * (T - t) := by
        nlinarith only [mul_nonneg hτ0 (sub_nonneg.mpr hδ1)]
      _ ≤ 4 * (r ^ 2 / ε) := mul_le_mul_of_nonneg_left hτU (by norm_num)
      _ = 4 * r ^ 2 / ε := by ring
  have hb := second_moment_time_bound hε hr
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg r)) hε.1.le) hFc hp
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  ring

/-- The actual squared gradient has an integrable time trace and a uniform r² bound. -/
theorem IsStrongSplittingMap.gradient_second_time_moment_integrable_and_le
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
    let F := fun t => ∫ x, normGradSqFun (S.base.metric t) (y i t) x
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        2 * r ^ 2 / ε := by
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  obtain ⟨hη, hsmall', hδε, hδ1, htwo⟩ := second_moment_parameters hε hsmall
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsub := second_moment_band_subset (T := T) (r := r) hδ hδε
  have hηband := second_moment_band_subset (T := T) (r := r) hη.1 (min_le_left ε (1 / 2))
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have haT : a < T := (htime ⟨le_rfl, ho.1.le⟩).1.trans_lt (ho.1.trans ho.2)
  have hys (j : Fin k) := (hy.smooth j).mono (prod_mono hsub Subset.rfl)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  let Q := fun t x => normGradSqFun (g t) (y i t) x
  let F := fun t => ∫ x, Q t x ∂ν t
  have hQ : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric (hys i)).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime Q hQ
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ 2 := by
    have hh := hy.gradient_energy_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
      hδ hη hsmall' hr (hηband ht) (m := 1) (by omega) (by simpa using htwo) i
    simp only [pow_one] at hh
    exact hh.trans (by linarith only [hδ1])
  exact second_moment_time_bound hε hr (by norm_num) hFc hp

/-- The actual signed Gram error square has a small integrable time trace. -/
theorem IsStrongSplittingMap.gram_second_time_moment_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ (min ε (1 / 2)) ^ 2 / 32) (i j : Fin k) :
    let F := fun t => ∫ x, ((S.base.metric t).inner x (gradientFun (S.base.metric t) (y i t) x)
        (gradientFun (S.base.metric t) (y j t) x) - (if i = j then 1 else 0)) ^ 2
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        Real.sqrt (9 * δ / min ε (1 / 2)) * (3 : ℝ) ^ (min ε (1 / 2))⁻¹ * r ^ 2 / ε := by
  let η := min ε (1 / 2)
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  obtain ⟨hη, _, hδε, _, htwo⟩ := second_moment_parameters hε hsmall
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsub := second_moment_band_subset (T := T) (r := r) hδ hδε
  have hηband := second_moment_band_subset (T := T) (r := r) hη.1 (min_le_left ε (1 / 2))
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have haT : a < T := (htime ⟨le_rfl, ho.1.le⟩).1.trans_lt (ho.1.trans ho.2)
  have hys (j : Fin k) := (hy.smooth j).mono (prod_mono hsub Subset.rfl)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  let G := fun t x => (g t).inner x (gradientFun (g t) (y i t) x)
    (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)
  let F := fun t => ∫ x, G t x ^ 2 ∂ν t
  have hG : ContinuousOn (Function.uncurry G) (Icc s d ×ˢ univ) :=
    (gradient_pairing_contMDiffOn_family g hmetric (y i) (y j) (hys i) (hys j)).continuousOn.sub
      continuousOn_const
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => G t x ^ 2) (hG.pow 2)
  have hp (t : ℝ) (ht : t ∈ Icc s d) :
      F t ≤ Real.sqrt (9 * δ / η) * (3 : ℝ) ^ η⁻¹ := by
    have hh := hy.gram_rpow_integral_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
      hδ hη hsmall hr (hηband ht) (p := 2) ⟨by norm_num, htwo⟩ i j
    simpa only [Real.rpow_two, sq_abs] using hh
  exact second_moment_time_bound hε hr
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by norm_num) _)) hFc hp

end RicciFlow.Bamler.Structure
