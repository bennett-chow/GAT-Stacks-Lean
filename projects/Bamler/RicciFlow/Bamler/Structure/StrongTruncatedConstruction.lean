/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.TruncatedHeatGram
import RicciFlow.Bamler.Structure.SplittingIntegral

/-! # Strong splitting from actual truncated heat coordinates

This construction engine exposes the cutoff and scalar error budget.
It constructs strong coordinates from their actual heat evolutions and
subtracts conserved conjugate means. The target band starts strictly
after the initial-data time, so its endpoint heat derivatives are valid.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A family with controlled heat residuals, Gram errors and square
moments produces strong splitting on a later band whenever the explicit
truncation error budget fits the target tolerance. The witnesses are
translations of the literal heat evolutions of truncated initial data. -/
theorem exists_strongSplittingMap_from_truncated_heat
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T Z C ρ δ B ε r : ℝ} {k : ℕ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r)
    (hstart : s < splittingStart T ε r) (hend : splittingEnd T ε r ≤ d)
    (p : M) (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i)) (Icc s d ×ˢ univ))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hZ : 0 < Z) (hC : 0 ≤ C)
    (hbound : ∀ x, |φ x| ≤ Z) (hd : ∀ x, deriv φ x ∈ Icc (0 : ℝ) 1)
    (hinner : ∀ x, |x| < Z / 2 → deriv φ x = 1)
    (hsecond : ∀ x, |deriv (deriv φ) x| ≤ C / Z)
    (hsecond_inner : ∀ x, |x| < Z / 2 → deriv (deriv φ) x = 0)
    (hheat : ∀ i, (∫ t in s..d, ∫ x,
      |derivWithin (fun q => y i q x) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (y i t) x| ∂conjugateKernelMeasure g K T p t) ≤ ρ)
    (hgram : ∀ i j, (∫ t in s..d, ∫ x,
      |(g t).inner x (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
        (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p t) ≤ δ)
    (hmoment : ∀ i, (∫ t in s..d, ∫ x, y i t x ^ 2
      ∂conjugateKernelMeasure g K T p t) ≤ B)
    (hbudget : let η := 4 * Z * ρ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B)
      δ + 2 * Real.sqrt η * Real.sqrt (d - s + δ) + η ≤ ε * r ^ 2) :
    ∃ c : Fin k → ℝ, IsStrongSplittingMap g K T ε r p
      (fun i t x => kernelEvolution g K s (fun z => φ (y i s z)) t x - c i) := by
  let v := fun i => kernelEvolution g K s (fun x => φ (y i s x))
  obtain ⟨horder, hterminal⟩ := splitting_time_order (T := T) hε₀ hε₁ hr
  have hsd : s ≤ d := hstart.le.trans (horder.le.trans hend)
  have hini (i : Fin k) : ContMDiff I 𝓘(ℝ) ∞ (fun x => φ (y i s x)) := by
    have hh : ContMDiff I 𝓘(ℝ) ∞ (y i s) :=
      contMDiffOn_univ.mp ((hy i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ _ => ⟨⟨le_rfl, hsd⟩, mem_univ _⟩))
    exact hφ.contMDiff.comp hh
  have hvs (i : Fin k) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (v i)) (Icc s d ×ˢ univ) :=
    (hK.smoothInitial s ⟨has, hsd.trans_lt (hdT.trans_le hTb)⟩ _ (hini i)).mono
      (prod_mono (Icc_subset_Icc le_rfl (hdT.le.trans hTb)) Subset.rfl)
  have hfull (i j : Fin k) : (∫ t in s..d, ∫ x,
      |(g t).inner x (gradientFun (g t) (v i t) x) (gradientFun (g t) (v j t) x) -
        (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p t) ≤ ε * r ^ 2 :=
    (truncated_kernelEvolution_gram_error_le hK hg has hsd hdT hTb p y hy hφ hZ hC
      hbound hd hinner hsecond hsecond_inner hheat hgram hmoment i j).trans hbudget
  apply exists_strongSplittingMap_sub_const_of_integral_bound hK hg (has.trans hstart.le)
    hTb hε₀ hε₁ hr p v
  · intro i
    exact (hvs i).mono (prod_mono (Icc_subset_Icc hstart.le hend) Subset.rfl)
  · intro i t ht x
    have he := (hK.solvesContinuousData s ⟨has, hsd.trans_lt (hdT.trans_le hTb)⟩
      _ (hini i).continuous).equation t
        ⟨hstart.trans_le ht.1, ht.2.trans_lt (hterminal.trans_le hTb)⟩ x
    exact he.hasDerivWithinAt
  · intro i j
    let F := fun t x => |(g t).inner x (gradientFun (g t) (v i t) x)
      (gradientFun (g t) (v j t) x) - (if i = j then 1 else 0)|
    have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
    have hmetric := hg.contMDiffOn.mono
      (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
    have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
      ((gradient_pairing_continuousOn_family g hmetric (v i) (v j)
        (hvs i) (hvs j)).sub continuousOn_const).abs
    have hi : IntervalIntegrable
        (fun t => ∫ x, F t x ∂conjugateKernelMeasure g K T p t) volume s d :=
      (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
        hTb p htime F hFc).intervalIntegrable_of_Icc hsd
    have hmono := intervalIntegral.integral_mono_interval hstart.le horder.le hend
      (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => abs_nonneg _))) hi
    have hb := mul_le_mul_of_nonneg_left (hmono.trans (hfull i j)) (sq_nonneg r⁻¹)
    have hcancel : r⁻¹ ^ 2 * (ε * r ^ 2) = ε := by field_simp [hr.ne']
    rw [hcancel] at hb
    simpa only [intervalIntegral.integral_of_le horder.le, ← integral_Icc_eq_integral_Ioc]
      using hb

end RicciFlow.Bamler.Structure
