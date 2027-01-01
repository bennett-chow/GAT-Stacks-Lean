/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakToStrongBudget
import RicciFlow.Analysis.Heat.Evolving.TruncatedHeatApproximation

/-! # Closeness of the truncate-and-evolve construction

Bamler III, arXiv:2009.03243v2, the closeness display `eq_yi_prime_yi_closeness`
of `Prop_weak_splitting_map_to_splitting_map`, for the construction of
`exists_strongSplittingMap_of_weak_of_truncation_budget`. The error is the heat
evolution of the truncated, centered initial coordinate minus the centered
coordinate. Its gradient energy is the truncation estimate. Its mean moves only
through the coordinate's heat residual, since the evolution's mean is conserved.
Conjugate Poincare then bounds the spacetime square after one constant shift.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The construction of `exists_strongSplittingMap_of_weak_of_truncation_budget`
is close to the original coordinate on the analytic band `[s, d]`. After one
constant shift the spacetime square error is at most `r⁴ ((4/ε) η + L δ²)`, and
the gradient error is at most `r² η`, with the same `L`, `B`, `η`. -/
theorem weakToStrong_construction_closeness
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T ε δ Z C r : ℝ} {k : ℕ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hδ : 0 < δ)
    (hδε : δ ≤ ε / 2) (hδhalf : δ ≤ 1 / 2) (hr : 0 < r)
    (hSR : ∀ q ∈ Ioo (splittingStart T δ r) T, ∀ (x : M) (V : TangentSpace I x),
      -2 * ricciTensor (g q) x V V ≤ deriv (fun t => (g t).inner x V V) q)
    {p : M} {y : Fin k → ℝ → M → ℝ} (hy : IsWeakSplittingMap g K T δ r p y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hZ : 0 < Z) (hC : 0 ≤ C)
    (hbound : ∀ x, |φ x| ≤ Z * r) (hd : ∀ x, deriv φ x ∈ Icc (0 : ℝ) 1)
    (hinner : ∀ x, |x| < (Z * r) / 2 → deriv φ x = 1)
    (hsecond : ∀ x, |deriv (deriv φ) x| ≤ C / (Z * r))
    (hsecond_inner : ∀ x, |x| < (Z * r) / 2 → deriv (deriv φ) x = 0) (i : Fin k) :
    let s := T - (2 / ε) * r ^ 2
    let d := T - ε * r ^ 2
    let m := fun i => ∫ x, y i s x ∂conjugateKernelMeasure g K T p s
    let e := fun t x => kernelEvolution g K s (fun z => φ (y i s z - m i)) t x -
      (y i t x - m i)
    let e₀ := ∫ x, e s x ∂conjugateKernelMeasure g K T p s
    let L := 2 / ε - ε
    let B := (4 / ε) * (L + 1) + L
    let η := 4 * Z * δ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B)
    (∫ t in s..d, ∫ x, (e t x - e₀) ^ 2 ∂conjugateKernelMeasure g K T p t) ≤
        r ^ 4 * ((4 / ε) * η + L * δ ^ 2) ∧
      (∫ t in s..d, ∫ x, normGradSqFun (g t) (e t) x
        ∂conjugateKernelMeasure g K T p t) ≤ r ^ 2 * η := by
  intro s d m e e₀ L B η
  let ν := fun t => conjugateKernelMeasure g K T p t
  let u := fun i t x => y i t x - m i
  let φ₀ := fun z => φ (u i s z)
  let v := kernelEvolution g K s φ₀
  have hδone : δ < 1 := by linarith only [hδhalf]
  have hεone : ε < 1 := by linarith only [hεhalf]
  have hinv : 2 / ε ≤ δ⁻¹ := by
    rw [← one_div δ]
    exact (div_le_div_iff₀ hε hδ).mpr (by linarith only [hδε])
  have hquot : 1 ≤ 2 / ε := (le_div_iff₀ hε).mpr (by linarith only [hεhalf])
  have hL : 0 < L := by dsimp only [L]; linarith only [hquot, hεhalf]
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hlen : d - s = L * r ^ 2 := by dsimp only [d, s, L]; ring
  have hsd' : s < d := by nlinarith only [hlen, hL, hsq]
  have hsd : s ≤ d := hsd'.le
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hinv hsq.le) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith only [hδε, hε]) hsq.le) T
  have hdT : d < T := sub_lt_self T (mul_pos hε hsq)
  have has : a ≤ s := ha.trans hstart
  have hsb : s < b := hsd'.trans (hdT.trans_le hTb)
  have hband := prod_mono (Icc_subset_Icc hstart hend) (Subset.rfl : univ ⊆ (univ : Set M))
  have hys := (hy.smooth i).mono hband
  have hu : IsWeakSplittingMap g K T δ r p u := hy.sub_const m
  have hus : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i)) (Icc s d ×ˢ univ) :=
    (hu.smooth i).mono hband
  have hheat := hu.heat_integral_le_subband hK hg ha hTb hδ hδone hr hstart hsd hend i
  have hdiag : (∫ t in s..d, ∫ x, |normGradSqFun (g t) (u i t) x - 1| ∂ν t) ≤ δ * r ^ 2 := by
    have hh := hu.gram_integral_le_subband hK hg ha hTb hδ hδone hr hstart hsd hend i i
    have he : (if i = i then (1 : ℝ) else 0) = 1 := by simp
    rw [he] at hh
    exact hh
  -- the square moment of the centered coordinate
  have hmoment : (∫ t in s..d, ∫ x, u i t x ^ 2 ∂ν t) ≤ r ^ 4 * B := by
    have hdiag' := hy.gram_integral_le_subband hK hg ha hTb hδ hδone hr hstart hsd hend i i
    have he : (if i = i then (1 : ℝ) else 0) = 1 := by simp
    rw [he] at hdiag'
    have hh := centered_spacetime_square_le_of_errors hK hg has hdT hTb
      (show s ∈ Icc s d from ⟨le_rfl, hsd⟩)
      (fun q hq => hSR q ⟨hstart.trans_lt hq.1, hq.2⟩) p (y i) hys
      (hy.heat_integral_le_subband hK hg ha hTb hδ hδone hr hstart hsd hend i) hdiag'
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith only [hδ, hδhalf]
    have hterm₁ := mul_le_mul_of_nonneg_left (show L + δ ≤ L + 1 by linarith)
      (show 0 ≤ 4 / ε by positivity)
    have hterm₂ := mul_le_mul_of_nonneg_left hδsq hL.le
    have hid : 2 * (T - s) * (d - s + δ * r ^ 2) + (d - s) * (δ * r) ^ 2 =
        r ^ 4 * ((4 / ε) * (L + δ) + L * δ ^ 2) := by dsimp only [s, d, L]; ring
    dsimp only at hh
    rw [hid] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ r ^ 4)
    simpa only [mul_one] using add_le_add hterm₁ hterm₂
  -- the gradient error
  have hgrad := truncated_kernelEvolution_gradient_error_le (ρ := δ * r) (δ := δ * r ^ 2)
    (B := r ^ 4 * B) hK hg has hsd hdT hTb p (u i) hus hφ (mul_pos hZ hr) hC hbound hd
    hinner hsecond hsecond_inner hheat hdiag hmoment
  have hgrad' : (∫ t in s..d, ∫ x, normGradSqFun (g t) (e t) x ∂ν t) ≤ r ^ 2 * η := by
    refine hgrad.trans_eq ?_
    dsimp only [η]
    field_simp
  refine ⟨?_, hgrad'⟩
  have hslice (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (f t) :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hφ₀ : ContMDiff I 𝓘(ℝ) ∞ φ₀ := hφ.contMDiff.comp (hslice (u i) hus s ⟨le_rfl, hsd⟩)
  have hdb : d ≤ b := hdT.le.trans hTb
  have hvs : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ) :=
    (hK.smoothInitial s ⟨has, hsb⟩ φ₀ hφ₀).mono
      (prod_mono (Icc_subset_Icc le_rfl hdb) Subset.rfl)
  have hes : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry e) (Icc s d ×ˢ univ) :=
    hvs.sub hus
  have hsol := hK.solvesContinuousData s ⟨has, hsb⟩ φ₀ hφ₀.continuous
  have hvheat : IsHeatSolution g s d φ₀ v :=
    ⟨hsol.continuous.mono (prod_mono (Icc_subset_Icc le_rfl hdb) Subset.rfl),
      fun t ht => hsol.spatialC2 t ⟨ht.1, ht.2.trans_le hdb⟩,
      fun t ht => hsol.equation t ⟨ht.1, ht.2.trans_le hdb⟩, hsol.initial⟩
  have hint (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, e t x ∂ν t) = (∫ x, v t x ∂ν t) - ∫ x, u i t x ∂ν t := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    exact integral_sub
      ((hslice v hvs t ht).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hslice (u i) hus t ht).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  let ê := fun t x => e t x - e₀
  have hêmean (t : ℝ) (ht : t ∈ Icc s d) : |∫ x, ê t x ∂ν t| ≤ δ * r := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hi : Integrable (e t) (ν t) :=
      (hslice e hes t ht).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h₁ : (∫ x, ê t x ∂ν t) = (∫ x, e t x ∂ν t) - e₀ := by
      dsimp only [ê]
      rw [integral_sub hi (integrable_const e₀), integral_const, probReal_univ, one_smul]
    have hv := hK.integral_heat_solution_eq_initial has hsd' hdT.le hTb hvheat p ht
    have hmu := (abs_conjugate_integral_sub_le_heat_residual hK hg has hdT hTb p (u i) hus
      ht ⟨le_rfl, hsd⟩).trans hheat
    have h₂ : (∫ x, ê t x ∂ν t) = -((∫ x, u i t x ∂ν t) - ∫ x, u i s x ∂ν s) := by
      rw [h₁, hint t ht]
      change _ - (∫ x, e s x ∂ν s) = _
      rw [hint s ⟨le_rfl, hsd⟩]
      rw [hv]
      ring
    rw [h₂, abs_neg]
    exact hmu
  have hêenergy : (∫ t in s..d, ∫ x, normGradSqFun (g t) (ê t) x ∂ν t) ≤ r ^ 2 * η := by
    refine le_of_eq_of_le ?_ hgrad'
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
    apply integral_congr_ae
    filter_upwards with x
    exact normGradSqFun_sub_const (g t) ((hslice e hes t ht').mdifferentiableAt (by simp)) e₀
  have hP := integral_sq_le_of_gradient_energy_and_mean_bound hK hg has hsd hdT hTb
    (fun q hq => hSR q ⟨hstart.trans_lt hq.1, hq.2⟩) p ê (hes.sub contMDiffOn_const)
    hêmean hêenergy
  refine hP.trans_eq ?_
  have hTs : T - s = (2 / ε) * r ^ 2 := by dsimp only [s]; ring
  rw [hTs, hlen]
  ring

end RicciFlow.Bamler.Structure
