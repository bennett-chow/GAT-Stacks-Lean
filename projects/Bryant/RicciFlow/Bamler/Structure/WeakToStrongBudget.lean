/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongTruncatedConstruction
import RicciFlow.Bamler.Structure.StrongSplittingBudgetScaling
import RicciFlow.Bamler.Structure.WeakSplittingSubband
import RicciFlow.Bamler.Structure.WeakSplittingCentering
import RicciFlow.Analysis.Heat.Evolving.CenteredSquareBound

/-! # Strong coordinates from original weak coordinates and a scalar budget

Centering at the initial analytic time and conjugate Poincare supply the
second-moment bound. Only the cutoff laws and a numerical budget remain
as construction inputs; no approximation estimate is assumed.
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

/-- At every positive radius, the original weak-map hypotheses produce strong
coordinates once a universal cutoff fits an explicit scalar budget.
The super-Ricci inequality is required through the terminal pole.
The output records the actual centered, truncated heat construction. -/
theorem exists_strongSplittingMap_of_weak_of_truncation_budget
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
    (hsecond_inner : ∀ x, |x| < (Z * r) / 2 → deriv (deriv φ) x = 0)
    (hbudget : let L := 2 / ε - ε
      let B := (4 / ε) * (L + 1) + L
      let η := 4 * Z * δ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B)
      δ + 2 * Real.sqrt η * Real.sqrt (L + δ) + η ≤ ε) :
    let s := T - (2 / ε) * r ^ 2
    let m := fun i => ∫ x, y i s x ∂conjugateKernelMeasure g K T p s
    ∃ c : Fin k → ℝ, IsStrongSplittingMap g K T ε r p
      (fun i t x => kernelEvolution g K s (fun z => φ (y i s z - m i)) t x - c i) := by
  let s := T - (2 / ε) * r ^ 2
  let d := T - ε * r ^ 2
  let L := 2 / ε - ε
  let B := (4 / ε) * (L + 1) + L
  let m := fun i => ∫ x, y i s x ∂conjugateKernelMeasure g K T p s
  let u := fun i t x => y i t x - m i
  have hδone : δ < 1 := by linarith only [hδhalf]
  have hεone : ε < 1 := by linarith only [hεhalf]
  have hinv : 2 / ε ≤ δ⁻¹ := by
    rw [← one_div δ]
    exact (div_le_div_iff₀ hε hδ).mpr (by linarith only [hδε])
  have hquot : 1 ≤ 2 / ε := (le_div_iff₀ hε).mpr (by linarith only [hεhalf])
  have hL : 0 < L := by dsimp only [L]; linarith only [hquot, hεhalf]
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hlen : d - s = L * r ^ 2 := by dsimp only [d, s, L]; ring
  have hsd : s ≤ d := by linarith only [hlen, mul_nonneg hL.le hsq.le]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hinv hsq.le) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith only [hδε, hε]) hsq.le) T
  have htarget : s < splittingStart T ε r := by
    apply sub_lt_sub_left
    apply mul_lt_mul_of_pos_right _ hsq
    have hi := inv_pos.mpr hε
    rw [div_eq_mul_inv]
    linarith only [hi]
  have hdT : d < T := sub_lt_self T (mul_pos hε hsq)
  have hband := prod_mono (Icc_subset_Icc hstart hend) (Subset.rfl : univ ⊆ (univ : Set M))
  have hys (i : Fin k) := (hy.smooth i).mono hband
  have hheat (i : Fin k) := hy.heat_integral_le_subband hK hg ha hTb hδ hδone
    hr hstart hsd hend i
  have hgram (i j : Fin k) := hy.gram_integral_le_subband hK hg ha hTb hδ hδone
    hr hstart hsd hend i j
  have hu : IsWeakSplittingMap g K T δ r p u := hy.sub_const m
  have hmoment (i : Fin k) : (∫ t in s..d, ∫ x, u i t x ^ 2
      ∂conjugateKernelMeasure g K T p t) ≤ r ^ 4 * B := by
    have hdiag := hgram i i
    have he : (if i = i then (1 : ℝ) else 0) = 1 := by simp
    rw [he] at hdiag
    have hh := centered_spacetime_square_le_of_errors hK hg (ha.trans hstart) hdT hTb
      (show s ∈ Icc s d from ⟨le_rfl, hsd⟩)
      (fun q hq => hSR q ⟨hstart.trans_lt hq.1, hq.2⟩) p (y i) (hys i)
      (hheat i) hdiag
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
  apply exists_strongSplittingMap_from_truncated_heat
    (ρ := δ * r) (δ := δ * r ^ 2) (B := r ^ 4 * B)
    hK hg (ha.trans hstart) hdT hTb hε hεone hr htarget
    (show splittingEnd T ε r ≤ d from le_rfl) p u
    (fun i => (hu.smooth i).mono hband) hφ (mul_pos hZ hr) hC
    hbound hd hinner hsecond hsecond_inner
  · intro i
    exact hu.heat_integral_le_subband hK hg ha hTb hδ hδone hr hstart hsd hend i
  · intro i j
    exact hu.gram_integral_le_subband hK hg ha hTb hδ hδone hr hstart hsd hend i j
  · exact hmoment
  · dsimp only
    rw [hlen]
    exact truncation_gram_budget_scale hZ.ne' hr hbudget

end RicciFlow.Bamler.Structure
