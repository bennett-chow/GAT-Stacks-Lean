/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.NashGaussianLevelSet

/-!
# Earlier kernel bounds on actual half-value sets

Earlier pointwise bounds transfer to a product of terminal kernel values
when the earlier points belong to the half-value sets in one center ball.
The negative Nash weight retains the original reference time throughout.
The decay exponents are arbitrary: Gaussian trials are a specialization.

The second result constructs a nonempty half-value set whenever the actual
far contribution is less than half the terminal kernel value.
These are dependencies of Bamler I's `Lem_Gaussian_estimate`, not a proof
of the full bootstrap or a replacement for the earlier Gaussian trial.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

private theorem le_twice_of_half_le_exp_bound
    {k f C V W L q : ℝ} (hC : 0 ≤ C)
    (hhalf : k / 2 ≤ f) (hf : f ≤ C * V * Real.exp (-q))
    (hV : V ≤ Real.exp L * W) :
    k ≤ 2 * C * W * Real.exp (L - q) := by
  have hh : f ≤ C * (Real.exp L * W) * Real.exp (-q) :=
    hf.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hV hC) (Real.exp_pos _).le)
  have he : C * (Real.exp L * W) * Real.exp (-q) =
      C * W * Real.exp (L - q) := by
    rw [Real.exp_sub]
    rw [Real.exp_neg]
    ring
  rw [he] at hh
  linarith only [hhalf, hh]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two earlier pointwise bounds, on the actual truncated half-value sets,
control the terminal product with the same original-reference Nash weight.
The coefficients are independent and the decay exponents are arbitrary. -/
theorem kernel_mul_le_of_early_pointwise_bounds
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t ρ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    {x z v₁ v₂ w₁ w₂ : M} (hz : IsHnCenter S.family.metric K x t r z)
    (hv₁ : v₁ ∈ {v | K x t w₁ s / 2 ≤ K v r w₁ s} ∩
      riemannianBallOf (S.family.metric r) z ρ)
    (hv₂ : v₂ ∈ {v | K x t w₂ s / 2 ≤ K v r w₂ s} ∩
      riemannianBallOf (S.family.metric r) z ρ)
    {C₁ C₂ q₁ q₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (htrial₁ : K v₁ r w₁ s ≤ C₁ *
      Real.exp (-pointedNashEntropy S.family.metric K s r v₁) * Real.exp (-q₁))
    (htrial₂ : K v₂ r w₂ s ≤ C₂ *
      Real.exp (-pointedNashEntropy S.family.metric K s r v₂) * Real.exp (-q₂)) :
    let L := Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
      (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) + ρ)
    let W := Real.exp (-pointedNashEntropy S.family.metric K s t x)
    K x t w₁ s * K x t w₂ s ≤
      4 * C₁ * C₂ * W ^ 2 * Real.exp (2 * L - q₁ - q₂) := by
  let L := Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
    (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) + ρ)
  let W := Real.exp (-pointedNashEntropy S.family.metric K s t x)
  have hweight₁ := exp_neg_pointedNashEntropy_le_on_center_ball S hS hK hg
    hflow hcarrier has hsr hrt htb hn Rmin hR hz hv₁.2
  have hweight₂ := exp_neg_pointedNashEntropy_le_on_center_ball S hS hK hg
    hflow hcarrier has hsr hrt htb hn Rmin hR hz hv₂.2
  have h₁ : K x t w₁ s ≤ 2 * C₁ * W * Real.exp (L - q₁) :=
    le_twice_of_half_le_exp_bound hC₁ hv₁.1 htrial₁ hweight₁
  have h₂ : K x t w₂ s ≤ 2 * C₂ * W * Real.exp (L - q₂) :=
    le_twice_of_half_le_exp_bound hC₂ hv₂.1 htrial₂ hweight₂
  have hk₂ := (hK.positive s t has (hsr.trans_le hrt) htb x w₂).le
  have hpos : 0 ≤ 2 * C₁ * W * Real.exp (L - q₁) := by
    dsimp only [W]
    positivity
  calc
    K x t w₁ s * K x t w₂ s ≤
        (2 * C₁ * W * Real.exp (L - q₁)) *
          (2 * C₂ * W * Real.exp (L - q₂)) :=
      mul_le_mul h₁ h₂ hk₂ hpos
    _ = 4 * C₁ * C₂ * W ^ 2 *
        (Real.exp (L - q₁) * Real.exp (L - q₂)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- If the Gaussian far term is strictly smaller than half a terminal
kernel value, its half-value set inside the actual center ball is nonempty.
No positive-measure or infimum-attainment hypothesis is required. -/
theorem half_value_set_nonempty_of_gaussian_tail_lt
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (w : M) {x z : M} (hz : IsHnCenter S.family.metric K x t r z)
    (ρ : ℝ)
    (hfar : 2 *
      (kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
        (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x) *
        Real.exp (2 * (t - r) *
          ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) -
          (max (ρ - Real.sqrt (Hn (Module.finrank ℝ E) * (t - r))) 0) ^ 2 /
            (8 * (t - r)))) < K x t w s) :
    ({v | K x t w s / 2 ≤ K v r w s} ∩
      riemannianBallOf (S.family.metric r) z ρ).Nonempty := by
  have hk : 0 ≤ K x t w s :=
    (hK.positive s t has (hsr.trans hrt) htb x w).le
  have hh := kernel_le_level_mass_add_gaussian_tail S hS hK hg hflow hcarrier
    has hsr hrt htb hn Rmin hR w hz ρ
      (q := K x t w s / 2) (div_nonneg hk (by norm_num))
  dsimp only at hh
  by_contra hn
  have hempty := Set.not_nonempty_iff_eq_empty.mp hn
  rw [hempty, measureReal_empty, mul_zero, add_zero] at hh
  linarith only [hh, hfar]

end RicciFlow.Bamler.Entropy
