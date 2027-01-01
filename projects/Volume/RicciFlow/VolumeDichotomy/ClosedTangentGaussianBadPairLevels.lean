/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianNormalizedLevels
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianNormalizedOnDiagonal
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianTailAbsorption

/-! # Actual nonempty separated levels at a quantitatively bad pair -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap RicciFlow.Bamler.Variance
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A bad actual pair forces two nonempty actual localized column levels and
absorbs their H-center tails. All thresholds depend only on dimension, scalar
deficit and scale ratio; no independent mass or separation premise is supplied. -/
theorem actual_kernel_bad_pair_localized_levels
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) {κ p : ℝ} (hκ : 0 ≤ κ) (hp : 0 < p)
    (hscale : (r - s) * p = t - s)
    (hR : ∀ y, -κ / (t - s) ≤ metricScalarAt (S.family.metric s) y)
    (x y₁ y₂ z : M) (hz : IsHnCenter S.family.metric K x t r z) :
    let n : ℝ := Module.finrank ℝ E
    let D₀ := kernelBound (Module.finrank ℝ E) κ
    let L := D₀ ^ 2 * p ^ n * Real.exp (4 * p * (n / 2 + κ))
    let F := (t - s) ^ n * Real.exp (2 * pointedNashEntropy S.family.metric K s t x)
    let R := (riemannianEDistOf (S.family.metric s) y₁ y₂).toReal
    let T := 1 + (4 * L * D₀ ^ 2 + 96 * L ^ 2) * Real.exp (Hn (Module.finrank ℝ E))
    let A := F * (K x t y₁ s * K x t y₂ s)
    let U := fun w => {v | K x t w s / 2 ≤ K v r w s} ∩
      riemannianBallOf (S.family.metric r) z R
    T * Real.exp (-R ^ 2 / (64 * (t - s))) < A →
      (U y₁).Nonempty ∧ (U y₂).Nonempty ∧
      A ^ 2 < 32 * L ^ 2 * Real.exp
        (-(riemannianSetDist (S.family.metric r) (U y₁) (U y₂)) ^ 2 / (8 * (t - r))) := by
  dsimp only
  let n : ℝ := Module.finrank ℝ E
  let τ := t - s
  let ρ := r - s
  let D₀ := kernelBound (Module.finrank ℝ E) κ
  let L := D₀ ^ 2 * p ^ n * Real.exp (4 * p * (n / 2 + κ))
  let F := τ ^ n * Real.exp (2 * pointedNashEntropy S.family.metric K s t x)
  let R := (riemannianEDistOf (S.family.metric s) y₁ y₂).toReal
  let δ₀ := Real.exp (Hn (Module.finrank ℝ E))
  let T := 1 + (4 * L * D₀ ^ 2 + 96 * L ^ 2) * δ₀
  let A := F * (K x t y₁ s * K x t y₂ s)
  let U := fun w => {v | K x t w s / 2 ≤ K v r w s} ∩
    riemannianBallOf (S.family.metric r) z R
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let δ := Real.exp (-(max (R - Real.sqrt (Hn (Module.finrank ℝ E) * (t - r))) 0) ^ 2 /
    (4 * (t - r)))
  let e := Real.exp (-R ^ 2 / (64 * τ))
  change T * e < A → (U y₁).Nonempty ∧ (U y₂).Nonempty ∧
    A ^ 2 < 32 * L ^ 2 * Real.exp
      (-(riemannianSetDist (S.family.metric r) (U y₁) (U y₂)) ^ 2 / (8 * (t - r)))
  intro hbad
  have hτ : 0 < τ := sub_pos.mpr (hsr.trans hrt)
  have hρ : 0 < ρ := sub_pos.mpr hsr
  have hρτ : ρ ≤ τ := by dsimp only [ρ, τ]; linarith
  have hfloor : -κ / ρ ≤ -κ / τ := by
    apply (div_le_div_iff₀ hρ hτ).mpr
    exact mul_le_mul_of_nonpos_left hρτ (neg_nonpos.mpr hκ)
  have hinner : ∀ y, -κ / ρ ≤ metricScalarAt (S.family.metric s) y :=
    fun y => hfloor.trans (hR y)
  have hD : 0 < D₀ := kernelBound_pos hn hκ
  have hL : 0 < L := by dsimp only [L]; positivity
  have hF : 0 < F := by dsimp only [F]; positivity
  have hδ₀ : 0 < δ₀ := Real.exp_pos _
  have hT : 0 < T := by dsimp only [T]; positivity
  have he : 0 < e := Real.exp_pos _
  have hKa₁ := hK.positive s t has (hsr.trans hrt) htb x y₁
  have hKa₂ := hK.positive s t has (hsr.trans hrt) htb x y₂
  have hA : 0 < A := mul_pos hF (mul_pos hKa₁ hKa₂)
  have hT₁ : 1 ≤ T := by
    dsimp only [T]
    have hh : 0 ≤ (4 * L * D₀ ^ 2 + 96 * L ^ 2) * δ₀ := by positivity
    linarith only [hh]
  have hT_sq : T ≤ T ^ 2 := by nlinarith only [hT₁, sq_nonneg (T - 1)]
  have hthreshold₁ : 4 * L * D₀ ^ 2 * δ₀ ≤ T ^ 2 := by
    apply le_trans (b := T) _ hT_sq
    dsimp only [T]
    have hh : 0 ≤ 96 * L ^ 2 * δ₀ := by positivity
    nlinarith only [hh]
  have hthreshold₂ : 96 * L ^ 2 * δ₀ ≤ T ^ 2 := by
    apply le_trans (b := T) _ hT_sq
    dsimp only [T]
    have hh : 0 ≤ 4 * L * D₀ ^ 2 * δ₀ := by positivity
    nlinarith only [hh]
  have htail : δ ≤ δ₀ * e ^ 2 :=
    gaussian_center_tail_le_target_square ENNReal.toReal_nonneg
      (Hn_pos (Module.finrank ℝ E)).le hτ (sub_pos.mpr hrt)
      (by dsimp only [τ]; linarith)
  have hlevels := actual_kernel_normalized_localized_level_bounds S hS hK hg hflow hcarrier
    has hsr hrt htb hn hκ hp hscale hinner x y₁ y₂ z hz R
  dsimp only at hlevels
  change (∀ w : M, F * (K x t w s) ^ 2 ≤ 4 * L * (ν.real (U w) + δ)) ∧
    F ^ 2 * (K x t y₁ s * K x t y₂ s) ^ 2 ≤ 16 * L ^ 2 *
      (Real.exp (-(riemannianSetDist (S.family.metric r) (U y₁) (U y₂)) ^ 2 /
        (8 * (t - r))) + 3 * δ) at hlevels
  have hcap (w : M) : F * (K x t w s) ^ 2 ≤ D₀ ^ 2 :=
    actual_kernel_normalized_column_sq_le S hS hK hg hflow hcarrier
      has (hsr.trans hrt) htb hn hκ hR x w
  have hmass₁ : A ^ 2 ≤ 4 * L * D₀ ^ 2 * (ν.real (U y₁) + δ) := by
    calc
      _ = (F * (K x t y₁ s) ^ 2) * (F * (K x t y₂ s) ^ 2) := by dsimp only [A]; ring
      _ ≤ (4 * L * (ν.real (U y₁) + δ)) * D₀ ^ 2 :=
        mul_le_mul (hlevels.1 y₁) (hcap y₂) (by positivity) (by positivity)
      _ = _ := by ring
  have hmass₂ : A ^ 2 ≤ 4 * L * D₀ ^ 2 * (ν.real (U y₂) + δ) := by
    calc
      _ = (F * (K x t y₂ s) ^ 2) * (F * (K x t y₁ s) ^ 2) := by dsimp only [A]; ring
      _ ≤ (4 * L * (ν.real (U y₂) + δ)) * D₀ ^ 2 :=
        mul_le_mul (hlevels.1 y₂) (hcap y₁) (by positivity) (by positivity)
      _ = _ := by ring
  have hm₁ := localized_column_mass_pos_of_bad_pair hA.le hT.le he hL.le
    hbad htail hthreshold₁ hmass₁
  have hm₂ := localized_column_mass_pos_of_bad_pair hA.le hT.le he hL.le
    hbad htail hthreshold₁ hmass₂
  have hU₁ : (U y₁).Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty.mp hh] at hm₁
    simp at hm₁
  have hU₂ : (U y₂).Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty.mp hh] at hm₂
    simp at hm₂
  refine ⟨hU₁, hU₂, ?_⟩
  apply localized_pair_tail_absorption hA.le hT.le he hbad htail hthreshold₂
  simpa only [A, mul_pow] using hlevels.2

end RicciFlow.VolumeDichotomy
