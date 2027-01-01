/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Geometry
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # From the partition function to potential-sublevel volume

Source: `VolumeDichotomy02.tex`, final paragraph of the proof of Theorem `thm:main`,
immediately after equation `eq:partition`: on `{f ≤ T}`, the Gaussian is at least
`exp (-1)`, hence `Vol {f ≤ T} ≤ Z(T) / (c * exp (-1))`.
Integrability is essential: no conclusion uses the default value of a divergent
Bochner integral. Volumes remain in `ENNReal`, including before finiteness is proved.
-/

noncomputable section
open Set MeasureTheory
namespace RicciFlow.VolumeDichotomy

variable {X : Type*} [MeasurableSpace X]

omit [MeasurableSpace X] in
/-- The quantitative lower bound on the same potential sublevel and parameter. -/
theorem gaussianWeight_ge_exp_neg_one (f : X → ℝ) {T : ℝ} (hT : 0 < T)
    {x : X} (hx : f x ≤ T) : Real.exp (-1) ≤ gaussianWeight f T x := by
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ hT).mpr
  linarith

/-- The positive calibration and genuine integrability turn the partition
function into an extended-real bound for sublevel volume. -/
theorem sublevel_volume_le_partition (μ : Measure X) (f F : X → ℝ)
    {c T : ℝ} (hc : 0 < c) (hF : ∀ x, c ≤ F x) (hT : 0 < T)
    (hi : Integrable (fun x => F x * gaussianWeight f T x) μ) :
    μ {x | f x ≤ T} ≤
      ENNReal.ofReal (partitionFunction μ f F T / (c * Real.exp (-1))) := by
  have ha : 0 < c * Real.exp (-1) := mul_pos hc (Real.exp_pos _)
  have hnonneg (x : X) : 0 ≤ F x * gaussianWeight f T x :=
    mul_nonneg (hc.le.trans (hF x)) (Real.exp_pos _).le
  have hb := (hi.div_const (c * Real.exp (-1))).measure_le_integral
    (ae_of_all μ (fun x => div_nonneg (hnonneg x) ha.le))
    (s := {x | f x ≤ T}) (fun x hx => by
      apply (le_div_iff₀ ha).mpr
      simp only [one_mul]
      exact mul_le_mul (hF x) (gaussianWeight_ge_exp_neg_one f hT hx)
        (Real.exp_pos _).le (hc.le.trans (hF x)))
  simpa only [integral_div, partitionFunction] using hb

/-- A partition estimate above an arbitrary threshold controls every sublevel
with parameter at least one. The larger fixed constant covers the initial range
by monotonicity of measure, without an extra finite-sublevel-volume hypothesis. -/
theorem sublevel_linear_of_partition_linear (μ : Measure X) (f F : X → ℝ)
    {c C T₀ : ℝ} (hc : 0 < c) (hF : ∀ x, c ≤ F x) (hC : 0 < C)
    (hi : ∀ T, T₀ ≤ T → Integrable (fun x => F x * gaussianWeight f T x) μ)
    (hZ : ∀ T, T₀ ≤ T → partitionFunction μ f F T ≤ C * T) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      μ {x | f x ≤ T} ≤ ENNReal.ofReal (D * T) := by
  let R : ℝ := max 1 T₀
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ha : 0 < c * Real.exp (-1) := mul_pos hc (Real.exp_pos _)
  refine ⟨C * R / (c * Real.exp (-1)), div_pos (mul_pos hC hRpos) ha, ?_⟩
  intro T hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hRT : T ≤ R * T := by nlinarith
  have hthreshold : T₀ ≤ R * T :=
    (le_max_right 1 T₀).trans (by nlinarith)
  calc
    μ {x | f x ≤ T} ≤ μ {x | f x ≤ R * T} :=
      measure_mono (fun x hx => hx.trans hRT)
    _ ≤ ENNReal.ofReal (partitionFunction μ f F (R * T) / (c * Real.exp (-1))) :=
      sublevel_volume_le_partition μ f F hc hF (mul_pos hRpos hTpos) (hi _ hthreshold)
    _ ≤ ENNReal.ofReal ((C * R / (c * Real.exp (-1))) * T) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        partitionFunction μ f F (R * T) / (c * Real.exp (-1)) ≤
            C * (R * T) / (c * Real.exp (-1)) :=
          div_le_div_of_nonneg_right (hZ _ hthreshold) ha.le
        _ = _ := by ring

section Riemannian

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Recover the existing ball pipeline's full potential-volume contract from
partition control and the independently supplied geometric ball inclusion. -/
theorem potentialVolumeStage_of_partition_linear (g : SmoothRiemannianMetric I M)
    (f F : M → ℝ) {c C T₀ : ℝ} (hc : 0 < c) (hF : ∀ x, c ≤ F x)
    (hC : 0 < C)
    (hi : ∀ T, T₀ ≤ T → Integrable (fun x => F x * gaussianWeight f T x)
      (riemannianVolumeMeasure I M g))
    (hZ : ∀ T, T₀ ≤ T → partitionFunction (riemannianVolumeMeasure I M g) f F T ≤ C * T)
    (hball : ∀ o : M, ∃ A : ℝ, 1 ≤ A ∧ ∀ r : ℝ, 1 ≤ r →
      riemannianBallOf g o r ⊆ {x | f x ≤ A * r^2}) :
    Nonempty (PotentialVolumeStage g f) := by
  obtain ⟨D, hD, hsublevel⟩ := sublevel_linear_of_partition_linear
    (riemannianVolumeMeasure I M g) f F hc hF hC hi hZ
  exact ⟨⟨D, hD, hsublevel, hball⟩⟩

end Riemannian
end RicciFlow.VolumeDichotomy
