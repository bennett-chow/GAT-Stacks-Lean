/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.BufferedVolumeComparison
import RicciFlow.Analysis.Estimates.LogDifference
import RicciFlow.Geometry.Comparison.VolumeRatioModelChange

/-! The actual entropy budget with distinct cutoff and pinching tolerances. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.VolumeComparison RicciFlow.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {p : M} {δ Ccut : ℝ}

/-- Changing the negative model in the logarithmic conclusion to the chosen
pinching model costs at most `δ(n-1)√t`. -/
theorem LocalEntropySetup.ComparesVolumeAtTolerance.approximates_chosen_model
    {A : LocalEntropySetup g p δ Ccut} {n : ℕ} {Cerror ε K σ R T : ℝ}
    (h : A.ComparesVolumeAtTolerance n Cerror ε K σ R T)
    (hg : RiemannianMetricComplete g) (hδ : 0 ≤ δ)
    (hKlo : -(δ ^ 2) ≤ K) (hK : K ≤ 0) {x : M}
    (hx : x ∈ riemannianBallOf g p R) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T)
    (ht10 : t ≤ 10)
    (hpinch : |(smoothVolumeRatio g K x (Real.sqrt t * σ⁻¹)).toReal -
      (smoothVolumeRatio g K x (Real.sqrt t * σ)).toReal| ≤ σ) :
    |A.entropy n Cerror t x - Real.log (smoothVolumeRatio g K x (Real.sqrt t)).toReal| ≤
      ε + δ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt t := by
  have hcompare := h x hx t ht ht10 hpinch
  have hmodel := smoothVolumeRatio_log_change_model g hg hδ le_rfl
    (neg_nonpos.mpr (sq_nonneg δ)) hKlo hK x (Real.sqrt_pos.mpr ht.1)
  exact (abs_sub_le _ _ _).trans (add_le_add hcompare hmodel)

/-- Two source comparisons give a budget expressed entirely in the chosen
pinching model, with both model-change errors and the logarithmic loss visible. -/
theorem LocalEntropySetup.ComparesVolumeAtTolerance.entropy_drop_chosen_model
    {A : LocalEntropySetup g p δ Ccut} {n : ℕ} {Cerror ε K σ R T : ℝ}
    (h : A.ComparesVolumeAtTolerance n Cerror ε K σ R T)
    (hg : RiemannianMetricComplete g) (hδ : 0 ≤ δ)
    (hKlo : -(δ ^ 2) ≤ K) (hK : K ≤ 0) {x : M}
    (hx : x ∈ riemannianBallOf g p R) {a b c : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) T) (hb : b ∈ Ioc (0 : ℝ) T)
    (ha10 : a ≤ 10) (hb10 : b ≤ 10)
    (hpa : |(smoothVolumeRatio g K x (Real.sqrt a * σ⁻¹)).toReal -
      (smoothVolumeRatio g K x (Real.sqrt a * σ)).toReal| ≤ σ)
    (hpb : |(smoothVolumeRatio g K x (Real.sqrt b * σ⁻¹)).toReal -
      (smoothVolumeRatio g K x (Real.sqrt b * σ)).toReal| ≤ σ)
    (hc : 0 < c)
    (hca : c ≤ (smoothVolumeRatio g K x (Real.sqrt a)).toReal)
    (hcb : c ≤ (smoothVolumeRatio g K x (Real.sqrt b)).toReal) :
    |A.entropy n Cerror a x - A.entropy n Cerror b x| ≤ 2 * ε +
      δ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (Real.sqrt a + Real.sqrt b) +
      |(smoothVolumeRatio g K x (Real.sqrt a)).toReal -
        (smoothVolumeRatio g K x (Real.sqrt b)).toReal| / c := by
  have he := abs_sub_le_of_log_approximations hc hca hcb
    (h.approximates_chosen_model hg hδ hKlo hK hx ha ha10 hpa)
    (h.approximates_chosen_model hg hδ hKlo hK hx hb hb10 hpb)
  calc
    _ ≤ _ := he
    _ = _ := by ring

end CheegerJiangNaber
