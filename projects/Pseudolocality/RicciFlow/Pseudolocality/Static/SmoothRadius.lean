/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Static.SmoothLevels
import RicciFlow.Analysis.Manifold.Coarea.SuperlevelDerivative

/-! # Radius decrease and canonical rearrangement Lipschitz bounds from source geometry -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Pseudolocality.Static
open RicciFlow.Analysis.Manifold RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Analysis.Rearrangement RicciFlow.Analysis.Integration.Measure
open RicciFlow.Geometry.Comparison.Isoperimetry
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual source isoperimetry and a bound for the actual smooth gradient
produce quantitative decrease of the actual distribution radius. Singular
variation of the distribution is retained. -/
theorem distributionRadius_decrease (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {δ : ℝ} (hδ : δ < 1) {U : Set M}
    (hiso : SmoothTestIsoperimetryOn g δ U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) {L : ℝ} (hL : 0 < L)
    (hbound : ∀ x, Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) ≤ L)
    {A : ℝ} (hlevels : ∀ s ∈ Ioo 0 A, ∃ x, s < f x)
    {a b : ℝ} (ha : a ∈ Ioo 0 A) (hb : b ∈ Ioo 0 A) (hab : a ≤ b) :
    ((1 - δ) ^ (1 / ((n + 1 : ℕ) : ℝ)) / L) * (b - a) ≤
      distributionRadius (n + 1) (riemannianVolumeMeasure (I := I) (M := M) g) f a -
        distributionRadius (n + 1) (riemannianVolumeMeasure (I := I) (M := M) g) f b := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨N, _, hN, _, _, hreg, _⟩ := exists_compact_null_regular_values hf hc A
  let F' : ℝ → ℝ := fun s => -(∫ x in {x | f x = s},
    (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
      ∂riemannianHausdorffMeasure g n)
  apply distributionRadius_decrease_of_ae_volume_derivative μ (Nat.succ_pos n) hc
    (F' := F') ?_ ha hb hab
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hN)] with s hs hsN
  refine ⟨hasDerivAt_superlevel_volume g hf hc hs.1 (hreg s hsN),
    real_superlevel_pos μ hf.continuous hc hs.1.le (hlevels s hs), ?_⟩
  have harea := surfaceFactor_le_level_area g hn hδ hiso hf hc hU hs.1 (hreg s hsN)
  have hco := level_area_le_mul_inverseGradient g hf hc hs.1 (hreg s hsN)
    (fun x _ => hbound x)
  dsimp only [F']
  rw [neg_neg, div_mul_eq_mul_div]
  apply (div_le_iff₀ hL).mpr
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, mul_comm L] using harea.trans hco

/-- The prescribed canonical rearrangement is globally Lipschitz with the
coefficient obtained from the actual source isoperimetry and gradient bound. -/
theorem lipschitzWith_decreasingRearrangement (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {δ : ℝ} (hδ : δ < 1) {U : Set M}
    (hiso : SmoothTestIsoperimetryOn g δ U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) {L : ℝ} (hL : 0 < L)
    (hbound : ∀ x, Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) ≤ L)
    {A : ℝ} (hA : 0 ≤ A) (hlevels : ∀ s ∈ Ioo 0 A, ∃ x, s < f x) :
    LipschitzWith (Real.toNNReal ((1 - δ) ^ (1 / ((n + 1 : ℕ) : ℝ)) / L))⁻¹
      (decreasingRearrangement (n + 1) (riemannianVolumeMeasure (I := I) (M := M) g) f A) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hp : 0 < (1 - δ) ^ (1 / ((n + 1 : ℕ) : ℝ)) / L :=
    div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hδ) _) hL
  apply RicciFlow.Analysis.Rearrangement.lipschitzWith_decreasingRearrangement
    μ (n + 1) hc hA (Real.toNNReal_pos.mpr hp)
  intro a ha b hb hab
  rw [Real.coe_toNNReal _ hp.le]
  exact distributionRadius_decrease g hn hδ hiso hf hc hU hL hbound hlevels ha hb hab.le

end RicciFlow.Pseudolocality.Static
