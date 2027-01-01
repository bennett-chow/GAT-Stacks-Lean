/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Static.SmoothRadius
import RicciFlow.Analysis.Rearrangement.CanonicalEnergy

/-! # Produced regular-value energy data for the actual canonical rearrangement -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal NNReal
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

/-- One produced compact null exceptional-value set gives the exact finite
radial energy identity for the prescribed rearrangement. The denominator is
the positive actual reciprocal-gradient level integral, and its negative is
the derivative of actual source superlevel volume on the same set. -/
theorem exists_regular_values_radial_energy (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {δ : ℝ} (hδ : δ < 1) {U : Set M}
    (hiso : SmoothTestIsoperimetryOn g δ U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) {A : ℝ} (hA : 0 ≤ A)
    (hlevels : ∀ s ∈ Ioo 0 A, ∃ x, s < f x) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let B := fun s => ∫ x in {x | f x = s},
      (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
        ∂riemannianHausdorffMeasure g n
    let Q := fun s => (((n + 1 : ℕ) : ℝ) * volume.real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
      distributionRadius (n + 1) μ f s ^ n) ^ 2 / B s
    ∃ N : Set ℝ, IsCompact N ∧ volume N = 0 ∧ 0 ∈ N ∧ A ∈ N ∧
      (∀ s ∉ N, ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      (∀ s ∈ Ioo 0 A \ N, HasDerivAt (fun t => μ.real {x | t < f x}) (-B s) s) ∧
      (∀ s ∈ Ioo 0 A \ N, 0 < B s) ∧
      IntegrableOn Q (Ioo 0 A \ N) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
        ‖gradient (decreasingRearrangement (n + 1) μ f A) x‖ ^ 2) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        ‖gradient (decreasingRearrangement (n + 1) μ f A) x‖ ^ 2) =
          ∫ s in Ioo 0 A \ N, Q s := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let β := (1 - δ) ^ (1 / ((n + 1 : ℕ) : ℝ))
  have hβ : 0 < β := Real.rpow_pos_of_pos (sub_pos.mpr hδ) _
  obtain ⟨L, hL, hbound⟩ := exists_pos_metricGradientNorm_bound g hf hc
  let c : ℝ≥0 := Real.toNNReal (β / L)
  have hcp : 0 < c := Real.toNNReal_pos.mpr (div_pos hβ hL)
  have hgap : ∀ a ∈ Ioo 0 A, ∀ b ∈ Ioo 0 A, a < b →
      (c : ℝ) * (b - a) ≤ distributionRadius (n + 1) μ f a -
        distributionRadius (n + 1) μ f b := by
    intro a ha b hb hab
    rw [Real.coe_toNNReal _ (div_pos hβ hL).le]
    exact distributionRadius_decrease g hn hδ hiso hf hc hU hL hbound hlevels ha hb hab.le
  obtain ⟨N, hNc, hN, h0, hcap, hreg, _⟩ := exists_compact_null_regular_values hf hc A
  let B := fun s => ∫ x in {x | f x = s},
    (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)))⁻¹
      ∂riemannianHausdorffMeasure g n
  have hF (s : ℝ) (hs : s ∈ Ioo 0 A \ N) :
      HasDerivAt (fun t => μ.real {x | t < f x}) (-B s) s :=
    hasDerivAt_superlevel_volume g hf hc hs.1.1 (hreg s hs.2)
  have hpos (s : ℝ) (hs : s ∈ Ioo 0 A \ N) : 0 < B s :=
    level_inverseGradient_pos g hn hδ hiso hf hc hU hs.1.1 (hreg s hs.2) (hlevels s hs.1)
  have hneg (s : ℝ) (hs : s ∈ Ioo 0 A \ N) : -B s < 0 := neg_neg_of_pos (hpos s hs)
  refine ⟨N, hNc, hN, h0, hcap, hreg, hF, hpos, ?_, ?_, ?_⟩
  · have hi := integrableOn_decreasingRearrangement_energy μ (Nat.succ_pos n)
      hf.continuous hc hA hcp hgap hlevels (isOpen_Ioo.sdiff hNc.isClosed)
      sdiff_subset hF hneg
    simpa only [neg_neg, Nat.succ_eq_add_one, Nat.add_sub_cancel] using hi
  · exact integrable_gradient_radial_cappedInverse volume hA hcp
      ((antitoneOn_distributionRadius μ (n + 1) hc).mono Icc_subset_Ici_self) hgap
  · have he := integral_gradient_decreasingRearrangement μ (Nat.succ_pos n)
      hf.continuous hc hA hcp hgap hlevels hNc.isClosed hN h0 hcap hF hneg
    simpa only [neg_neg, Nat.succ_eq_add_one, Nat.add_sub_cancel] using he

end RicciFlow.Pseudolocality.Static
