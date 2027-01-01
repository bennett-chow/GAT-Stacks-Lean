/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Static.SmoothRadius
import RicciFlow.Geometry.Comparison.Isoperimetry.Constant

/-! # Complete actual distribution-radius properties with the original constant -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Pseudolocality.Static
open RicciFlow.Analysis.Rearrangement RicciFlow.Analysis.Integration.Measure
open RicciFlow.Geometry.Comparison.Isoperimetry RicciFlow.Geometry.Manifold
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Finite volume, monotonicity, right continuity, positivity, endpoint value
and quantitative decrease for the actual radius, with the original arbitrary
positive isoperimetric constant. The cap hypotheses express its upper value
without assuming any regularity of the whole distribution. -/
theorem distributionRadius_properties_of_constant (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {K : ℝ} (hK : 0 < K) {U : Set M}
    (hiso : ∀ Ω : Set M, IsOpen Ω → IsPreconnected Ω → HasRegularBoundary I ∞ Ω →
      IsCompact (closure Ω) → closure Ω ⊆ U →
      ENNReal.ofReal K * (riemannianVolumeMeasure (I := I) (M := M) g Ω) ^ n ≤
        boundaryArea g Ω ^ (n + 1))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) {L : ℝ} (hL : 0 < L)
    (hbound : ∀ x, Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) ≤ L)
    {A : ℝ} (hhi : ∀ x, f x ≤ A) (hlevels : ∀ s ∈ Ioo 0 A, ∃ x, s < f x) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let r := distributionRadius (n + 1) μ f
    (∀ s : ℝ, 0 ≤ s → μ {x | s < f x} < (⊤ : ℝ≥0∞)) ∧
      AntitoneOn r (Ici 0) ∧
      (∀ s : ℝ, 0 ≤ s → ContinuousWithinAt r (Ici s) s) ∧
      (∀ s ∈ Ico 0 A, 0 < r s) ∧ r A = 0 ∧
      0 < isoperimetricFactor (n + 1) K / L ∧
      ∀ a ∈ Ioo 0 A, ∀ b ∈ Ioo 0 A, a ≤ b →
        (isoperimetricFactor (n + 1) K / L) * (b - a) ≤ r a - r b := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  obtain ⟨hδ, hsource⟩ := smoothTestIsoperimetryOn_of_constant g hdim hK (by
    simpa only [finrank_euclideanSpace_fin, Nat.add_sub_cancel] using hiso)
  simp only [finrank_euclideanSpace_fin] at hδ hsource
  have hfactor : (1 - (1 - K / (euclideanConstant (n + 1)).toReal)) ^
      (1 / ((n + 1 : ℕ) : ℝ)) = isoperimetricFactor (n + 1) K := by
    unfold isoperimetricFactor
    congr 1
    ring
  refine ⟨fun _ hs => measure_superlevel_lt_top μ hc hs,
    antitoneOn_distributionRadius μ (n + 1) hc,
    fun _ hs => continuousWithinAt_distributionRadius μ (n + 1) hf.continuous hc hs,
    ?_, distributionRadius_eq_zero_of_forall_le (Nat.succ_pos n) μ hhi,
    div_pos (isoperimetricFactor_pos (Nat.succ_pos n) hK) hL, ?_⟩
  · intro s hs
    obtain ⟨x, hx⟩ := hlevels ((s + A) / 2) ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩
    exact distributionRadius_pos μ (n + 1) hf.continuous hc hs.1 ⟨x, by linarith [hs.2]⟩
  · intro a ha b hb hab
    have h := distributionRadius_decrease g hn hδ hsource hf hc hU hL hbound hlevels ha hb hab
    rwa [hfactor] at h

end RicciFlow.Pseudolocality.Static
