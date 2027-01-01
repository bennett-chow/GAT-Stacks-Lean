/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Static.SmoothEnergy
import RicciFlow.Geometry.Comparison.Isoperimetry.Constant
import RicciFlow.Analysis.Rearrangement.CompactCap
import RicciFlow.Analysis.Rearrangement.Equimeasurability

/-! # Canonical Polya--Szego rearrangement from local source isoperimetry -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace RicciFlow.Pseudolocality.Static
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Analysis.Rearrangement
open RicciFlow.Analysis.Integration.Measure RicciFlow.Geometry.Comparison.Isoperimetry
open RicciFlow.Geometry.Manifold
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every nonnegative smooth compact test has its canonical equimeasurable
compact Lipschitz Euclidean rearrangement, with the precise original positive
isoperimetric constant. Squared mass and entropy are preserved, and both actual
gradient energies are finite. The zero function and empty source are included. -/
theorem exists_canonical_polyaSzego (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {K : ℝ} (hK : 0 < K) {U : Set M}
    (hiso : ∀ Ω : Set M, IsOpen Ω → IsPreconnected Ω → HasRegularBoundary I ∞ Ω →
      IsCompact (closure Ω) → closure Ω ⊆ U →
      ENNReal.ofReal K * (riemannianVolumeMeasure (I := I) (M := M) g Ω) ^ n ≤
        boundaryArea g Ω ^ (n + 1))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) (hlo : ∀ x, 0 ≤ f x) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    ∃ A : ℝ, 0 ≤ A ∧ (∀ x, f x ≤ A) ∧
      (∀ s ∈ Ioo 0 A, ∃ x, s < f x) ∧
      let fStar := decreasingRearrangement (n + 1) μ f A
      HasCompactSupport fStar ∧ (∃ C : ℝ≥0, LipschitzWith C fStar) ∧
      (∀ x, 0 ≤ fStar x) ∧
      (∀ s : ℝ, 0 ≤ s → volume {x | s < fStar x} = μ {x | s < f x}) ∧
      (∫ x, fStar x ^ 2) = ∫ x, f x ^ 2 ∂μ ∧
      (∫ x, fStar x ^ 2 * Real.log (fStar x ^ 2)) =
        (∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂μ) ∧
      Integrable (fun x => ‖gradient fStar x‖ ^ 2) volume ∧
      Integrable (fun x => g.inner x (gradientFun g f x) (gradientFun g f x)) μ ∧
      (∫ x, ‖gradient fStar x‖ ^ 2) ≤
        ((euclideanConstant (n + 1)).toReal / K) ^ (2 / ((n + 1 : ℕ) : ℝ)) *
          (∫ x, g.inner x (gradientFun g f x) (gradientFun g f x) ∂μ) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨A, hA, hhi, hlevels⟩ := exists_nonneg_upper_level_cap hf.continuous hc
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  obtain ⟨hδ, hsource⟩ := smoothTestIsoperimetryOn_of_constant g hdim hK (by
    simpa only [finrank_euclideanSpace_fin, Nat.add_sub_cancel] using hiso)
  simp only [finrank_euclideanSpace_fin] at hδ hsource
  let δ := 1 - K / (euclideanConstant (n + 1)).toReal
  have hβ : 0 < isoperimetricFactor (n + 1) K :=
    isoperimetricFactor_pos (Nat.succ_pos n) hK
  have hfactor : (1 - δ) ^ (1 / ((n + 1 : ℕ) : ℝ)) =
      isoperimetricFactor (n + 1) K := by
    unfold δ isoperimetricFactor
    congr 1
    ring
  obtain ⟨L, hL, hbound⟩ := exists_pos_metricGradientNorm_bound g hf hc
  have hlip := lipschitzWith_decreasingRearrangement g hn hδ hsource hf hc hU
    hL hbound hA hlevels
  have henergy := integral_gradient_decreasingRearrangement_le g hn hδ hsource
    hf hc hU hlo hA hhi hlevels
  rw [hfactor] at henergy
  obtain ⟨_, _, _, _, _, _, _, _, _, hiStar, _⟩ :=
    exists_regular_values_radial_energy g hn hδ hsource hf hc hU hA hlevels
  refine ⟨A, hA, hhi, hlevels, hasCompactSupport_decreasingRearrangement μ (n + 1) hc hA,
    ⟨_, hlip⟩, (fun x => (decreasingRearrangement_mem_Icc (n + 1) μ f hA x).1),
    (fun s hs => measure_superlevel_decreasingRearrangement μ (Nat.succ_pos n)
      hf.continuous hc hA hhi hs),
    integral_sq_decreasingRearrangement μ (Nat.succ_pos n) hf.continuous hc hlo hA hhi,
    integral_sq_log_decreasingRearrangement μ (Nat.succ_pos n) hf.continuous hc hlo hA hhi,
    hiStar, integrable_metric_gradient_energy g hf hc, ?_⟩
  rw [← isoperimetricFactor_inv_sq hK.le, mul_comm, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hβ 2)).mpr
  simpa only [mul_comm] using henergy


end RicciFlow.Pseudolocality.Static
