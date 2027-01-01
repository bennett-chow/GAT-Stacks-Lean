/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Static.RadialEnergy
import RicciFlow.Analysis.Manifold.Coarea.Energy

/-! # Actual manifold-to-Euclidean rearrangement energy comparison -/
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

/-- The actual source isoperimetric inequality gives the sharp relative energy
comparison for the prescribed spherical rearrangement. The exceptional set,
gradient bound and regular-level derivative are constructed from the input. -/
theorem integral_gradient_decreasingRearrangement_le (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ n) {δ : ℝ} (hδ : δ < 1) {U : Set M}
    (hiso : SmoothTestIsoperimetryOn g δ U)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) (hlo : ∀ x, 0 ≤ f x)
    {A : ℝ} (hA : 0 ≤ A) (hhi : ∀ x, f x ≤ A)
    (hlevels : ∀ s ∈ Ioo 0 A, ∃ x, s < f x) :
    ((1 - δ) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ 2 *
      (∫ x : EuclideanSpace ℝ (Fin (n + 1)),
        ‖gradient (decreasingRearrangement (n + 1)
          (riemannianVolumeMeasure (I := I) (M := M) g) f A) x‖ ^ 2) ≤
      ∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let β := (1 - δ) ^ (1 / ((n + 1 : ℕ) : ℝ))
  have hβ : 0 < β := Real.rpow_pos_of_pos (sub_pos.mpr hδ) _
  obtain ⟨N, hNc, hN, h0, hcap, hreg, _, _, hiStar, _, heStar⟩ :=
    exists_regular_values_radial_energy g hn hδ hiso hf hc hU hA hlevels
  obtain ⟨hi, he⟩ := integral_gradient_energy_regular_values g hf hc hlo hhi
    hNc.measurableSet hN h0 hcap
  rw [heStar, he, ← integral_const_mul]
  apply setIntegral_mono_on (hiStar.const_mul (β ^ 2)) hi
    (isOpen_Ioo.sdiff hNc.isClosed).measurableSet
  intro s hs
  have hB := level_inverseGradient_pos g hn hδ hiso hf hc hU hs.1.1
    (hreg s hs.2) (hlevels s hs.1)
  have hsurface := surfaceFactor_le_level_area g hn hδ hiso hf hc hU hs.1.1 (hreg s hs.2)
  have hcs := level_area_sq_le_gradient_mul_inverseGradient g hf hc hs.1.1 (hreg s hs.2)
  have hsquare := (sq_le_sq₀ (mul_nonneg hβ.le
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (pow_nonneg (distributionRadius_nonneg (n + 1) μ f s) n)))
    measureReal_nonneg).mpr hsurface
  simp only [mul_pow] at hsquare
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hB).mpr
  simpa only [mul_pow] using hsquare.trans hcs

end RicciFlow.Pseudolocality.Static
