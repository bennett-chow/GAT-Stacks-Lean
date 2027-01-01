/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Pullback
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import RicciFlow.MeasureTheory.Measure.JacobianReweighting

/-!
# Actual Jacobian measures of a smooth diffeomorphism

The unweighted Jacobian is the canonical volume-density ratio between the
pullback metric and the original metric. Its pushforward identity is derived
from the pinned geometric volume construction, not supplied as a hypothesis.

The manifold need not be compact or metrically complete. All measures use its
canonical Borel sigma-algebra.
-/

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical Riemannian Jacobian satisfies the actual change-of-variables
identity for a smooth diffeomorphism on a possibly noncompact manifold. -/
theorem map_riemannianJacobian_eq_volume
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M) :
    MeasureTheory.Measure.map (Φ : M → M)
      ((riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal
          (riemannianVolumeDensity g (Diffeomorph.pullbackMetric g Φ) x))) =
      riemannianVolumeMeasure I M g := by
  rw [← riemannianVolumeMeasure_eq_withDensity,
    riemannianVolumeMeasure_pullback,
    MeasureTheory.Measure.map_map Φ.continuous.measurable Φ.symm.continuous.measurable]
  simp [Function.comp_def]
/-- Reweighting the Riemannian volume by a positive measurable density produces
its actual weighted change-of-variables Jacobian. -/
theorem map_weightedRiemannianJacobian_eq_measure
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    {m : M → ℝ} (hm : Measurable m) (hmpos : ∀ x, 0 < m x) :
    MeasureTheory.Measure.map (Φ : M → M)
      (((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x))).withDensity
        (fun x => ENNReal.ofReal
          (riemannianVolumeDensity g (Diffeomorph.pullbackMetric g Φ) x *
            m (Φ x) / m x))) =
      (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (m x)) := by
  let J : M → ℝ := riemannianVolumeDensity g (Diffeomorph.pullbackMetric g Φ)
  let b : M → ℝ≥0∞ := fun x => ENNReal.ofReal (m x)
  let j : M → ℝ≥0∞ := fun x => ENNReal.ofReal (J x)
  have hb : Measurable b := ENNReal.measurable_ofReal.comp hm
  have hj : Measurable j :=
    ENNReal.measurable_ofReal.comp
      (riemannianVolumeDensity_contMDiff (I := I) g
        (Diffeomorph.pullbackMetric g Φ)).continuous.measurable
  have he (x : M) :
      ENNReal.ofReal (J x * m (Φ x) / m x) = j x * b (Φ x) / b x := by
    dsimp only [j, b]
    rw [ENNReal.ofReal_div_of_pos (hmpos x),
      ENNReal.ofReal_mul (riemannianVolumeDensity_pos
        (I := I) g (Diffeomorph.pullbackMetric g Φ) x).le]
  have heμ := withDensity_congr_ae
    (μ := (riemannianVolumeMeasure I M g).withDensity b)
    (Filter.Eventually.of_forall he)
  change MeasureTheory.Measure.map (Φ : M → M)
    (((riemannianVolumeMeasure I M g).withDensity b).withDensity
      (fun x => ENNReal.ofReal (J x * m (Φ x) / m x))) =
      (riemannianVolumeMeasure I M g).withDensity b
  rw [heμ]
  exact MeasureTheory.map_withDensity_reweighted_jacobian
    (μ := riemannianVolumeMeasure I M g) (ν := riemannianVolumeMeasure I M g)
    (φ := (Φ : M → M)) (j := j) (b := b) (c := b)
    Φ.continuous.measurable hj hb hb
    (Filter.Eventually.of_forall (fun x => ne_of_gt (ENNReal.ofReal_pos.mpr (hmpos x))))
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_ne_top))
    (map_riemannianJacobian_eq_volume g Φ)

omit [I.Boundaryless] in
/-- The weighted geometric Jacobian is strictly positive. -/
theorem weightedRiemannianJacobian_pos
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    {m : M → ℝ} (hmpos : ∀ x, 0 < m x) (x : M) :
    0 < riemannianVolumeDensity g (Diffeomorph.pullbackMetric g Φ) x *
      m (Φ x) / m x :=
  div_pos (mul_pos (riemannianVolumeDensity_pos g _ x) (hmpos (Φ x))) (hmpos x)

omit [I.Boundaryless] in
/-- A smooth positive reference density gives a smooth weighted Jacobian. -/
theorem weightedRiemannianJacobian_contMDiff
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ, ℝ) ∞ m) (hmpos : ∀ x, 0 < m x) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => riemannianVolumeDensity g (Diffeomorph.pullbackMetric g Φ) x *
        m (Φ x) / m x) := by
  exact ((riemannianVolumeDensity_contMDiff g _).mul (hm.comp Φ.contMDiff)).div₀
    hm (fun x => ne_of_gt (hmpos x))
end DifferentialGeometry.Integral.Measure

