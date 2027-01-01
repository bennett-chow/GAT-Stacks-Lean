/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.LocalJordanComparison
import CheegerColdingNaber.Analysis.MeasureTheory.LocallyFiniteJordanIntegral
import CheegerColdingNaber.Analysis.Elliptic.LocallyFiniteLaplacianJordan

/-! Local correction measures bound the actual native Jordan variation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A positive correction measure controls the variation of any native Jordan
pair with the same local test identity. No finite-total-mass assumption or
absolute continuity of the positive part is imposed. -/
theorem jordan_variation_le_local_laplacian_correction
    (g : SmoothRiemannianMetric I M) {q b : M → ℝ}
    (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x)
    {P N ν : Measure M} [P.Regular] [N.Regular] [ν.Regular]
    (hPN : P ⟂ₘ N) {A : Set M} (hA : IsOpen A)
    (hpair : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ A →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        (∫ x, φ x ∂P) - ∫ x, φ x ∂N)
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ A →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν) :
    (P + N) A ≤ ν A +
      ((riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (b x))) A := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let ρ := μ.withDensity (fun x => ENNReal.ofReal (b x))
  let : IsLocallyFiniteMeasure ρ := IsLocallyFiniteMeasure.withDensity_ofReal hb
  let P' := ν - ρ
  let N' := ρ - ν
  have hP' : P' ≤ ν := Measure.sub_le
  have hN' : N' ≤ ρ := Measure.sub_le
  let : IsLocallyFiniteMeasure P' := Measure.isLocallyFiniteMeasure_of_le hP'
  let : IsLocallyFiniteMeasure N' := Measure.isLocallyFiniteMeasure_of_le hN'
  have hm : Measurable (fun x => ENNReal.ofReal (b x)) :=
    ENNReal.measurable_ofReal.comp hb.measurable
  have hρ (φ : C^∞⟮I, M; ℝ⟯) : (∫ x, φ x ∂ρ) = ∫ x, b x * φ x ∂μ := by
    rw [show ρ = μ.withDensity (fun x => ENNReal.ofReal (b x)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hm
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hb0 _), smul_eq_mul]
  have heq := jordan_measures_restrict_eq_of_integral_eq_smooth_supported
    (I := I) (P' := P') (N' := N') hPN
    (Measure.mutuallySingular_sub_of_sigmaFinite ν ρ) hA (by
      intro φ hφ hs
      have hd := Measure.integral_sub_eq_integral_measure_sub_sub_of_compact
        ν ρ φ.contMDiff.continuous hφ
      rw [hρ] at hd
      have ht := hν φ hφ hs
      rw [hpair φ hφ hs] at ht
      change (∫ x, φ x ∂ν) - (∫ x, b x * φ x ∂μ) =
        (∫ x, φ x ∂P') - ∫ x, φ x ∂N' at hd
      linarith)
  have hp := congrArg (fun m : Measure M => m univ) heq.1
  have hn := congrArg (fun m : Measure M => m univ) heq.2
  simp only [Measure.restrict_apply_univ] at hp hn
  rw [Measure.add_apply, hp, hn]
  exact add_le_add (Measure.le_iff.mp hP' A hA.measurableSet)
    (Measure.le_iff.mp hN' A hA.measurableSet)
end DifferentialGeometry
