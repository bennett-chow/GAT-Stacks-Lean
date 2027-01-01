/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.MeasureTheory.LocallyFiniteJordanIntegral
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalLaplacianSingularSupport

/-! Native locally finite Jordan measures for an actual Laplacian correction. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A regular locally finite Laplacian correction canonically yields mutually
singular positive and negative Radon measures on the whole domain. The negative
part is bounded by the original density; singular mass is nonnegative and
confined to the original zero-set boundary. Neither total mass is assumed finite. -/
theorem exists_locallyFinite_jordan_measures_of_laplacian_correction
    (g : SmoothRiemannianMetric I M) {q b : M → ℝ}
    (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x)
    (hq : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ q {x | q x = 0}ᶜ)
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν) :
    ∃ P N : Measure M, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≤ (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (b x)) ∧
      N.singularPart (riemannianVolumeMeasure I M g) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I M g) (frontier {x | q x = 0})ᶜ = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let ρ := μ.withDensity (fun x => ENNReal.ofReal (b x))
  let : IsLocallyFiniteMeasure ρ := IsLocallyFiniteMeasure.withDensity_ofReal hb
  let P := ν - ρ
  let N := ρ - ν
  have hP : P ≤ ν := Measure.sub_le
  have hN : N ≤ ρ := Measure.sub_le
  let : IsLocallyFiniteMeasure P := Measure.isLocallyFiniteMeasure_of_le hP
  let : IsLocallyFiniteMeasure N := Measure.isLocallyFiniteMeasure_of_le hN
  have hNac : N ≪ μ := (Measure.absolutelyContinuous_of_le hN).trans
    (withDensity_absolutelyContinuous μ _)
  have hνs := singularPart_inter_compl_frontier_zero_eq_zero_of_local_laplacian
    g hb isOpen_univ (by simpa only [univ_inter] using hq) (fun φ hφ _ => hν φ hφ)
  let C : Set M := (frontier {x | q x = 0})ᶜ
  have hC : MeasurableSet C := isClosed_frontier.measurableSet.compl
  have hνC : ν.restrict C ≪ μ := by
    rw [← Measure.singularPart_add_rnDeriv ν μ, Measure.restrict_add,
      Measure.restrict_eq_zero.mpr (by simpa only [univ_inter] using hνs), zero_add]
    exact Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous μ _)
  have hPC : P.restrict C ≪ μ :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono Subset.rfl hP)).trans hνC
  have hPs : P.singularPart μ C = 0 := by
    rw [← Measure.restrict_eq_zero, ← Measure.singularPart_restrict P μ hC]
    exact Measure.singularPart_eq_zero_of_ac hPC
  refine ⟨P, N, inferInstance, inferInstance, inferInstance, inferInstance,
    Measure.mutuallySingular_sub_of_sigmaFinite ν ρ, hN,
    Measure.singularPart_eq_zero_of_ac hNac, hPs, ?_⟩
  intro φ hφ
  have hm : Measurable (fun x => ENNReal.ofReal (b x)) :=
    ENNReal.measurable_ofReal.comp hb.measurable
  have hρ : (∫ x, φ x ∂ρ) = ∫ x, b x * φ x ∂μ := by
    rw [show ρ = μ.withDensity (fun x => ENNReal.ofReal (b x)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hb0 _), smul_eq_mul]
  have hdiff := Measure.integral_sub_eq_integral_measure_sub_sub_of_compact
    ν ρ φ.contMDiff.continuous hφ
  rw [hρ] at hdiff
  have ht := hν φ hφ
  change (∫ x, q x * ΔG g φ x ∂μ) = _
  change (∫ x, φ x ∂ν) - (∫ x, b x * φ x ∂μ) =
    (∫ x, φ x ∂P) - ∫ x, φ x ∂N at hdiff
  linarith
end DifferentialGeometry
