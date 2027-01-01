/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeIntegral
import RicciFlow.Analysis.Integration.PiDensity

/-!
# Finite products of actual changing-volume spacetime measures

The time-space splitting retains each original slice volume. The outer time
integrability is a conclusion, including for signed, unbounded integrands.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal NNReal
open DifferentialGeometry
namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The actual finite spacetime product splits over the closed time cube and
original changing-volume spatial products. Genuine integrability, rather than
boundedness or nonnegativity, is the only integrand hypothesis. -/
theorem integral_pi_riemannianSpacetimeMeasure
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J) (n : ℕ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : (Fin n → ℝ × M) → V)
    (hf : Integrable f (Measure.pi (fun _ : Fin n => riemannianSpacetimeMeasure q g a b))) :
    IntegrableOn (fun t : Fin n → ℝ => ∫ x : Fin n → M, f (fun i => (t i, x i))
      ∂Measure.pi (fun i => riemannianVolumeMeasure (I := I) (M := M) (g (t i))))
      (univ.pi (fun _ : Fin n => Icc a b))
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) ∧
    (∫ v : Fin n → ℝ × M, f v
      ∂Measure.pi (fun _ : Fin n => riemannianSpacetimeMeasure q g a b)) =
      ∫ t : Fin n → ℝ in univ.pi (fun _ : Fin n => Icc a b),
        ∫ x : Fin n → M, f (fun i => (t i, x i))
          ∂Measure.pi (fun i => riemannianVolumeMeasure (I := I) (M := M) (g (t i)))
            ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) q
  let ρ := riemannianSpacetimeDensity q g a b
  have hρ := measurable_riemannianSpacetimeDensity q g hJ hg hKJ
  obtain ⟨hi, he⟩ := integral_pi_spacetime_withDensity n
    (fun _ => volume.restrict (Icc a b)) (fun _ => μ) (fun _ => ρ) (fun _ => hρ) f hf
  rw [← Measure.restrict_pi_pi] at hi he
  have hae : (fun t : Fin n → ℝ => ∫ x : Fin n → M, f (fun i => (t i, x i))
      ∂Measure.pi (fun i => μ.withDensity (fun x => (ρ (t i, x) : ℝ≥0∞)))) =ᵐ[
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
        (univ.pi (fun _ : Fin n => Icc a b))]
      (fun t : Fin n → ℝ => ∫ x : Fin n → M, f (fun i => (t i, x i))
        ∂Measure.pi (fun i => riemannianVolumeMeasure (I := I) (M := M) (g (t i)))) := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Icc))]
      with t ht
    have hm : (fun i : Fin n => μ.withDensity (fun x => (ρ (t i, x) : ℝ≥0∞))) =
        (fun i => riemannianVolumeMeasure (I := I) (M := M) (g (t i))) := by
      funext i
      exact (riemannianVolumeMeasure_eq_spacetimeDensity q g (ht i (mem_univ i))).symm
    rw [hm]
  exact ⟨hi.congr hae, he.trans (integral_congr_ae hae)⟩

end DifferentialGeometry.Integral.Measure
