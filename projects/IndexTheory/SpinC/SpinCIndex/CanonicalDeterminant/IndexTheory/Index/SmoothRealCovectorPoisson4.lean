import SpinCIndex.CanonicalDeterminant.IndexTheory.Index.SmoothRealCovectorSharp4
import DifferentialGeometry.Analysis.Elliptic.Poisson
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.SmoothRealCovectorPoisson4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open MetricComplexCotangent Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open SmoothRealCovectorSharp4
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩

/-- The actual mean-zero scalar Poisson solution produces the unique smooth
correction of the original real covector whose SAME metric sharp has zero divergence.
No scalar solution, Hodge theorem or completed Coulomb membership is an input. -/
theorem exists_unique_meanZero_divergence_correction
    (β : SmoothRealOneForm (I := I) (M := M)) :
    ∃! χ : C^∞⟮I, M; ℝ⟯,
      (∫ x, χ x ∂riemannianVolumeMeasure I M g) = 0 ∧
      ∀ x, divergenceG g (sharpSection Q (β - cutoffDifferential χ.contMDiff)) x = 0 := by
  let s : C^∞⟮I, M; ℝ⟯ :=
    ⟨divergenceG g (sharpSection Q β), divergence_g_contMDiff g (sharpSection Q β)⟩
  have hs : (∫ x, s x ∂riemannianVolumeMeasure I M g) = 0 :=
    integral_divergence_sharp_eq_zero Q β
  obtain ⟨χ,hχ,huniq⟩ := Analysis.Laplacian.existsUnique_meanZero_smooth_poisson g s hs
  refine ⟨χ,⟨hχ.1,?_⟩,?_⟩
  · intro x
    rw [divergence_sharp_sub_cutoffDifferential, hχ.2 x]
    exact sub_self _
  · intro ψ hψ
    apply huniq
    refine ⟨hψ.1,?_⟩
    intro x
    have h := (divergence_sharp_sub_cutoffDifferential Q β ψ x).symm.trans (hψ.2 x)
    exact (sub_eq_zero.mp h).symm

/-- Genuine smooth div-free plus exact decomposition on the original real
one-form carrier, with canonical mean-zero scalar normalization. -/
theorem exists_smooth_divergence_decomposition
    (β : SmoothRealOneForm (I := I) (M := M)) :
    ∃ (α : SmoothRealOneForm (I := I) (M := M)) (χ : C^∞⟮I, M; ℝ⟯),
      β = α + cutoffDifferential χ.contMDiff ∧
      (∫ x, χ x ∂riemannianVolumeMeasure I M g) = 0 ∧
      ∀ x, divergenceG g (sharpSection Q α) x = 0 := by
  obtain ⟨χ,hχ,_⟩ := exists_unique_meanZero_divergence_correction Q β
  exact ⟨β-cutoffDifferential χ.contMDiff,χ,(sub_add_cancel _ _).symm,hχ⟩
end IndexTheory.Index.SmoothRealCovectorPoisson4
