/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorRelativeForm
import RicciFlow.Analysis.Sobolev.OpenDomainCompletion
import RicciFlow.Analysis.Sobolev.VectorH1Kato

/-! # Actual vector length preserves the native zero-boundary H1 domain -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Actual physical length retains the native zero-boundary domain and sharp Kato bounds. -/
theorem exists_unique_vector_length_relative_h1 (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    LipschitzWith 1 N →
    (∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) →
    ∀ a : TensorH1Compl g 1 0, a ∈ vectorRelativeFormDomain g (U : Set M) →
      ∃! b : TensorH1Compl g 0 0,
        scalarH1ToL2 g b = N (TensorH1ComplToTensorL2 g 1 0 a) ∧
        b ∈ scalarRelativeFormDomain g (U : Set M) ∧
        ‖b‖ ≤ ‖a‖ ∧
        Integrable (fun x => g.inner x (scalarGlobalGradient g b x)
          (scalarGlobalGradient g b x)) (riemannianVolumeMeasure I M g) ∧
        (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)
          ∂riemannianVolumeMeasure I M g) ≤ ‖tensorCovGradL2Compl g 1 0 a‖ ^ 2 := by
  intro hN hcore a ha
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  obtain ⟨b, hb, _⟩ := exists_unique_vector_length_h1 g N hN hcore a
  rw [← vectorOpenH1Isometry_range] at ha
  obtain ⟨aU, haU⟩ := ha
  change vectorOpenH1Isometry g U aU = a at haU
  obtain ⟨NU, hNU, _⟩ := VectorPhysicalNorm.exists_unique_physical_vector_norm
    (g.restrictOpen U)
  obtain ⟨bU, hbU, _⟩ := exists_unique_vector_length_h1 (g.restrictOpen U)
    NU hNU.1 hNU.2.1 aU
  obtain ⟨J, hJ, _⟩ := exists_unique_native_vector_open_extension g U
  have hdia := ((exists_unique_native_vector_open_H1_extension g U).choose_spec.1.2
    J hJ.1).1
  have hclass : scalarH1ToL2 g (scalarOpenH1Isometry g U bU) =
      N (TensorH1ComplToTensorL2 g 1 0 a) := by
    calc
      scalarH1ToL2 g (scalarOpenH1Isometry g U bU) =
          scalarOpenL2Isometry g U (scalarH1ToL2 (g.restrictOpen U) bU) :=
        scalarOpenH1Isometry_scalar g U bU
      _ = scalarOpenL2Isometry g U
          (NU (TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 aU)) :=
        congrArg (scalarOpenL2Isometry g U) hbU.1
      _ = N (J (TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 aU)) :=
        (hJ.2 N NU hN hcore hNU.1 hNU.2.1 _).symm
      _ = N (TensorH1ComplToTensorL2 g 1 0 (vectorOpenH1Isometry g U aU)) :=
        congrArg N (hdia aU).symm
      _ = N (TensorH1ComplToTensorL2 g 1 0 a) := by rw [haU]
  have he : b = scalarOpenH1Isometry g U bU :=
    scalarH1ToL2_injective g (hb.1.trans hclass.symm)
  refine ⟨b, ⟨hb.1, ?_, hb.2⟩, ?_⟩
  · rw [he, ← scalarOpenH1Isometry_range]
    exact ⟨bU, rfl⟩
  · intro b' hb'
    exact scalarH1ToL2_injective g (hb'.1.trans hb.1.symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
