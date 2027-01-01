/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1Kato
import RicciFlow.Analysis.Sobolev.ScalarH1CountableCore
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Measurable native H1 vector length and Bochner Kato inequality -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Native H1 physical length is Borel and acts on Bochner L2 fields with sharp energy. -/
theorem exists_measurable_vector_length_h1 (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) :
    ∃ L : TensorH1Compl g 1 0 → TensorH1Compl g 0 0,
      @Measurable _ _ (borel _) (borel _) L ∧
      (∀ a, scalarH1ToL2 g (L a) = N (TensorH1ComplToTensorL2 g 1 0 a) ∧
        ‖L a‖ ≤ ‖a‖ ∧
        Integrable (fun x => g.inner x (scalarGlobalGradient g (L a) x)
          (scalarGlobalGradient g (L a) x)) (riemannianVolumeMeasure I M g) ∧
        (∫ x, g.inner x (scalarGlobalGradient g (L a) x) (scalarGlobalGradient g (L a) x)
          ∂riemannianVolumeMeasure I M g) ≤ ‖tensorCovGradL2Compl g 1 0 a‖ ^ 2) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (u : Ω → TensorH1Compl g 1 0),
        MemLp u 2 μ →
        MemLp (fun t => L (u t)) 2 μ ∧
        (∫ t, ‖L (u t)‖ ^ 2 ∂μ) ≤ ∫ t, ‖u t‖ ^ 2 ∂μ ∧
        Integrable (fun t => ∫ x, g.inner x (scalarGlobalGradient g (L (u t)) x)
          (scalarGlobalGradient g (L (u t)) x) ∂riemannianVolumeMeasure I M g) μ ∧
        (∫ t, ∫ x, g.inner x (scalarGlobalGradient g (L (u t)) x)
          (scalarGlobalGradient g (L (u t)) x) ∂riemannianVolumeMeasure I M g ∂μ) ≤
          ∫ t, ‖tensorCovGradL2Compl g 1 0 (u t)‖ ^ 2 ∂μ
    := by
  classical
  let : MeasurableSpace (TensorH1Compl g 1 0) := borel _
  let : BorelSpace (TensorH1Compl g 1 0) := ⟨rfl⟩
  let : MeasurableSpace (TensorH1Compl g 0 0) := borel _
  let : BorelSpace (TensorH1Compl g 0 0) := ⟨rfl⟩
  choose L hL hUnique using fun a => exists_unique_vector_length_h1 g N hN hcore a
  have hj : MeasurableEmbedding (scalarH1ToL2 g) :=
    (scalarH1ToL2 g).continuous.measurableEmbedding (scalarH1ToL2_injective g)
  have hmeas : Measurable L := by
    apply hj.measurable_comp_iff.mp
    have heq : (scalarH1ToL2 g) ∘ L = N ∘ (TensorH1ComplToTensorL2 g 1 0) :=
      funext fun a => (hL a).1
    rw [heq]
    exact (hN.continuous.comp (TensorH1ComplToTensorL2 g 1 0).continuous).measurable
  refine ⟨L, hmeas, hL, ?_⟩
  intro Ω _ μ u hu
  have hLu : AEStronglyMeasurable (fun t => L (u t)) μ :=
    (hmeas.comp_aemeasurable hu.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hLp : MemLp (fun t => L (u t)) 2 μ :=
    hu.norm.mono' hLu (ae_of_all _ fun t => (hL (u t)).2.1)
  have hui := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hLi := (memLp_two_iff_integrable_sq_norm hLu).mp hLp
  have hgrad := (tensorCovGradL2Compl g 1 0).comp_memLp' hu
  have hgi := (memLp_two_iff_integrable_sq_norm hgrad.aestronglyMeasurable).mp hgrad
  let energy := fun t => ∫ x, g.inner x (scalarGlobalGradient g (L (u t)) x)
    (scalarGlobalGradient g (L (u t)) x) ∂riemannianVolumeMeasure I M g
  have heq (t : Ω) : energy t = ‖L (u t)‖ ^ 2 - ‖scalarH1ToL2 g (L (u t))‖ ^ 2 := by
    have h := (scalarGlobalGradient_energy g (L (u t))).2.2
    linarith only [h]
  have henergyMeas : AEStronglyMeasurable energy μ := by
    simp only [funext heq]
    exact (hLu.norm.pow 2).sub
      (((scalarH1ToL2 g).continuous.comp_aestronglyMeasurable hLu).norm.pow 2)
  have hpos (t : Ω) : 0 ≤ energy t := integral_nonneg fun x => metric_inner_self_nonneg g x _
  have henergy : Integrable energy μ :=
    hgi.mono' henergyMeas (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos t)]
      exact (hL (u t)).2.2.2)
  refine ⟨hLp, ?_, henergy, ?_⟩
  · exact integral_mono hLi hui fun t =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hL (u t)).2.1
  · exact integral_mono henergy hgi fun t => (hL (u t)).2.2.2

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
