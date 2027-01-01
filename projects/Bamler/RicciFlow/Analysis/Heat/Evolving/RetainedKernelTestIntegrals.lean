/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.RetainedKernelMass
import RicciFlow.Geometry.Metric.CoreTestIntegral

/-! # Original-volume test pairings on the retained core -/
noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} {L : Set M}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Earlier original-volume pairings of the retained zero extension are exactly
the same core pairings, for an arbitrary scalar test and all times. -/
theorem ClosedKernelCore.integral_pullbackKernel_mul_earlier_eq
    (A : ClosedKernelCore.{u} J g a b L C) (x : A.source) (s t : ℝ) (f : M → ℝ) :
    let : SigmaCompactSpace A.source := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I A.source.isOpen)
    (∫ y, A.pullbackKernel x.val t y s * f y ∂riemannianVolumeMeasure I M (g s)) =
      ∫ y : A.source, A.kernel (A.core x).val t (A.core y).val s * f y.val
        ∂riemannianVolumeMeasure I A.source ((g s).restrictOpen A.source) := by
  classical
  let : SigmaCompactSpace A.source := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I A.source.isOpen)
  dsimp only
  have hm := map_riemannianVolumeMeasure_restrictOpen (g s) A.source
  have ho : _root_.Topology.IsOpenEmbedding (Subtype.val : A.source → M) :=
    A.source.isOpen.isOpenEmbedding_subtypeVal
  have he : MeasurableEmbedding (Subtype.val : A.source → M) := ho.measurableEmbedding
  calc
    _ = ∫ y in (A.source : Set M), A.pullbackKernel x.val t y s * f y
        ∂riemannianVolumeMeasure I M (g s) := by
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
      intro y hy
      change y ∉ A.source at hy
      simp [ClosedKernelCore.pullbackKernel, hy]
    _ = ∫ y : A.source, A.pullbackKernel x.val t y.val s * f y.val
        ∂riemannianVolumeMeasure I A.source ((g s).restrictOpen A.source) := by
      rw [← hm, he.integral_map]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y => by
      exact congrArg (fun z => z * f y.val) (A.pullbackKernel_eq x y s t))

/-- Later original-volume pairings use the same core identification and the
actual original later metric volume. -/
theorem ClosedKernelCore.integral_pullbackKernel_mul_later_eq
    (A : ClosedKernelCore.{u} J g a b L C) (y : A.source) (s t : ℝ) (f : M → ℝ) :
    let : SigmaCompactSpace A.source := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I A.source.isOpen)
    (∫ x, A.pullbackKernel x t y.val s * f x ∂riemannianVolumeMeasure I M (g t)) =
      ∫ x : A.source, A.kernel (A.core x).val t (A.core y).val s * f x.val
        ∂riemannianVolumeMeasure I A.source ((g t).restrictOpen A.source) := by
  classical
  let : SigmaCompactSpace A.source := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I A.source.isOpen)
  dsimp only
  have hm := map_riemannianVolumeMeasure_restrictOpen (g t) A.source
  have ho : _root_.Topology.IsOpenEmbedding (Subtype.val : A.source → M) :=
    A.source.isOpen.isOpenEmbedding_subtypeVal
  have he : MeasurableEmbedding (Subtype.val : A.source → M) := ho.measurableEmbedding
  calc
    _ = ∫ x in (A.source : Set M), A.pullbackKernel x t y.val s * f x
        ∂riemannianVolumeMeasure I M (g t) := by
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
      intro x hx
      change x ∉ A.source at hx
      simp [ClosedKernelCore.pullbackKernel, hx]
    _ = ∫ x : A.source, A.pullbackKernel x.val t y.val s * f x.val
        ∂riemannianVolumeMeasure I A.source ((g t).restrictOpen A.source) := by
      rw [← hm, he.integral_map]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => by
      exact congrArg (fun z => z * f x.val) (A.pullbackKernel_eq x y s t))

end RicciFlow.Analysis.Heat.Evolving
