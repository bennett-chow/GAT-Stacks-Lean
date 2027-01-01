/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionCongr
import RicciFlow.Analysis.IntegralKernel.ContinuousPairing

/-!
# The proved classical core of the original heat-kernel endpoint

This records exactly the currently constructed classical fields in the original
kernel interface. It is not the full IsEvolvingHeatKernel contract: joint
spacetime smoothness, strict positivity, adjoint laws, smooth initial data and
the two weak diagonal laws are deliberately not asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The constructed finite-classical subset of the original endpoint fields.
All assertions concern one actual kernel on its original positive-gap domain. -/
structure IsClassicalHeatKernelCore (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (K : KernelFunction M) : Prop where
  /-- Both original spatial variables vary continuously at fixed positive-gap times. -/
  continuousPoles : ∀ s t, a ≤ s → s < t → t ≤ b →
    Continuous (fun p : M × M => K p.2 t p.1 s)
  /-- Every original later spatial slice is smooth. -/
  spatialSmooth : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ y,
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => K x t y s)
  /-- Pointwise nonnegativity; strict positivity is a separate original obligation. -/
  nonnegative : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y, 0 ≤ K x t y s
  /-- The original endpoint-safe forward derivative. -/
  forward : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y,
    HasDerivWithinAt (fun r => K x r y s)
      (sliceLaplacian g t (fun v => K v t y s) x) (Icc s b) t
  /-- Actual earlier-volume integrability against continuous input. -/
  integrableEarlier : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x φ,
    Continuous φ → Integrable (fun y => K x t y s * φ y) (sliceVolume g s)
  /-- Actual later-volume integrability against continuous input. -/
  integrableLater : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ y φ,
    Continuous φ → Integrable (fun x => K x t y s * φ x) (sliceVolume g t)
  /-- The original earlier-variable mass normalization. -/
  mass : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
    (∫ y, K x t y s ∂sliceVolume g s) = 1
  /-- Composition uses precisely the original intermediate Riemannian volume. -/
  composition : ∀ s r t, a ≤ s → s < r → r < t → t ≤ b → ∀ x y,
    K x t y s = ∫ v, K x t v r * K v r y s ∂sliceVolume g r
  /-- The existing original continuous-data solution field. -/
  solvesContinuousData : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
    IsHeatSolution g s b φ (kernelEvolution g K s φ)
  /-- The existing original uniqueness class and closed-interval conclusion. -/
  uniqueContinuousData : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
    ∀ u : ℝ → M → ℝ, IsHeatSolution g s b φ u →
      ∀ t ∈ Icc s b, ∀ x, u t x = kernelEvolution g K s φ t x
  /-- The original whole-manifold uniform initial limit. -/
  uniformInitial : ∀ s ∈ Ico a b, ∀ φ : M → ℝ, Continuous φ →
    TendstoUniformly (fun t x => kernelEvolution g K s φ t x) φ (𝓝[Ioc s b] s)

/-- The actual classical core already determines a unique density on the
original kernel domain. This does not identify meaningless off-domain values. -/
theorem IsClassicalHeatKernelCore.unique
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K K' : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K)
    (hK' : IsClassicalHeatKernelCore g a b K') :
    EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b) := by
  intro p hp
  obtain ⟨⟨t, x⟩, s, y⟩ := p
  have hs : s ∈ Ico a b := ⟨hp.1, hp.2.1.trans_le hp.2.2⟩
  let μ := sliceVolume g s
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g s)
  have hc : Continuous (fun v => K x t v s) :=
    (hK.continuousPoles s t hp.1 hp.2.1 hp.2.2).comp
      (continuous_id.prodMk (continuous_const (y := x)))
  have hc' : Continuous (fun v => K' x t v s) :=
    (hK'.continuousPoles s t hp.1 hp.2.1 hp.2.2).comp
      (continuous_id.prodMk (continuous_const (y := x)))
  apply congrFun (eq_of_continuous_pairings μ hc' hc ?_) y
  intro φ hφ
  have he := hK.uniqueContinuousData s hs φ hφ _ (hK'.solvesContinuousData s hs φ hφ)
    t ⟨hp.2.1.le, hp.2.2⟩ x
  simpa only [kernelEvolution, ite_eq_right hp.2.1.ne'] using he

end RicciFlow.Analysis.Heat.Evolving
