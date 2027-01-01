/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTensorLimit

/-! # A common Sobolev constant and compact terminal completion -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Retain the same proper Sobolev constant on the terminal open.
The geometric completion conclusion also uses the logarithmic cutoffs. -/
def nativeDiscEndControlContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y] {D : RealTimeInterval}
    (flow : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D) (a T B q C A : ℝ),
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    IsSolutionOn flow → a < T → 0 ≤ B → 1 < q → 0 < C → Ico a T ⊆ D.regular →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ flow.scalar t x) →
    IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, F) Y (flow.family.metric a)) →
    (∀ t ∈ Ico a T, let g := flow.family.metric t
      let ν := riemannianVolumeMeasure 𝓘(ℝ, F) Y g
      nativeSupportAll g (1 - 1 / q) C ∧
      ∀ u : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ u → HasCompactSupport u →
        (∫ x, |u x| ^ (2 * q) ∂ν) ^ (1 / q) ≤
          A * ((∫ x, normGradSqFun g u x ∂ν) + ∫ x, u x ^ 2 ∂ν)) →
    ∀ (W : TopologicalSpace.Opens Y) (hT : SmoothRiemannianMetric 𝓘(ℝ, F) W),
      nativeTerminalMetricLimit flow T W hT →
      letI : MeasurableSpace W := borel W
      letI : BorelSpace W := ⟨rfl⟩
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) W.isOpen)
      (∀ u : W → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ u → HasCompactSupport u →
        let ν := riemannianVolumeMeasure 𝓘(ℝ, F) W hT
        (∫ x, |u x| ^ (2 * q) ∂ν) ^ (1 / q) ≤
          A * ((∫ x, normGradSqFun hT u x ∂ν) + ∫ x, u x ^ 2 ∂ν)) ∧
      (nativeUniformOpenLog flow a T W → ∀ [PreconnectedSpace W],
        let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
        let : PseudoMetricSpace W := hT.toPseudoMetricSpace
        (∀ s ∈ Ioo a T, ∃ b ∈ Ioo s T, nativeOpenLogSlab flow W b (b - s)) ∧
        IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, F) W hT) ∧
        CompactSpace (UniformSpace.Completion W))

/-- Transfer the given constant directly. For compactness use
the separate cutoff argument at the same proper restart. -/
theorem native_disc_end_control : nativeDiscEndControlContract := by
  intro F _ _ _ Y _ _ _ _ _ D flow a T B q C A hs ha hb hq hc hr hR hv hp W hT hm σ
  have he : ∀ᶠ t in 𝓝[<] T, t ∈ Ico a T := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha), self_mem_nhdsWithin]
      with t ht ht'
    exact ⟨le_of_lt ht, ht'⟩
  refine ⟨native_terminal_core flow T A q W hT hq hm
    (he.mono fun t ht => (hp t ht).2), ?_⟩
  intro ho hconn
  exact native_terminal_completion flow hs a T B q C W hT ha hb hq hc hr
    (fun t ht => hR t ⟨ht.1.le, ht.2⟩) hv (he.mono fun t ht => (hp t ht).1) ho hm

end DifferentialGeometry.PDE.RicciFlow
end
