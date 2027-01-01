/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalBalls
import OriginalIntrinsicLimitSources

/-! # Noncollapse on the actual terminal regular locus -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open Tensor0SBundle

local notation "Met" => SmoothRiemannianMetric II M

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open UniformSpace

/-- Use terminal Riemannian volume on the open set before completion.
The power depends only on the proper support exponent. -/
def nativeRegularBallMassContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (a T B q C : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    a < T → 0 ≤ B → 1 < q → 0 < C → Ico a T ⊆ D.regular →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ metricScalarAt (S.family.metric t) x) →
    IsFiniteMeasure (riemannianVolumeMeasure II M (S.family.metric a)) →
    (∀ᶠ t in 𝓝[<] T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
    nativeUniformOpenLog S a T W → nativeTerminalMetricLimit S T W h →
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    ∀ [PreconnectedSpace W],
      let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace W := h.toPseudoMetricSpace
      let ν := riemannianVolumeMeasure II W h
      IsFiniteMeasure ν ∧ CompactSpace (Completion W) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ Q : ℕ, 2 * q / (q - 1) ≤ (Q : ℝ) →
          ∀ x : W, ∀ r : ℝ, 0 < r → r ≤ 1 → c * r ^ Q ≤ ν.real (Metric.ball x r)

open private open_domination terminal_cutoffs from
  RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalCompletion

/-- Keep the volume estimate from the same cutoff and compact-limit
argument which supplies compactness of the intrinsic completion. -/
theorem native_regular_ball_mass {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeRegularBallMassContract S := by
  intro hS a T B q C W h ha hB hq hC hr hR hf hs ho hm σ hp lc pm ν
  obtain ⟨Ω, hΩ, hdom⟩ := open_domination S hS hB hr hR hf W
  obtain ⟨hν, χ, hc, hb, hl, he⟩ := terminal_cutoffs S ha W hm ho Ω hdom
  obtain ⟨A, hA, hsob⟩ := native_core_sobolev (E := E) (M := M) q C hq hC
  have hterm := native_terminal_core S T A q W h hq hm
    (hs.mono fun t ht => hsob _ ht)
  obtain ⟨hcomp, _, hball⟩ := Geometry.Measure.compact_intrinsic_completion_of_ae_core_sobolev
    h hA hq χ hc hb hl he hterm
  let c := (5 * A) ^ (-(q / (q - 1))) * (2 : ℝ) ^ (-(2 * q / (q - 1) ^ 2))
  have hc' : 0 < c := by unfold c; positivity
  exact ⟨hν, hcomp, c, hc', native_terminal_balls ν c (2 * q / (q - 1)) hc' hball⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_regular_ball_mass))

end DifferentialGeometry.PDE.RicciFlow
end
