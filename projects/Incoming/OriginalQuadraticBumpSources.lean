/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeQuadraticBump
import OriginalGaussianMassSources

/-! # Regular entropy tests from one quadratic well -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

open DifferentialGeometry.Tensor.Coordinates

/-- The compact sublevel and the chart may depend on the pole. -/
def nativeQuadraticProbeContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (T : ℝ) (p : M) (J D₀ V : ℝ), 0 ≤ J → 0 ≤ D₀ →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    let m : ℝ := Module.finrank ℝ E
    (∀ᶠ t in 𝓝[<] T, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V) →
    ∀ (v : Sc) (b δ : ℝ) (κ : E → M) (Ω : Set E),
    (∀ x, 0 ≤ v x) → v p = 0 → 0 < b → IsCompact {x | v x ≤ 2 * b} →
    0 < δ → IsOpen Ω → ContMDiffOn II II 1 κ Ω → InjOn κ Ω → IsOpen (κ '' Ω) →
    (∀ u ∈ Ω, ‖toEuclidean u‖ ^ 2 ≤ v (κ u) ∧ ‖toEuclidean u‖ ^ 2 ≤ b) →
    (∀ x ∉ κ '' Ω, δ ≤ v x) →
    (∀ᶠ t in 𝓝[<] T, ∀ u ∈ Ω, paramDensity (g t) κ u ≤ J) →
    (∀ᶠ t in 𝓝[<] T, ∀ x, v x ≤ 2 * b → ΔG (g t) v x ≤ D₀) →
    ∀ᶠ s in 𝓝[<] T, nativeEntropyProbe S s T p (J * Real.pi ^ (m / 2) + 1) D₀

/-- The inner chart can shrink independently of the support sublevel. -/
theorem native_quadratic_probe {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeQuadraticProbeContract S := by
  intro T p J D₀ V hJ hD g μ m hV v b δ κ Ω hn hp hb hc hd ho hk hi he hu hout hj hΔ
  obtain ⟨h, c, L, hs, hr, h₀, hpos, hL, hcost, hdef, hl⟩ :=
    native_quadratic_bump p v b D₀ hb hD hn hp hc
  refine native_regular_gaussian S T p J D₀ V hJ hV h c L (min δ b) κ Ω
    hs hr h₀ hpos hL hcost.le (lt_min hd hb) ho hk hi he ?_ ?_ hj ?_
  · intro u hmem
    exact (le_min (hu u hmem).1 (hu u hmem).2).trans (hdef _)
  · intro x hx
    exact (min_le_min (hout x hx) le_rfl).trans (hdef _)
  · filter_upwards [hΔ] with t ht using hl (g t) ht

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_quadratic_probe))

end DifferentialGeometry.PDE.RicciFlow
end
