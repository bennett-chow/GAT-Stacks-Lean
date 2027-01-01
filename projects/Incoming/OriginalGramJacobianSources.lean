/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGramJacobian
import OriginalQuadraticBumpSources

/-! # Moving chart Jacobian at a regular pole -/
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

/-- The chart may be chosen after the proper reference clock b.
The same reference controls both directions of metric comparison. -/
def nativeLateGramContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    nativeTerminalMetricLimit S T W h →
    ∀ (p : M) (K : Set M), IsCompact K → K ∈ 𝓝 p → K ⊆ W →
    let g := S.family.metric
    ∀ᶠ b in 𝓝[<] T,
      (∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ∀ v : TangentSpace II x,
        (g b).inner x v v ≤ 3 * (g t).inner x v v) ∧
      ∀ κ : PartialDiffeomorph II II E M ∞, 0 ∈ κ.source → κ 0 = p →
        (∀ i, paramGramMatrix (g b) κ 0 i i = 1) →
        ∃ Ω ∈ 𝓝 (0 : E), ∀ᶠ t in 𝓝[<] T, ∀ u ∈ Ω,
          paramDensity (g t) κ u ≤ nativeGramCeiling (Module.finrank ℝ E)

omit [SigmaCompactSpace M] in
/-- Compare both metrics to the terminal tensor on one compact regular set. -/
theorem native_late_gram {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeLateGramContract S := by
  intro T W h hm p K hk hn hs g
  let U := (Subtype.val : W → M) ⁻¹' K
  have hu : IsCompact U :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hk (fun x hx => ⟨⟨x, hs hx⟩, rfl⟩)
  have ht := hm U hu (1 / 2) (by norm_num)
  filter_upwards [ht] with b hb
  have hi := inner_bounds_of_metricTensorErrorNorm_le ((g b).restrictOpen W) h hb
  constructor
  · filter_upwards [ht] with t hh
    intro x hx v
    let y : W := ⟨x, hs hx⟩
    have hbnd := (hi y hx v).2
    have htnd :=
      (inner_bounds_of_metricTensorErrorNorm_le ((g t).restrictOpen W) h hh y hx v).1
    change ((g b).restrictOpen W).inner y v v ≤ 3 * ((g t).restrictOpen W).inner y v v
    linarith only [hbnd, htnd]
  intro κ h₀ hp hd
  have hc : ContinuousAt κ 0 :=
    κ.contMDiffOn_toFun.continuousOn.continuousAt (κ.open_source.mem_nhds h₀)
  have hpre : ∀ᶠ u in 𝓝 (0 : E), κ u ∈ K := hc.preimage_mem_nhds (hp.symm ▸ hn)
  have hj := native_gram_jacobian (g b) κ h₀ hd
  refine ⟨_, hpre.and hj, ?_⟩
  filter_upwards [ht] with t hh
  intro u hux
  apply hux.2 (g t)
  intro v
  let y : W := ⟨κ u, hs hux.1⟩
  have hbnd := (hi y hux.1 v).1
  have htnd :=
    (inner_bounds_of_metricTensorErrorNorm_le ((g t).restrictOpen W) h hh y hux.1 v).2
  change ((g t).restrictOpen W).inner y v v ≤ 3 * ((g b).restrictOpen W).inner y v v
  linarith only [hbnd, htnd]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_late_gram))

end DifferentialGeometry.PDE.RicciFlow
end
