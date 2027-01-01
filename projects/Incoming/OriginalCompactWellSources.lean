/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactWell
import OriginalNormalParametersSources

/-! # Regular entropy probes with dimensional constants -/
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

/-- Both test costs precede the choice of regular pole. -/
def nativeRegularProbeContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    let m := Module.finrank ℝ E
    (∀ᶠ t in 𝓝[<] T, CanonicalKahlerPotential.IsKahler (g t)) →
    nativeTerminalMetricLimit S T W h →
    ∀ V : ℝ, (∀ᶠ t in 𝓝[<] T, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V) →
    ∀ p ∈ W, ∀ᶠ s in 𝓝[<] T, nativeEntropyProbe S s T p
      (nativeGramCeiling m * Real.pi ^ ((m : ℝ) / 2) + 1) (14 * (m : ℝ))

/-- The chart, cutoff and sublevel sizes depend on p, while both costs are fixed. -/
theorem native_regular_probe {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeRegularProbeContract S := by
  intro T W h g μ m hK hm V hV p hp
  obtain ⟨r, K, κ, O, _, hn, hκ, h0, ho, hf, hr, hj⟩ :=
    native_late_parameters S T W h hm p hp
  obtain ⟨f, v, hs, hloc, hv, hpos, hz, hcut⟩ :=
    native_compact_well p κ hκ h0 W (W.isOpen.mem_nhds hp)
  have hh (i) := hf i (f i) (hloc i)
  obtain ⟨U, hu, hΔ⟩ := native_late_well S T W h hK hm p K r hn hr f v hs
    (fun i => ⟨(hh i).1, (hh i).2.le⟩) hv
  obtain ⟨b, δ, Ω, hb, hc, hsub, hd, hopen, _, he, ha, him, hnorm, hout⟩ :=
    hcut U hu O ho
  refine native_quadratic_probe S T p (nativeGramCeiling m) (14 * (m : ℝ)) V
    (Real.sqrt_nonneg _) (by positivity) hV v b δ κ Ω hpos hz hb hc hd hopen
    ((κ.contMDiffOn.mono ha).of_le (by simp)) (κ.toPartialEquiv.injOn.mono ha) him
    (fun u h => ⟨(hnorm u h).1.ge, (hnorm u h).2⟩) hout ?_ ?_
  · filter_upwards [hj] with t ht using fun u h => ht u (he h)
  · filter_upwards [hΔ] with t ht using fun x hx => ht x (hsub hx)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_regular_probe))

end DifferentialGeometry.PDE.RicciFlow
end
