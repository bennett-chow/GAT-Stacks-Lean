/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWellLaplacian
import OriginalGramJacobianSources

/-! # Late Laplacian on one smaller neighborhood -/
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

/-- On compactly supported coordinates, the proper reference
normalization and a zeroth order comparison suffice. -/
def nativeLateWellContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    let g := S.family.metric
    (∀ᶠ t in 𝓝[<] T, CanonicalKahlerPotential.IsKahler (g t)) →
    nativeTerminalMetricLimit S T W h →
    ∀ (p : M) (K : Set M) (b : ℝ), K ∈ 𝓝 p →
    (∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, ∀ w : TangentSpace II x,
      (g b).inner x w w ≤ 3 * (g t).inner x w w) →
    ∀ (f : Fin (Module.finrank ℝ E) → Sc) (v : Sc),
    (∀ i, HasCompactSupport (f i) ∧ tsupport (f i) ⊆ W) →
    (∀ i, f i p = 0 ∧ normGradSqFun (g b) (f i) p ≤ 1) →
    (∀ᶠ x in 𝓝 p, v x = ∑ i, (f i x) ^ 2) →
    ∃ U ∈ 𝓝 p, ∀ᶠ t in 𝓝[<] T, ∀ x ∈ U,
      ΔG (g t) v x ≤ 14 * (Module.finrank ℝ E : ℝ)

open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

omit [SigmaCompactSpace M] in
/-- Use the two signs of each fixed regular test before choosing the neighborhood. -/
theorem native_late_well {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeLateWellContract S := by
  intro T W h g hK hm p K b hk hb f v hs hf hv
  have hc := native_kahler_bumps S T W h hK hm
  have hu (i) : ∃ C : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ x, |ΔG (g t) (f i) x| ≤ C := by
    obtain ⟨A, a, _, ha, hA⟩ := hc (f i) (hs i).1 (hs i).2
    let r : Sc := (-1 : ℝ) • f i
    have ht : tsupport r ⊆ tsupport (f i) := by
      refine closure_mono ?_
      intro x hx hzero
      apply hx
      change (-1 : ℝ) * f i x = 0
      rw [hzero, mul_zero]
    have hf' : IsCompact (tsupport (f i)) := (hs i).1
    obtain ⟨B, d, _, hd, hB⟩ := hc r
      (hf'.of_isClosed_subset (isClosed_tsupport r) ht) (ht.trans (hs i).2)
    refine ⟨max A B, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ha, Ioo_mem_nhdsLT hd] with t ht' ht''
    intro x
    have hneg : -B ≤ ΔG (g t) ((-1 : ℝ) • f i) x := hB t ht'' x
    rw [laplace_scale] at hneg
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left A B)).trans (hA t ht' x),
      (show ΔG (g t) (f i) x ≤ B by linarith only [hneg]).trans (le_max_right A B)⟩
  choose C hC using hu
  have hw := native_well_laplacian (g b) _ p f v C hf hv
  refine ⟨_, Filter.inter_mem hk hw, ?_⟩
  filter_upwards [hb, Filter.eventually_all.mpr hC] with t ht hl
  intro x hx
  exact hx.2 (g t) (ht x hx.1) (fun i => hl i x)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_late_well))

end DifferentialGeometry.PDE.RicciFlow
end
