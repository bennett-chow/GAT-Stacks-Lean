/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntrinsicMajorant
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatSegments

/-! # A diameter bound on the terminal tail -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [PreconnectedSpace M]
variable {X : Type*} [MetricSpace X]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- The covering centers are fixed before using eventual upper bounds.
No lower distance estimate or prescribed quotient enters. -/
def nativeNetDiameterContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M) : Prop :=
  ∀ (a T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W) (l : G → W),
    a < T → nativeCommonHeatNets S G j T → nativeTerminalMetricLimit S T W h →
    (∀ z, (l z).val = j z) →
    (∀ x y : G, riemannianEDistOf h (l x) (l y) ≤ edist (x : X) (y : X)) →
    ∃ b ∈ Ico a T, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo b T, ∀ u v,
      riemannianEDistOf (S.family.metric t) u v ≤ ENNReal.ofReal B

open UniformSpace
variable [CompactSpace X]

/-- Fix a single unit net. The finitely many regular pairs have one
common final interval of upper bounds, before choosing any proper points. -/
theorem native_net_diameter {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (G : Set X) (j : G → M) :
    nativeNetDiameterContract S G j := by
  intro a T W h l ha hn hm hl hi
  obtain ⟨A, _, hA⟩ := hn 1 zero_lt_one
  let R := Metric.diam (univ : Set X) + 1
  have hr : 0 < R := add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one
  have hp : ∀ᶠ t in 𝓝[<] T, ∀ z ∈ A, ∀ w ∈ A,
      riemannianEDistOf (S.family.metric t) (j z) (j w) < ENNReal.ofReal R := by
    refine (eventually_all_finset A).mpr fun z _ => (eventually_all_finset A).mpr fun w _ => ?_
    rw [← hl, ← hl]
    refine (native_terminal_upper S T W h hm).2 (l z) (l w) R ((hi z w).trans_lt ?_)
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr
      ((Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans_lt
        (lt_add_one _))
  obtain ⟨b, hb, htail⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha).mp (hA.and hp)
  refine ⟨b, hb, 1 + R + 1, by positivity, ?_⟩
  intro t ht u v
  obtain ⟨hc, hu⟩ := htail ht
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace M := (S.family.metric t).toPseudoMetricSpace
  obtain ⟨z, hz, huz⟩ := hc.2 (u : Completion M)
  obtain ⟨w, hw, hvw⟩ := hc.2 (v : Completion M)
  have hzw := hu z hz w hw
  rw [← (S.family.metric t).toPseudoMetricSpace_edist, ← Completion.edist_eq, edist_dist] at hzw
  rw [← (S.family.metric t).toPseudoMetricSpace_edist, ← Completion.edist_eq, edist_dist]
  rw [dist_comm] at hvw
  exact ENNReal.ofReal_le_ofReal ((dist_triangle4 _ _ _ _).trans (add_le_add
    (add_le_add huz.le ((ENNReal.ofReal_lt_ofReal_iff hr).mp hzw).le) hvw.le))

end DifferentialGeometry.PDE.RicciFlow
end
