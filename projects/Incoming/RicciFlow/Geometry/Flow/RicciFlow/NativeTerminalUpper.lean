/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerBumps
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntrinsicHeat
import RicciFlow.Geometry.Measure.CommonIntrinsicNet
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.DistanceUpper

/-! # Upper distance estimates from regular compact sets -/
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
variable [T2Space M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

/-- Choose the ambient neighborhood before the last interval of clocks.
The pair estimate only uses paths on the terminal regular open set. -/
def nativeTerminalUpperContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (T : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    nativeTerminalMetricLimit S T W h →
    let e := fun t => riemannianEDistOf (S.family.metric t)
    (∀ x : W, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x.val,
      ∀ᶠ t in 𝓝[<] T, ∀ u ∈ V, e t x.val u ≤ ENNReal.ofReal ε) ∧
    ∀ x y : W, ∀ r : ℝ, riemannianEDistOf h x y < ENNReal.ofReal r →
      ∀ᶠ t in 𝓝[<] T, e t x.val y.val < ENNReal.ofReal r

/-- Compare first on a compact neighborhood and then on the compact
image of a nearly minimizing regular path. Ambient paths can be shorter. -/
theorem native_terminal_upper {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTerminalUpperContract S := by
  intro T W h hm e
  let g := fun t => (S.family.metric t).restrictOpen W
  have quad (K : Set W) (hk : IsCompact K) (B : ℝ) (hb : 1 < B) :
      ∀ᶠ t in 𝓝[<] T, ∀ y ∈ K, ∀ v : TangentSpace II y,
        (g t).inner y v v ≤ B ^ 2 * h.inner y v v := by
    filter_upwards [hm K hk (B ^ 2 - 1) (by nlinarith)] with t ht
    intro y hy v
    have hv := (inner_bounds_of_metricTensorErrorNorm_le (g t) h ht y hy v).2
    rwa [add_sub_cancel] at hv
  constructor
  · intro x ε he
    let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional (M := W) II
    let : RegularSpace W := inferInstance
    obtain ⟨K, hk, hx⟩ := exists_compact_mem_nhds x
    let A := {t : ℝ | ∀ y ∈ K, ∀ v : TangentSpace II y,
      (g t).inner y v v ≤ (2 : ℝ) ^ 2 * h.inner y v v}
    have ha : A ∈ 𝓝[<] T := quad K hk 2 (by norm_num)
    let V := {y : W | ∀ t : A, riemannianEDistOf (g t) x y < ENNReal.ofReal ε}
    have hv : V ∈ 𝓝 x := Geometry.Measure.eventually_forall_intrinsic_edist_lt_of_local_quad
      (fun t : A => g t) h x hx (by norm_num : (0 : ℝ) < 2) (fun t => t.property) he
    refine ⟨Subtype.val '' V, W.isOpen.isOpenMap_subtype_val.image_mem_nhds hv, ?_⟩
    filter_upwards [ha] with t ht
    rintro _ ⟨y, hy, rfl⟩
    exact (riemannianEDistOf_le_restrictOpen (S.family.metric t) W x y).trans
      (hy ⟨t, ht⟩).le
  intro x y r hr
  filter_upwards [eventually_riemannianEDistOf_lt_of_compact_metric_upper h g quad x y hr]
    with t ht
  exact (riemannianEDistOf_le_restrictOpen (S.family.metric t) W x y).trans_lt ht

end DifferentialGeometry.PDE.RicciFlow
end
