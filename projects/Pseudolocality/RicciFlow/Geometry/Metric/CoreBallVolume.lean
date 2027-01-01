/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreBall
import RicciFlow.Geometry.Metric.CoreSetVolume

/-! # The actual reference-ball volume denominator survives core transport -/
noncomputable section
open Bundle Set Function Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (V : TopologicalSpace.Opens N) : MeasurableSpace V := borel V
private local instance (V : TopologicalSpace.Opens N) : BorelSpace V := ⟨rfl⟩


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [I.Boundaryless] in
private theorem ball_isOpen (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    IsOpen (riemannianBallOf g p r) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let : RegularSpace M := inferInstance
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  exact isOpen_lt (continuous_const.edist continuous_id) continuous_const

/-- Reference balls have exactly equal canonical ambient volumes. No volume
noncollapse, finite total volume or completeness is added. -/
theorem volume_riemannianBallOf_eq_of_product_sheet
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    {j : N → M × ℝ} (hj : Continuous j) (hinj : Function.Injective j)
    (c : ℝ) (hsection : ∀ x : U, j (Φ x).val = (x.val, c))
    (hcontract : ∀ x y, riemannianEDistOf g (j x).1 (j y).1 ≤
      riemannianEDistOf G x y)
    (p : U) {r : ℝ} (hball : riemannianBallOf g p.val r ⊆ U) :
    riemannianVolumeMeasure J N G (riemannianBallOf G (Φ p).val r) =
      riemannianVolumeMeasure I M g (riemannianBallOf g p.val r) := by
  apply volume_eq_of_core_sets g G U V Φ hmetric
    (ball_isOpen g p.val r).measurableSet (ball_isOpen G (Φ p).val r).measurableSet
    hball (riemannianBallOf_subset_core_of_product_sheet g G U V Φ hj hinj c
      hsection hcontract p hball)
  intro x
  constructor
  · intro hx
    have hc := hcontract (Φ p).val (Φ x).val
    rw [hsection, hsection] at hc
    exact hc.trans_lt hx
  · intro hx
    exact riemannianEDistOf_map_lt_of_pullback_eq_of_ball_subset g G U V Φ hmetric
      p x hball hx

end RicciFlow.Geometry.Metric
