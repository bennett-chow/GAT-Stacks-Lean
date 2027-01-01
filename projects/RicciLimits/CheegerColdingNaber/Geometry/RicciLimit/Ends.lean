/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Curvature.FlatProduct
import DifferentialGeometry.Geometry.Comparison.Splitting.TwoEndsMetricLine
import DifferentialGeometry.Geometry.Comparison.Splitting.Busemann

/-! One end for complete noncompact nonflat Ricci-flat four-manifolds. -/
noncomputable section
open Bundle Manifold Set
open scoped Topology NNReal ContDiff Manifold
namespace DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.HopfRinow
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

/-- Two ends force a complete Ricci-flat four-manifold to be flat. -/
theorem metricRm04At_eq_zero_of_ricciFlat_four_two_ends
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hdim : Module.finrank ℝ E = 4)
    (hRic : ∀ x : M, ∀ v w : TangentSpace I x, ricciTensor g x v w = 0)
    (hends : HasAtLeastEnds M 2) (x : M) : metricRm04At g x = 0 := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  let : MetricSpace M := riemMetricSpace (I := I) (M := M)
  let : ProperSpace M := properSpace_riemMetric (I := I) hg.complete g hEnorm
  obtain ⟨gamma, hgamma⟩ := exists_riemannian_metric_line_of_two_ends g hg hends
  have hiso : Isometry gamma := by
    apply Isometry.of_dist_eq
    intro s t
    rw [riemMetric_dist_eq (I := I),
      ← riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm, hgamma,
      ENNReal.toReal_ofReal (abs_nonneg _), Real.dist_eq]
  let b := busemann (fun t : ℝ≥0 => gamma t)
  have hRicnonneg (y : M) (v : TangentSpace I y) : 0 ≤ ricciTensor g y v v := by
    rw [hRic]
  have hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b := busemann_contMDiff g hEnorm hRicnonneg hiso
  have hunit (p : M) : g.inner p (gradientFun g b p) (gradientFun g b p) = 1 :=
    (opposite_busemann_gradient_unit g hEnorm hRicnonneg hiso p).1
  have hH (p : M) : hessFun g b p = 0 := busemann_hessian_eq_zero g hEnorm hRicnonneg hiso p
  obtain ⟨p₀, hs⟩ := affineFunction_splitting g hEnorm hb hunit hH
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  let _ : SigmaCompactSpace {q : M // b q = 0} :=
    (isClosed_eq hb.continuous continuous_const).sigmaCompactSpace
  obtain ⟨_, _, hdimK, _, Φ, _, _, hmetric⟩ := hs
  let K := affineFunctionKernel (I := I) b p₀.1
  let h := affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀
  have hdim3 : Module.finrank ℝ K = 3 := by dsimp only [K]; omega
  have hpull : Diffeomorph.pullbackMetricCross g Φ = h.prod (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [Diffeomorph.pullbackMetricCross_inner g Φ y v w,
      SmoothRiemannianMetric.prod_inner]
    have he : (euclideanMetric (E := ℝ)).inner y.2 v.2 w.2 = v.2 * w.2 := by
      change w.2 * v.2 = v.2 * w.2
      ring
    rw [he]
    exact hmetric y.1 v.1 w.1 y.2 v.2 w.2
  have hRicprod (y) (v w : TangentSpace (𝓘(ℝ, K).prod 𝓘(ℝ, ℝ)) y) :
      ricciTensor (h.prod (euclideanMetric (E := ℝ))) y v w = 0 := by
    rw [← hpull, ricciTensor_pullbackCross, hRic]
  apply metricRm04At_eq_zero_of_pullbackCross_eq_zero g Φ _ x
  intro y
  rw [hpull]
  exact metricRm04At_prod_real_eq_zero_of_ricciTensor_eq_zero h hdim3 hRicprod y

/-- A complete connected noncompact nonflat Ricci-flat four-manifold has exactly
one end, with ends defined by non-relatively-compact complement components. -/
theorem hasExactlyOneEnd_of_ricciFlat_four_nonflat
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hdim : Module.finrank ℝ E = 4)
    (hRic : ∀ x : M, ∀ v w : TangentSpace I x, ricciTensor g x v w = 0)
    (hnc : ¬ CompactSpace M) (p : M) (hnonflat : metricRm04At g p ≠ 0) :
    HasExactlyEnds M 1 := by
  refine ⟨?_, fun htwo => hnonflat
    (metricRm04At_eq_zero_of_ricciFlat_four_two_ends g hg hdim hRic htwo p)⟩
  refine ⟨∅, isCompact_empty, fun _ => p, ?_, ?_, ?_⟩
  · simp only [mem_empty_iff_false, not_false_eq_true, implies_true]
  · exact Function.injective_of_subsingleton _
  · intro i hc
    simp only [compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ, closure_univ] at hc
    exact hnc ⟨hc⟩

end DifferentialGeometry.Geometry.Topology
