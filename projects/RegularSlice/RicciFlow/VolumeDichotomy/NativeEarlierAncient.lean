/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.WorldlineNativeSolution
import RicciFlow.VolumeDichotomy.NormedThreeCurvatureRank
import DifferentialGeometry.Geometry.Curvature.DimensionThree.ScalarPositivity
import RicciFlow.VolumeDichotomy.SpatialScalarNoncollapse
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Locality
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Invariance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness

/-! # Rebasing an actual ordinary ancient flow at an earlier terminal slice -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem earlier_native_time_shift
    {q : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hq : RicciFlow.Geometry.IsRicciFlowOn q T) (s : ℝ) :
    RicciFlow.Geometry.IsRicciFlowOn (fun t => q (s+t)) ((fun t => s+t) ⁻¹' T) where
  locallySmooth a ha b hb hab := by
    intro p hp
    let f : ℝ × M → ℝ × M := fun z => (s+z.1,z.2)
    have hf : ContMDiff (𝓘(ℝ,ℝ).prod I) (𝓘(ℝ,ℝ).prod I) ∞ f :=
      (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
    have hp' : f p ∈ Icc (s+a) (s+b) ×ˢ (univ : Set M) :=
      ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,mem_univ _⟩
    obtain ⟨U,hU,l,hl,heq⟩ := hq.locallySmooth (s+a) ha (s+b) hb (by linarith) (f p) hp'
    refine ⟨f ⁻¹' U,hf.continuous.continuousAt.preimage_mem_nhds hU,
      fun z => l (f z),hl.comp hf.contMDiffOn (fun _ hz => hz),fun z hz hzS => heq (f z) hz ?_⟩
    exact ⟨⟨by linarith [hzS.1.1],by linarith [hzS.1.2]⟩,mem_univ _⟩
  equation t ht x v w := by
    have hd : HasDerivWithinAt (fun t => s+t) 1 ((fun t => s+t) ⁻¹' T) t :=
      ((hasDerivAt_id t).const_add s).hasDerivWithinAt
    have hh := (hq.equation (s+t) ht x v w).comp t hd (fun _ hz => hz)
    simpa only [Function.comp_def,mul_one] using hh

/-- The actual translated metric, with terminal time zero corresponding to `s`. -/
def nativeEarlierAncientSolution (q : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    SolutionOn (I := I) (M := M) ancientTimeInterval :=
  { base := { metric := fun t => q (s + t) } }

omit [SigmaCompactSpace M] in
/-- Every compact backward window is strictly inside the original open ancient
interval. Thus the translated family is a genuine pinned ancient solution,
including regularity at its new terminal slice. -/
theorem nativeEarlierAncientSolution_isSolutionOn
    {q : ℝ → SmoothRiemannianMetric I M} {τ : ℝ}
    (hq : RicciFlow.Geometry.IsRicciFlowOn q (Iio τ)) {s : ℝ} (hs : s < τ) :
    IsSolutionOn (nativeEarlierAncientSolution q s) := by
  apply isSolutionOn_of_closed_backward_windows (nativeEarlierAncientSolution q s)
    (T := 0) (fun _ ht => ht)
  intro n
  have hab : 0 - ((n + 1 : ℕ) : ℝ) < 0 := sub_neg.mpr (by positivity)
  exact nativeWorldlineClosedSolution_isSolutionOn (earlier_native_time_shift hq s) hab
    (fun t ht => by change s + t < τ; linarith [ht.2])

/-- The rebased pointed flow uses the original manifold and a specified original
point; it performs no compactification or change of geometric source. -/
def nativeEarlierAncientPointedFlow
    {q : ℝ → SmoothRiemannianMetric I M} {τ : ℝ}
    (hq : RicciFlow.Geometry.IsRicciFlowOn q (Iio τ)) {s : ℝ} (hs : s < τ) (o : M) :
    PointedFlowData (I := I) ancientTimeInterval where
  M := M
  topology := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigmaCompact := inferInstance
  t2 := inferInstance
  t2TangentBundle := inferInstance
  basepoint := o
  S := nativeEarlierAncientSolution q s
  isSolution := nativeEarlierAncientSolution_isSolutionOn hq hs

omit [I.Boundaryless] in
/-- In the nonnegative rank-one branch, scalar-controlled noncollapse implies
native curvature-controlled spatial noncollapse with the identical constant.
The identity used is the actual three-dimensional invariant `|Rm|² = S²`. -/
theorem scalar_noncollapse_to_native_rankOne
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hdim : Module.finrank ℝ E = 3) {κ : ℝ} (hk : 0 < κ)
    (hcone : ∀ t ∈ D.carrier, ∀ x,
      metricAlgebraicCurvatureTensorAt (S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone)
    (hrank : ∀ t ∈ D.carrier, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) x)) = 1)
    (hnc : ∀ t ∈ D.carrier, SpatialScalarNoncollapse (S.base.metric t) κ)
    (time : D.FlowTime) (B : FlowMetricBall S time) :
    B.IsSpatiallyKappaNoncollapsed κ := by
  intro hB
  rw [FlowMetricBall.isKappaNoncollapsed_iff_riemannianBallOf]
  refine ⟨hk, hnc time time.2 B.center B.radius B.radius_pos ?_⟩
  intro x hx
  have hp := metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
    hdim (S.base.metric time) x (hcone time time.2 x) (hrank time time.2 x)
  have he := (curvature_rank_one_iff_normSq_eq_scalar_sq_normed
    (S.base.metric time) x hdim (hcone time time.2 x) hp).mp (hrank time time.2 x)
  have hb := hB x hx
  change B.radius ^ 4 * normSq0S (S.base.metric time) x 4
    (metricRm04At (S.base.metric time) x) ≤ 1 at hb
  rw [he] at hb
  have hr := B.radius_pos
  have hmul : B.radius ^ 2 * metricScalarAt (S.base.metric time) x ≤ 1 := by
    nlinarith [sq_nonneg (B.radius ^ 2 * metricScalarAt (S.base.metric time) x - 1)]
  have hd : metricScalarAt (S.base.metric time) x ≤ 1 / B.radius ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).2 (by nlinarith [hmul])
  simpa only [one_div, inv_pow] using hd

end RicciFlow.VolumeDichotomy
