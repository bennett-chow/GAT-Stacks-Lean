import DifferentialGeometry.Geometry.Comparison.Distance.LocalSmoothness
import DifferentialGeometry.Geometry.Comparison.HalfSquaredDistance.Gradient

/-! Squared-distance coordinates and the first variation at a prescribed center. -/
noncomputable section
open Bundle Manifold Set Metric Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator NormalCoordinates

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Half the squared intrinsic distance to a fixed point, with the extended-distance
convention used by the underlying Riemannian metric. -/
def halfSquaredEDistOf (g : SmoothRiemannianMetric I M) (a y : M) : ℝ :=
  (1 / 2 : ℝ) * (riemannianEDistOf g y a).toReal ^ 2

theorem exists_open_smooth_halfSquaredEDistOf (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ a ∈ U, ContMDiffOn I 𝓘(ℝ) ∞ (halfSquaredEDistOf g a) U := by
  obtain ⟨U, hU, hp, hs⟩ := exists_open_contMDiff_riemannianEDistOf_sq g p
  refine ⟨U, hU, hp, fun a ha y hy => ContMDiffAt.contMDiffWithinAt ?_⟩
  exact contMDiffAt_const.mul ((hs.contMDiffAt ((hU.prod hU).mem_nhds ⟨hy, ha⟩)).comp y
    (contMDiffAt_id.prodMk contMDiffAt_const))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem inner_neg_smul_model (g : SmoothRiemannianMetric I M) (p : M)
    (t : ℝ) (v w : E) : g.inner p (-(t • v) : E) w = -(t * g.inner p v w) := by
  let A : E →L[ℝ] E →L[ℝ] ℝ := g.inner p
  change A (-(t • v)) w = -(t * A v w)
  simp

variable [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] [ConnectedSpace M]

/-- Every nonzero tangent direction is, up to a negative factor, the metric dual of
the differential of squared distance to a point in any prescribed neighborhood. -/
theorem exists_landmark_mfderiv_of_tangent (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : v ≠ 0) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ a ∈ U, ∃ t > (0 : ℝ), ContMDiffAt I 𝓘(ℝ) ∞ (halfSquaredEDistOf g a) p ∧
      ∀ w, mfderiv I 𝓘(ℝ) (halfSquaredEDistOf g a) p w = -(t * g.inner p v w) := by
  obtain ⟨g', W, hc, hW, hpW, hinner, hdist⟩ :=
    exists_riemannianMetricComplete_local_distance_eq g p
  obtain ⟨D, hD, hpD, hs⟩ := exists_open_smooth_halfSquaredEDistOf g p
  let : IsManifold I 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hn : IsMetricNorm g' := fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g' x w
  obtain ⟨ρ, hρ, hgrad⟩ := grad_halfSqDist_of_complete_metric g' hc p
  let c := normalChartAt g' p
  have hzero : (0 : E) ∈ c.target := zero_mem_normalChartAt_target g' p
  have hline : Tendsto (fun t : ℝ => t • (v : E)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℝ => t • (v : E)) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hparam : Tendsto (fun t : ℝ => c.symm (t • (v : E))) (𝓝[>] 0) (𝓝 p) := by
    have hp0 : c.symm 0 = p := normalChartAt_symm_zero g' p
    rw [← hp0]
    have hh := c.symm.contMDiffOn_toFun.contMDiffAt (c.open_target.mem_nhds hzero)
    exact hh.continuousAt.tendsto.comp hline
  have hsmall : Tendsto (fun t : ℝ => Real.sqrt (g'.inner p (t • v) (t • v))) (𝓝[>] 0) (𝓝 0) := by
    have H : Tendsto (fun t : ℝ => Real.sqrt (t * (t * g'.inner p v v)))
        (𝓝[>] 0) (𝓝 0) := by
      have C : Continuous (fun t : ℝ => Real.sqrt (t * (t * g'.inner p v v))) := by fun_prop
      simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [map_smul, smul_apply, smul_eq_mul] using H
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, c.symm (t • (v : E)) ∈ U ∩ W ∩ D :=
    hparam.eventually (inter_mem (inter_mem hU (hW.mem_nhds hpW)) (hD.mem_nhds hpD))
  obtain ⟨t, ⟨⟨htU, htW⟩, htD⟩, htT, htR, ht⟩ :=
    (hm.and ((hline.eventually (c.open_target.mem_nhds hzero)).and
      ((hsmall.eventually_lt_const hρ).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))))).exists
  let a := c.symm (t • (v : E))
  have ha : a ∈ c.source := c.map_target htT
  have hca : c a = t • (v : E) := c.right_inv htT
  have hne : a ≠ p := by
    intro he
    have ht0 : t • (v : E) = 0 := hca.symm.trans ((congrArg c he).trans (normalChartAt_centre g' p))
    exact (smul_ne_zero (ne_of_gt ht) hv) ht0
  have hsm := (hs a htD).contMDiffAt (hD.mem_nhds hpD)
  have hx : CenterOfMass.halfSqDist a =ᶠ[𝓝 p] halfSquaredEDistOf g a := by
    filter_upwards [hW.mem_nhds hpW] with y hy
    unfold CenterOfMass.halfSqDist halfSquaredEDistOf
    rw [HopfRinow.riemMetric_dist_eq (I := I), ← riemannianEDistOf_eq_riemannianEDist g' hn,
      (hdist y hy a htW).1]
  have hG := hgrad ha hne (show Real.sqrt (g'.inner p (c a : E) (c a : E)) < ρ by rwa [hca])
    ((hsm.mdifferentiableAt (by simp)).congr_of_eventuallyEq hx)
  refine ⟨a, htU, t, ht, hsm, fun w => ?_⟩
  have hDfun : (mfderiv I 𝓘(ℝ) (halfSquaredEDistOf g a) p w : ℝ) =
      mfderiv I 𝓘(ℝ) (CenterOfMass.halfSqDist a) p w := by
    rw [hx.mfderiv_eq]; rfl
  rw [hDfun, ← show g'.inner p (gradientFun g' (CenterOfMass.halfSqDist a) p) w =
    mfderiv I 𝓘(ℝ) (CenterOfMass.halfSqDist a) p w from inner_gradientFun g' _ p w]
  change gradientFun g' (CenterOfMass.halfSqDist a) p = -(c a : E) at hG
  rw [hG, hca]
  exact (inner_neg_smul_model g' p t (v : E) (w : E)).trans (by rw [hinner p hpW])

end DifferentialGeometry.Geometry.Riemannian
