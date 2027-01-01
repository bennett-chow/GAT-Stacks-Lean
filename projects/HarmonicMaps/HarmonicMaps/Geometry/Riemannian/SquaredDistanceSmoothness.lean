/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.CompactBallHessian
import DifferentialGeometry.Geometry.Exponential.BranchEnergy
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Comparison.Volume.RadialTransport
import DifferentialGeometry.Topology.Manifold.ZeroDimensional
import DifferentialGeometry.Geometry.Exponential.ConjugatePoint.Basic



/-! # Smooth squared-distance potentials on a prescribed local metric ball

Source: Chapter4, `l:stationary:local_radial_hessian_error` in the complete
working V153 manuscript. This local result does not close Theorem 5.5.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

section Complete
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [NeZero (Module.finrank ℝ E)]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem squaredDistance_inverseBranch_on_intrinsic_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) {K R : ℝ} (hR : 0 < R)
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (expMapIntrinsic g hEnorm p)
      {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z : M, (riemannianEDist I p z).toReal < R →
      ∀ v w : TangentSpace I z, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g z v w| ≤ K ^ 2) (q : M)
    (hq : (riemannianEDist I p q).toReal < R) :
    ∃ B : ExponentialInverseBranch g hEnorm p, q ∈ B.dom ∧
      branchEnergy g B =ᶠ[𝓝 q]
        (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2) ∧
      (show E from minimizingVec g hEnorm p q) ∈ B.hom.source := by
  let u := minimizingVec (I := I) g hEnorm p q
  have huexp : expMapIntrinsic (I := I) g hEnorm p u = q :=
    minimizingVec_exp g hEnorm p q
  have hulen : Real.sqrt (g.inner p u u) = (riemannianEDist I p q).toReal :=
    minimizingVec_len g hEnorm p q
  have huR : u ∈ {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R} := by
    change Real.sqrt (g.inner p u u) < R
    rw [hulen]
    exact hq
  have husq : g.inner p u u = (riemannianEDist I p q).toReal ^ 2 := by
    rw [← hulen, Real.sq_sqrt (DifferentialGeometry.metric_inner_self_nonneg g p u)]
  have hsmallu : K ^ 2 * g.inner p u u < (Real.pi / 2) ^ 2 := by
    rw [husq]
    apply lt_of_le_of_lt _ hsmall
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ ENNReal.toReal_nonneg hR.le).mpr hq.le) (sq_nonneg K)
  have huniq : ∀ v : TangentSpace I p,
      expMapIntrinsic (I := I) g hEnorm p v = expMapIntrinsic (I := I) g hEnorm p u →
      Real.sqrt (g.inner p v v) =
        (riemannianEDist I p (expMapIntrinsic (I := I) g hEnorm p u)).toReal → v = u := by
    intro v hv hlen
    apply hinj _ huR hv
    change Real.sqrt (g.inner p v v) < R
    rw [hlen, huexp]
    exact hq
  have hcurv : let γ := intrinsicGeodesic (I := I) g hEnorm p u
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v w : TangentSpace I (γ t),
        LinearIndependent ℝ ![v, w] →
        |sectionalCurvature (I := I) g (γ t) v w| ≤ K ^ 2 := by
    dsimp only
    intro t ht v w hLI
    apply hsec _ _ v w hLI
    have hb := intrinsicGeodesic_riemannianEDist_le g hEnorm p u ht.1.le
    rw [intrinsicGeodesic_zero, sub_zero] at hb
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) ht.1.le)] at hr
    exact (hr.trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) ht.2.le)).trans_lt huR
  obtain ⟨B, hu⟩ := exists_exponentialInverseBranch_of_sectional_bound
    g hEnorm p u hsmallu hcurv
  have hmem : ∀ᶠ z in 𝓝 (expMapIntrinsic g hEnorm p u),
      (minimizingVec g hEnorm p z : E) ∈ B.hom.source :=
    tendsto_minimizingVec_of_unique g hEnorm huniq (B.hom.open_source.mem_nhds hu)
  have hgerm := branchEnergy_min_germ g hEnorm B hmem
  have hqB : expMapIntrinsic g hEnorm p u ∈ B.dom := by
    have hhom : B.hom (tangentSpaceModelContinuousLinearEquiv (I := I) p u) =
        expMapIntrinsic g hEnorm p u := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using (B.hom_eq hu).symm
    rw [← hhom]
    exact B.hom.map_source hu
  rw [huexp] at hqB hgerm
  exact ⟨B, hqB, hgerm, hu⟩

/-- Smoothness on the entire prescribed intrinsic ball, including the center. -/
theorem contMDiffOn_squaredDistance_on_intrinsic_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) {K R : ℝ} (hR : 0 < R)
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (expMapIntrinsic g hEnorm p)
      {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z : M, (riemannianEDist I p z).toReal < R →
      ∀ v w : TangentSpace I z, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g z v w| ≤ K ^ 2) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2)
      {q | (riemannianEDist I p q).toReal < R} := by
  intro q hq
  obtain ⟨B, hqB, hgerm, _⟩ := squaredDistance_inverseBranch_on_intrinsic_ball
    g hEnorm p hR hsmall hinj hsec q hq
  exact ((contMDiffOn_branchEnergy B).contMDiffAt
    (B.hom.open_target.mem_nhds hqB)).congr_of_eventuallyEq
      hgerm.symm |>.contMDiffWithinAt

/-- On the prescribed intrinsic ball, the actual half squared distance
satisfies its eikonal identity, including at the center. -/
theorem inner_gradient_squaredDistance_on_intrinsic_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) {K R : ℝ} (hR : 0 < R)
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (expMapIntrinsic g hEnorm p)
      {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z : M, (riemannianEDist I p z).toReal < R →
      ∀ v w : TangentSpace I z, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g z v w| ≤ K ^ 2) (q : M)
    (hq : (riemannianEDist I p q).toReal < R) :
    let f := fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2
    g.inner q (gradientFun g f q) (gradientFun g f q) = 2 * f q := by
  obtain ⟨B, hqB, hgerm, _⟩ := squaredDistance_inverseBranch_on_intrinsic_ball
    g hEnorm p hR hsmall hinj hsec q hq
  have hgrad : gradientFun g (branchEnergy g B) q =
      gradientFun g (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2) q := by
    apply SmoothRiemannianMetric.eq_of_inner_eq_gen g
    intro w
    rw [inner_gradientFun, inner_gradientFun, mvfderiv_real_eq_mfderiv,
      mvfderiv_real_eq_mfderiv, hgerm.mfderiv_eq]
    rfl
  have h := branchEnergy_eikonal B hqB
  rw [hgrad, hgerm.self_of_nhds] at h
  exact h

/-- The gradient of the actual half squared distance is the terminal velocity
of the independently constructed minimizing geodesic. -/
theorem gradient_squaredDistance_eq_minimizing_terminal_velocity
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) {K R : ℝ} (hR : 0 < R)
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (expMapIntrinsic g hEnorm p)
      {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z : M, (riemannianEDist I p z).toReal < R →
      ∀ v w : TangentSpace I z, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g z v w| ≤ K ^ 2) (q : M)
    (hq : (riemannianEDist I p q).toReal < R) :
    (show E from gradientFun g
      (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2) q) =
      (show E from (intrinsicVelocityLift g hEnorm p (minimizingVec g hEnorm p q) 1).snd) := by
  obtain ⟨B, _, hgerm, hu⟩ := squaredDistance_inverseBranch_on_intrinsic_ball
    g hEnorm p hR hsmall hinj hsec q hq
  have hgrad : gradientFun g (branchEnergy g B) q =
      gradientFun g (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2) q := by
    apply SmoothRiemannianMetric.eq_of_inner_eq_gen g
    intro w
    rw [inner_gradientFun, inner_gradientFun, mvfderiv_real_eq_mfderiv,
      mvfderiv_real_eq_mfderiv, hgerm.mfderiv_eq]
    rfl
  have h := grad_branchEnergy B hu
  change (show E from gradientFun g (branchEnergy g B)
    (expMapIntrinsic g hEnorm p (minimizingVec g hEnorm p q))) = _ at h
  rw [minimizingVec_exp, hgrad] at h
  exact h

/-- Reversing that minimizing geodesic starts with the negative actual
squared-distance gradient, without defining an inverse exponential through it. -/
theorem intrinsicGeodesic_neg_gradient_squaredDistance
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) {K R : ℝ} (hR : 0 < R)
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (expMapIntrinsic g hEnorm p)
      {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z : M, (riemannianEDist I p z).toReal < R →
      ∀ v w : TangentSpace I z, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g z v w| ≤ K ^ 2) (q : M)
    (hq : (riemannianEDist I p q).toReal < R) :
    intrinsicGeodesic g hEnorm q
      (-gradientFun g (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2) q) =
      fun t => intrinsicGeodesic g hEnorm p (minimizingVec g hEnorm p q) (1 - t) := by
  have hgrad := gradient_squaredDistance_eq_minimizing_terminal_velocity
    g hEnorm p hR hsmall hinj hsec q hq
  have hrev := intrinsicGeo_reverse g hEnorm p (minimizingVec g hEnorm p q)
  let geo : M → E → ℝ → M := fun x v => intrinsicGeodesic g hEnorm x v
  have hfoot : (intrinsicVelocityLift g hEnorm p (minimizingVec g hEnorm p q) 1).proj = q :=
    minimizingVec_exp g hEnorm p q
  let V : E := (intrinsicVelocityLift g hEnorm p (minimizingVec g hEnorm p q) 1).snd
  change geo (intrinsicVelocityLift g hEnorm p (minimizingVec g hEnorm p q) 1).proj
    (-V) = _ at hrev
  rw [hfoot] at hrev
  have hV : V = (show E from gradientFun g
      (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2) q) := hgrad.symm
  rw [hV] at hrev
  exact hrev

end Complete

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A compact local ball, actual exponential injectivity and strict sectional
smallness give a smooth squared-distance potential on the same open ball. The original
source need not be complete; the center and zero dimension are included. -/
private theorem squaredDistance_potential_of_isCompact_closedBall
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (riemannianClosedBallOf g p R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (expMap g p) {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (riemannianBallOf g p R) ∧
      ∀ q ∈ riemannianBallOf g p R,
        g.inner q (gradientFun g f q) (gradientFun g f q) = 2 * f q ∧
        -gradientFun g f q ∈ expDomain g q ∧
        expMap g q (-gradientFun g f q) = p := by
  dsimp only
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hdim
    have hz : (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2) =
        fun _ => (0 : ℝ) := by
      funext z
      rw [Subsingleton.elim z p, riemannianEDistOf_self]
      norm_num
    rw [hz]
    refine ⟨contMDiffOn_const, ?_⟩
    intro q _
    simp only [gradientFun_const, map_zero, neg_zero]
    refine ⟨?_, zero_mem_expDomain g q, (expMap_zero g q).trans (Subsingleton.elim q p)⟩
    rw [Subsingleton.elim q p, riemannianEDistOf_self]
    norm_num
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  obtain ⟨g', W, hcomplete, hW, hball, heq, hle, hd, _, _, _⟩ :=
    Geometry.exists_complete_metric_extension_of_riemannianClosedBall g p hcompact
  have hinj' := (injOn_expMap_iff_of_dominating_complete_metric
    g g' hcomplete hW hball heq hle).mp hinj
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm g' := tensor0SBundle_enorm_eq_riemannianBundle_enorm g'
  have hdist (x y : M) : riemannianEDistOf g' x y = riemannianEDist I x y :=
    riemannianEDistOf_eq_riemannianEDist g' hEnorm x y
  rw [expMap_eq_expMapIntrinsic g' hEnorm p] at hinj'
  have hsec' : ∀ z : M, (riemannianEDist I p z).toReal < R →
      ∀ v w : TangentSpace I z, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g' z v w| ≤ K ^ 2 := by
    intro z hz v w hvw
    have hz' : riemannianEDistOf g' p z < ENNReal.ofReal R := by
      apply (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g' p z)
        ENNReal.ofReal_ne_top).mp
      rwa [hdist, ENNReal.toReal_ofReal hR.le]
    have hzg : z ∈ riemannianBallOf g p R :=
      (edistOf_mono g g' hle p z).trans_lt hz'
    have hzW : z ∈ W := hball (show riemannianEDistOf g p z ≤ ENNReal.ofReal R from hzg.le)
    have hcurv : sectionalCurvature g' z v w = sectionalCurvature g z v w := by
      rw [sectionalCurvature_eq_metricRm04StandardAt_div,
        sectionalCurvature_eq_metricRm04StandardAt_div,
        metricRm04StandardAt_congr_metric g g' hW heq hzW, heq z hzW]
    rw [hcurv]
    exact hsec z hzg v w hvw
  have hs := contMDiffOn_squaredDistance_on_intrinsic_ball
    g' hEnorm p hR hsmall hinj' hsec'
  have hrestrict : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2)
      (riemannianBallOf g p R) := by
    apply hs.mono
    intro q hq
    change (riemannianEDist I p q).toReal < R
    rw [← hdist p q, hd q hq]
    exact ENNReal.toReal_lt_of_lt_ofReal hq
  refine ⟨hrestrict.congr (fun q hq => ?_), ?_⟩
  · rw [← hdist p q, hd q hq]
  intro q hq
  have hq' : (riemannianEDist I p q).toReal < R := by
    rw [← hdist p q, hd q hq]
    exact ENNReal.toReal_lt_of_lt_ofReal hq
  have hgerm : (fun y => (1 / 2 : ℝ) * (riemannianEDist I p y).toReal ^ 2) =ᶠ[𝓝 q]
      (fun y => (1 / 2 : ℝ) * (riemannianEDistOf g p y).toReal ^ 2) := by
    have hU : IsOpen (riemannianBallOf g p R) :=
      isOpen_lt (continuous_riemannianEDist g p) continuous_const
    filter_upwards [hU.mem_nhds hq] with y hy
    rw [← hdist p y, hd y hy]
  have hmetric := heq q (hball (show riemannianEDistOf g p q ≤ ENNReal.ofReal R from hq.le))
  have hgrad : gradientFun g'
      (fun y => (1 / 2 : ℝ) * (riemannianEDist I p y).toReal ^ 2) q =
      gradientFun g
        (fun y => (1 / 2 : ℝ) * (riemannianEDistOf g p y).toReal ^ 2) q := by
    rw [gradientFun_congr_metric g g' _ hmetric]
    apply SmoothRiemannianMetric.eq_of_inner_eq_gen g
    intro w
    rw [inner_gradientFun, inner_gradientFun, mvfderiv_real_eq_mfderiv,
      mvfderiv_real_eq_mfderiv, hgerm.mfderiv_eq]
    rfl
  have h := inner_gradient_squaredDistance_on_intrinsic_ball
    g' hEnorm p hR hsmall hinj' hsec' q hq'
  dsimp only at h
  rw [hgrad, hmetric, ← hdist p q, hd q hq] at h
  refine ⟨h, ?_⟩
  let v : TangentSpace I q := -gradientFun g
    (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2) q
  have hvec : v = -gradientFun g'
      (fun z => (1 / 2 : ℝ) * (riemannianEDist I p z).toReal ^ 2) q := by
    dsimp only [v]
    rw [hgrad]
  have hrev := intrinsicGeodesic_neg_gradient_squaredDistance
    g' hEnorm p hR hsmall hinj' hsec' q hq'
  have hrad (t : ℝ) : expMap g' q (t • v) =
      intrinsicGeodesic g' hEnorm p (minimizingVec g' hEnorm p q) (1 - t) := by
    calc
      _ = intrinsicGeodesic g' hEnorm q v t :=
        (expMap_smul g' q v t).trans
          (congrFun (maximalGeodesic_eq_intrinsicGeodesic g' hEnorm q v) t)
      _ = _ := by rw [hvec]; exact congrFun hrev t
  have hv' : v ∈ expDomain g' q := by
    rw [expDomain_eq_univ_of_completeSpace g' hEnorm q]
    trivial
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, expMap g' q (t • v) ∈ W := by
    intro t ht
    apply hball
    change riemannianEDistOf g p (expMap g' q (t • v)) ≤ ENNReal.ofReal R
    have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have ht1 : 1 - t ≤ 1 := sub_le_self _ ht.1
    have hlen : Real.sqrt (g'.inner p (minimizingVec g' hEnorm p q)
        (minimizingVec g' hEnorm p q)) = (riemannianEDist I p q).toReal :=
      minimizingVec_len g' hEnorm p q
    have hb := intrinsicGeodesic_riemannianEDist_le
      g' hEnorm p (minimizingVec g' hEnorm p q) ht0
    rw [intrinsicGeodesic_zero, sub_zero] at hb
    calc
      _ ≤ riemannianEDistOf g' p (expMap g' q (t • v)) := edistOf_mono g g' hle _ _
      _ = riemannianEDist I p
          (intrinsicGeodesic g' hEnorm p (minimizingVec g' hEnorm p q) (1 - t)) := by
        rw [hrad, hdist]
      _ ≤ ENNReal.ofReal (Real.sqrt (g'.inner p (minimizingVec g' hEnorm p q)
          (minimizingVec g' hEnorm p q)) * (1 - t)) := hb
      _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal
        ((mul_le_of_le_one_right (Real.sqrt_nonneg _) ht1).trans (hlen.trans_le hq'.le))
  obtain ⟨hv, hend⟩ := expMap_eq_of_metric_eqOn_segment g' g hW heq hv' hseg
  refine ⟨hv, hend.trans ?_⟩
  simpa only [one_smul, sub_self, intrinsicGeodesic_zero] using hrad 1

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Smoothness on the original prescribed compact-ball window. -/
theorem contMDiffOn_squaredDistance_of_isCompact_closedBall
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (riemannianClosedBallOf g p R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (expMap g p) {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2)
      (riemannianBallOf g p R) :=
  (squaredDistance_potential_of_isCompact_closedBall g p hR hcompact hsmall hinj hsec).1

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The eikonal identity holds on the original prescribed compact-ball window,
including the center and zero dimension, without source completeness. -/
theorem inner_gradient_squaredDistance_of_isCompact_closedBall
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (riemannianClosedBallOf g p R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (expMap g p) {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
    ∀ q ∈ riemannianBallOf g p R,
      g.inner q (gradientFun g f q) (gradientFun g f q) = 2 * f q :=
  fun q hq => ((squaredDistance_potential_of_isCompact_closedBall
    g p hR hcompact hsmall hinj hsec).2 q hq).1

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The negative gradient of the actual squared-distance potential is an actual
exponential-domain vector back to its center. The original source may be incomplete. -/
theorem expMap_neg_gradient_squaredDistance_of_isCompact_closedBall
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (riemannianClosedBallOf g p R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (expMap g p) {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (q : M) (hq : q ∈ riemannianBallOf g p R) :
    let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2;
    -gradientFun g f q ∈ expDomain g q ∧ expMap g q (-gradientFun g f q) = p :=
  ((squaredDistance_potential_of_isCompact_closedBall
    g p hR hcompact hsmall hinj hsec).2 q hq).2

end DifferentialGeometry.Geometry.Riemannian.Exponential
end

/-! # Identifying squared-distance gradients with inverse exponential vectors -/
noncomputable section
open Set Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Injectivity identifies the negative squared-distance gradient with an
independently specified vector whose exponential is the center. -/
theorem gradient_squaredDistance_eq_neg_of_expMap_eq
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (riemannianClosedBallOf g p R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (expMap g p) {v : TangentSpace I p | Real.sqrt (g.inner p v v) < R})
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (q : M) (hq : q ∈ riemannianBallOf g p R)
    (hinjq : InjOn (expMap g q) {v : TangentSpace I q | Real.sqrt (g.inner q v v) < R})
    (u : TangentSpace I q) (hu : Real.sqrt (g.inner q u u) < R) (hup : expMap g q u = p) :
    gradientFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2) q = -u := by
  let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
  have hback := expMap_neg_gradient_squaredDistance_of_isCompact_closedBall
    g p hR hcompact hsmall hinj hsec q hq
  have heik := inner_gradient_squaredDistance_of_isCompact_closedBall
    g p hR hcompact hsmall hinj hsec q hq
  have hsq : g.inner q (gradientFun g f q) (gradientFun g f q) =
      (riemannianEDistOf g p q).toReal ^ 2 := heik.trans (by dsimp only; ring)
  have hlen : Real.sqrt (g.inner q (-gradientFun g f q) (-gradientFun g f q)) =
      (riemannianEDistOf g p q).toReal := by
    simp only [map_neg, neg_apply, neg_neg]
    rw [hsq, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hneg : -gradientFun g f q = u :=
    hinjq (by change Real.sqrt (g.inner q (-gradientFun g f q) (-gradientFun g f q)) < R
              rw [hlen]; exact ENNReal.toReal_lt_of_lt_ofReal hq)
      hu (hback.2.trans hup.symm)
  simpa only [neg_neg] using congrArg Neg.neg hneg

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
