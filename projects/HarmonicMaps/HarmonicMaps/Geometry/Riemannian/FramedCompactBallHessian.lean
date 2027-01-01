/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.DistanceHessianBounds
import HarmonicMaps.Geometry.Riemannian.CompleteMetricExponential
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import HarmonicMaps.Geometry.Riemannian.NormalExponentialCurvature
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal

import HarmonicMaps.Geometry.Riemannian.ConnectedComponentCompactness
import HarmonicMaps.Geometry.Riemannian.SectionalCurvatureRestriction
import HarmonicMaps.Geometry.Riemannian.ConnectedComponentExponential
import HarmonicMaps.Geometry.Riemannian.FramedExponentialRadial
import HarmonicMaps.Geometry.Riemannian.HessianRestriction
import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! # Local squared-distance Hessian on the original source

Apply the existing compact-ball comparison on the center's sigma-compact
component, then transport its actual distance, exponential, curvature and Hessian
back by the inclusion. The ambient potential is independently smooth through its
normal inverse. The public theorem requires no ambient sigma compactness,
connectedness or completeness. The original full-radius hypotheses and bound
are unchanged; the auxiliary-metric argument is private.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual local injectivity, sectional control and a compact closed ball give
its squared-distance Hessian bound, without global connectedness or completeness. -/
private theorem squaredDistance_hessian_on_sigmaCompact_source [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (riemannianClosedBallOf g p R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    {q : M} (hq : q ∈ riemannianBallOf g p R) (Y : TangentSpace I q) :
    |hessFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2) q Y Y -
        g.inner q Y Y| ≤
      (K ^ 2 * (riemannianEDistOf g p q).toReal ^ 2) * g.inner q Y Y := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := (Module.finrank_zero_iff (R := ℝ)).mp hdim
    have hY : Y = 0 := @Subsingleton.elim E hsub Y 0
    simp only [hY, map_zero, sub_self, abs_zero, mul_zero, le_refl]
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g p hinj hsmall hsec
  obtain ⟨Φ, _, htgt, hΦ, hnorm⟩ :=
    exists_framedExpMap_partialDiffeomorph_on_ball g p hR hinj hloc
  let v : M → TangentSpace I p := fun a => normalFrame g p (Φ.symm a)
  have hlen (a : M) (ha : a ∈ Φ.target) :
      Real.sqrt (g.inner p (v a) (v a)) = (riemannianEDistOf g p a).toReal := by
    exact (normalFrame_sqrt g p (Φ.symm a)).trans (hnorm a (htgt ▸ ha)).1
  have hvR (a : M) (ha : a ∈ Φ.target) : Real.sqrt (g.inner p (v a) (v a)) < R :=
    (hlen a ha).trans_lt (ENNReal.toReal_lt_of_lt_ofReal
      (show a ∈ riemannianBallOf g p R from htgt ▸ ha))
  have hvexp (a : M) (ha : a ∈ Φ.target) : expMap g p (v a) = a := by
    change framedExpMap g p (Φ.symm a) = a
    rw [← hΦ]
    exact Φ.right_inv ha
  have hqΦ : q ∈ Φ.target := htgt.symm ▸ hq
  obtain ⟨g', W, hcomplete, hW, hball, heq, hle, _, _, _, _⟩ :=
    Geometry.exists_complete_metric_extension_of_riemannianClosedBall g p hcompact
  have hpW : p ∈ W := hball (by
    change riemannianEDistOf g p p ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le)
  have hqW : q ∈ W := hball (show riemannianEDistOf g p q ≤ ENNReal.ofReal R from le_of_lt hq)
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g'.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g'.inner, g'.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm g' := tensor0SBundle_enorm_eq_riemannianBundle_enorm g'
  have hexp (a : M) (ha : a ∈ Φ.target) :
      expMapIntrinsic g' hEnorm p (v a) = a := by
    rw [← expMap_eq_expMapIntrinsic g' hEnorm p]
    exact (expMap_eq_of_dominating_complete_metric g g' hcomplete hW hball heq hle
      (hvR a ha)).2.symm.trans (hvexp a ha)
  have hlen' : Real.sqrt (g'.inner p (v q) (v q)) =
      (riemannianEDistOf g p q).toReal := by rw [heq p hpW]; exact hlen q hqΦ
  have hsq : g'.inner p (v q) (v q) = (riemannianEDistOf g p q).toReal ^ 2 := by
    rw [← hlen', Real.sq_sqrt (metric_inner_self_nonneg g' p (v q))]
  have hsmall' : K ^ 2 * g'.inner p (v q) (v q) < (Real.pi / 2) ^ 2 := by
    rw [hsq]
    exact (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ ENNReal.toReal_nonneg hR.le).mpr
        (ENNReal.toReal_lt_of_lt_ofReal hq).le) (sq_nonneg K)).trans_lt hsmall
  have hpath (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      intrinsicGeodesic g' hEnorm p (v q) t ∈ riemannianBallOf g p R := by
    have hb := intrinsicGeodesic_riemannianEDist_le g' hEnorm p (v q) ht.1.le
    rw [intrinsicGeodesic_zero, sub_zero, hlen'] at hb
    calc riemannianEDistOf g p (intrinsicGeodesic g' hEnorm p (v q) t)
        ≤ riemannianEDistOf g' p (intrinsicGeodesic g' hEnorm p (v q) t) :=
          edistOf_mono g g' hle _ _
      _ = riemannianEDist I p (intrinsicGeodesic g' hEnorm p (v q) t) :=
          riemannianEDistOf_eq_riemannianEDist g' hEnorm _ _
      _ ≤ ENNReal.ofReal ((riemannianEDistOf g p q).toReal * t) := hb
      _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR).mpr
          ((mul_le_of_le_one_right ENNReal.toReal_nonneg ht.2.le).trans_lt
            (ENNReal.toReal_lt_of_lt_ofReal hq))
  have hsec' : let γ := intrinsicGeodesic g' hEnorm p (v q)
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ a b : TangentSpace I (γ t),
        LinearIndependent ℝ ![a, b] → |sectionalCurvature g' (γ t) a b| ≤ K ^ 2 := by
    dsimp only
    intro t ht a b hab
    have hz := hpath t ht
    have hzW := hball (show riemannianEDistOf g p
      (intrinsicGeodesic g' hEnorm p (v q) t) ≤ ENNReal.ofReal R from le_of_lt hz)
    have he : sectionalCurvature g' (intrinsicGeodesic g' hEnorm p (v q) t) a b =
        sectionalCurvature g (intrinsicGeodesic g' hEnorm p (v q) t) a b := by
      rw [sectionalCurvature_eq_metricRm04StandardAt_div,
        sectionalCurvature_eq_metricRm04StandardAt_div,
        metricRm04StandardAt_congr_metric g g' hW heq hzW, heq _ hzW]
    rw [he]
    exact hsec _ hz a b hab
  obtain ⟨B, hB⟩ := exists_exponentialInverseBranch_of_sectional_bound
    g' hEnorm p (v q) hsmall' hsec'
  have hvc : ContinuousAt (fun a => tangentSpaceModelContinuousLinearEquiv (I := I) p
      (v a)) q := by
    exact (tangentSpaceModelContinuousLinearEquiv (I := I) p).continuous.continuousAt.comp
      ((normalFrame g p).continuous.continuousAt.comp
        ((Φ.contMDiffOn_invFun q hqΦ).contMDiffAt (Φ.open_target.mem_nhds hqΦ)).continuousAt)
  have hnear : ∀ᶠ a in 𝓝 q,
      tangentSpaceModelContinuousLinearEquiv (I := I) p (v a) ∈ B.hom.source :=
    hvc.preimage_mem_nhds (B.hom.open_source.mem_nhds hB)
  have hgerm : branchEnergy g' B =ᶠ[𝓝 q]
      (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) := by
    filter_upwards [hnear, Φ.open_target.mem_nhds hqΦ] with a ha haΦ
    have he := branchEnergy_exp B ha
    rw [hexp a haΦ, heq p hpW] at he
    rw [he, ← hlen a haΦ, Real.sq_sqrt (metric_inner_self_nonneg g p (v a))]
  have hb := abs_branchEnergy_hess_sub_inner_le_of_sectional_bound B hB
    hsmall'.le hsec'
  rw [hexp q hqΦ] at hb
  have hbY := hb Y
  rw [hessFun_congr g' hgerm, hessFun_apply_congr_metric g g' hW heq _ hqW,
    heq q hqW, hsq] at hbY
  exact hbY

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original compact-ball Hessian estimate is component local and needs
no ambient sigma-compactness assumption. -/
theorem abs_squaredDistance_hess_sub_inner_le_of_framed_compact_ball
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ} (hR : 0 < R)
    (hcompact : IsCompact (riemannianClosedBallOf g p R))
    (hsmall : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2)
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hsec : ∀ z ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    {q : M} (hq : q ∈ riemannianBallOf g p R) (Y : TangentSpace I q) :
    |hessFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2) q Y Y -
        g.inner q Y Y| ≤
      (K ^ 2 * (riemannianEDistOf g p q).toReal ^ 2) * g.inner q Y Y := by
  let C : TopologicalSpace.Opens M := connectedComponentOpen (I := I) p
  let pC : C := connectedComponentPoint (I := I) p
  let gC : SmoothRiemannianMetric I C := g.restrictOpen C
  let : SigmaCompactSpace C :=
    Geometry.sigmaCompactSpace_connectedComponent_of_smoothRiemannianMetric g p
  have hd (a : C) : riemannianEDistOf gC pC a = riemannianEDistOf g p (a : M) :=
    Geometry.Metric.edistOf_restrictOpen_connCompOpen g p pC a
  have hclosed : IsClosed (C : Set M) := by
    change IsClosed (connectedComponent p)
    exact isClosed_connectedComponent
  have hclosedBall : riemannianClosedBallOf gC pC R =
      (Subtype.val : C → M) ⁻¹' riemannianClosedBallOf g p R := by
    ext a
    change riemannianEDistOf gC pC a ≤ ENNReal.ofReal R ↔
      riemannianEDistOf g p (a : M) ≤ ENNReal.ofReal R
    rw [hd a]
  have hcompactC : IsCompact (riemannianClosedBallOf gC pC R) := by
    rw [hclosedBall]
    exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hcompact
  have hframed (z : E) : (framedExpMap (M := C) gC pC z : M) = framedExpMap g p z := by
    change (expMap (M := C) (g.restrictOpen C) pC (normalFrame (g.restrictOpen C) pC z) : M) =
      expMap g p (normalFrame g p z)
    rw [expMap_restrictOpen_connectedComponent g p pC, mfderiv_subtype_val_apply,
      normalFrame_restrictOpen]
    rfl
  have hinjC : InjOn (framedExpMap gC pC) (Metric.ball (0 : E) R) := by
    intro u hu v hv heq
    apply hinj hu hv
    rw [← hframed u, ← hframed v]
    exact congrArg (Subtype.val : C → M) heq
  have hsecC : ∀ a ∈ riemannianBallOf gC pC R, ∀ v w : TangentSpace I a,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature gC a v w| ≤ K ^ 2 := by
    intro a ha v w hLI
    have haM : (a : M) ∈ riemannianBallOf g p R := by
      change riemannianEDistOf g p (a : M) < ENNReal.ofReal R
      rw [← hd a]
      exact ha
    change |sectionalCurvature (g.restrictOpen C) a v w| ≤ K ^ 2
    simp only [sectionalCurvature_restrictOpen, mfderiv_subtype_val_apply]
    exact hsec a haM v w hLI
  have hqCmem : q ∈ C := Geometry.Metric.edistOf_ball_subset_connCompOpen g p R hq
  let qC : C := ⟨q, hqCmem⟩
  have hqC : qC ∈ riemannianBallOf gC pC R := by
    change riemannianEDistOf gC pC qC < ENNReal.ofReal R
    rw [hd qC]
    exact hq
  have hb := squaredDistance_hessian_on_sigmaCompact_source
    gC pC hR hcompactC hsmall hinjC hsecC hqC (show TangentSpace I qC from Y)
  have hpot : (fun a : C => (1 / 2 : ℝ) * (riemannianEDistOf gC pC a).toReal ^ 2) =
      (fun a : C => (1 / 2 : ℝ) * (riemannianEDistOf g p (a : M)).toReal ^ 2) := by
    funext a
    rw [hd a]
  have hloc := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g p hinj hsmall hsec
  have hf := contMDiffOn_squaredDistance_of_framedExpMap g p hR hinj hloc
  have hO : IsOpen (riemannianBallOf g p R) :=
    isOpen_lt (Riemannian.continuous_riemannianEDist g p) continuous_const
  rw [hpot, hessFun_restrictOpen_of_contMDiffOn g C hO hf qC hq, hd qC] at hb
  rw [mfderiv_subtype_val (I := I) C qC] at hb
  change |hessFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2)
      q Y Y - g.inner q Y Y| ≤
    (K ^ 2 * (riemannianEDistOf g p q).toReal ^ 2) * g.inner q Y Y at hb
  exact hb

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end
