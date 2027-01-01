/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.OpenNormalRadial
import HarmonicMaps.Geometry.Riemannian.LocalMovingCenterTestWindow
import HarmonicMaps.Analysis.Sobolev.ParametricH1Bounds
import HarmonicMaps.Analysis.Sobolev.OpenDirectionalEnergy

import HarmonicMaps.Geometry.Riemannian.NormalCoordinateError
import HarmonicMaps.Analysis.Sobolev.ParametricDisplacementEnergy

/-! # Actual displacement energy on the original open source

Retain the ambient normal chart and its corestriction. The coordinate H1
witness is built from the original weak gradients. Local smoothness supplies
integrability, and the same actual Jacobian transports the squared residual.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On the original chart image, the actual coordinate displacement is bounded
by comparison radial energy and the squared curvature error. -/
theorem integral_open_normal_weakDifferential_displacement_sq_le
    (g : SmoothRiemannianMetric I M) (x : M) (U : TopologicalSpace.Opens M)
    {K R r c β : ℝ} (hR : 0 < R)
    (A : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : A.source = Metric.ball (0 : E) R)
    (htgt : A.target = riemannianBallOf g x R) (hA : A.toFun = framedExpMap g x)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞) (hΨsrc : Ψ.source = A.source)
    (hval : ∀ z ∈ A.source, (Ψ z : M) = A z)
    (hdiff : ∀ z ∈ A.source, mfderiv 𝓘(ℝ, E) I Ψ z = mfderiv 𝓘(ℝ, E) I A z)
    (hc : 0 < c)
    (hJ : ∀ z ∈ Ψ.source, c ≤ orthonormalParamDensity (g.restrictOpen U) Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) z)
    (hβ : ∀ z ∈ Ψ.source, ∀ w : E,
      Real.sqrt ((g.restrictOpen U).inner (Ψ z)
        (mfderiv 𝓘(ℝ, E) I Ψ z w) (mfderiv 𝓘(ℝ, E) I Ψ z w)) ≤ β * ‖w‖)
    (ξ : E) (hξ : ‖ξ‖ ≤ r) (hwindow : 2 * r < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompacty : IsCompact (riemannianClosedBallOf g (A ξ) R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hinjy : InjOn (framedExpMap g (A ξ)) (Metric.ball (0 : E) R))
    (hsecx : ∀ q ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (hsecy : ∀ q ∈ riemannianBallOf g (A ξ) R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
    let hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source :=
      fun a => (hu a).hasWeakGrad.parametricMemH1WitnessOfBounds
        (hu a).memLp_self (hu a).memLp_grad Ψ hc hJ hβ
    let Y := restrictOpenTangentField U (gradFun g
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g (A ξ) q).toReal ^ 2))
    IntegrableOn (fun z => ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2)
      (Metric.ball (0 : E) r) volume ∧
    (∫ z in Metric.ball (0 : E) r, ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2) ≤
      (2 / c) * (∫ q in Ψ '' Metric.ball (0 : E) r,
        weakIntrinsicDirectionalEnergyDensity hu Y q
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) +
      (2 * ((46 / 15 : ℝ) * K ^ 2 * r ^ 3) ^ 2 / c) *
        (∫ q in Ψ '' Metric.ball (0 : E) r, weakIntrinsicEnergyDensity hu q
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _ n u hu hv Y
  let X := restrictOpenTangentField U (gradFun g
    (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g x q).toReal ^ 2))
  have hr : 0 ≤ r := (norm_nonneg ξ).trans hξ
  have hrR : r < R := by linarith
  have hmem (w : E) (hw : ‖w‖ ≤ r) : w ∈ A.source := by
    rw [hsrc, Metric.mem_ball, dist_zero_right]
    exact hw.trans_lt hrR
  have hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R) := by
    rw [← hsrc, ← hA]
    exact A.injOn
  have hs : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hlocx := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g x hinjx hs hsecx
  have hlocy := isLocalDiffeomorphOn_framedExpMap_of_sectional_bound g (A ξ) hinjy hs hsecy
  have hball : Metric.ball (0 : E) r ⊆ Ψ.source := by
    rw [hΨsrc, hsrc]
    exact Metric.ball_subset_ball hrR.le
  have hbound (w : E) (hw : ‖w‖ ≤ r) :
      riemannianEDistOf g x (A w) ≤ ENNReal.ofReal ‖w‖ := by
    have hb := riemannianEDistOf_expMap_le g x
      (exp_dom_of_inj g x hinjx (hsrc ▸ hmem w hw))
    rw [normalFrame_sqrt] at hb
    change riemannianEDistOf g x (framedExpMap g x w) ≤ _ at hb
    rw [← hA] at hb
    exact hb
  have hfin : riemannianEDistOf g x (A ξ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound ξ hξ)
  have hxy : (riemannianEDistOf g x (A ξ)).toReal ≤ r :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound ξ hξ)).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg ξ))).trans hξ
  obtain ⟨hbc, hBO, _, _⟩ :=
    framed_inverse_direction_squaredDistance_error_test_window_of_finite_edist
      g x (A ξ) hR hcompactx hcompacty hsmall hinjy hsecx hsecy
        A hsrc htgt hA hwindow hfin hxy
  have hAU : A.target ⊆ (U : Set M) := by
    intro q hq
    have he : (Ψ (A.symm q) : M) = q :=
      (hval (A.symm q) (A.map_target hq)).trans (A.right_inv hq)
    exact he ▸ (Ψ (A.symm q)).property
  have hBU : riemannianClosedBallOf g x r ⊆ U := by
    intro q hq
    apply hAU
    rw [htgt]
    exact hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR)
  have hKU : IsCompact ((Subtype.val : U → M) ⁻¹' riemannianClosedBallOf g x r) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hbc (by simpa using hBU)
  have hO : IsOpen (riemannianBallOf g (A ξ) R) :=
    isOpen_lt (continuous_riemannianEDist g (A ξ)) continuous_const
  have hfy := contMDiffOn_squaredDistance_of_framedExpMap g (A ξ) hR hinjy hlocy
  have hYsmooth := contMDiffOn_restrictOpenTangentField U (gradFun g
    (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g (A ξ) q).toReal ^ 2))
    (show ContMDiffOn I I.tangent ∞ (fun q =>
      (⟨q, gradFun g (fun a => (1 / 2 : ℝ) *
        (riemannianEDistOf g (A ξ) a).toReal ^ 2) q⟩ : TangentBundle I M))
        (riemannianBallOf g (A ξ) R) from fun q hq =>
      (gradientFun_contMDiffAt g (hfy.contMDiffAt (hO.mem_nhds hq))).contMDiffWithinAt)
  have hiy := integrableOn_weakIntrinsicDirectionalEnergyDensity
    (I := I) (g := g.restrictOpen U) (u := fun q a => u q a) hu Y hKU
    (hO.preimage continuous_subtype_val) (fun q hq => (hBO hq).2) hYsmooth
  have himage : Ψ '' Metric.ball (0 : E) r ⊆
      (Subtype.val : U → M) ⁻¹' riemannianClosedBallOf g x r := by
    rintro q ⟨z, hz, rfl⟩
    have hzn : ‖z‖ ≤ r := (show ‖z‖ < r from by
      simpa only [Metric.mem_ball, dist_zero_right] using hz).le
    change riemannianEDistOf g x (Ψ z : M) ≤ ENNReal.ofReal r
    rw [hval z (hmem z hzn)]
    exact (hbound z hzn).trans (ENNReal.ofReal_le_ofReal hzn)
  apply integral_parametric_weakDifferential_displacement_sq_le Ψ hv
    (fun _ _ _ => rfl) hc hball (fun z hz => hJ z (hball hz)) ξ X Y
  · intro z hz
    have haz : z ∈ A.source := hΨsrc ▸ hball hz
    simp only [X, restrictOpenTangentField_apply]
    change (mfderiv 𝓘(ℝ, E) I Ψ z z : E) =
      (gradFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g x q).toReal ^ 2)
        (Ψ z : M) : E)
    rw [hdiff z haz, hval z haz]
    change (mfderiv 𝓘(ℝ, E) I A.toFun z z : E) = _
    rw [hA]
    exact mfderiv_framedExpMap_radial_eq_gradient_squaredDistance g x hR hinjx hlocx
      (hsrc ▸ haz)
  · intro z hz
    have hzn : ‖z‖ ≤ r := (show ‖z‖ < r from by
      simpa only [Metric.mem_ball, dist_zero_right] using hz).le
    have he := framed_normal_coordinate_moving_center_error g x hR A hsrc htgt hA
      ξ hξ hwindow hcompactx hcompacty hsmall hinjy hsecx hsecy z hzn
    change Real.sqrt (g.inner (Ψ z : M)
      (X (Ψ z) - Y (Ψ z) - mfderiv 𝓘(ℝ, E) I Ψ z ξ)
      (X (Ψ z) - Y (Ψ z) - mfderiv 𝓘(ℝ, E) I Ψ z ξ)) ≤ _
    simp only [X, Y, restrictOpenTangentField_apply]
    rw [hval z (hmem z hzn), hdiff z (hmem z hzn)]
    exact he
  · exact hiy.mono_set himage
  · exact (integrable_weakIntrinsicEnergyDensity hu).integrableOn

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
