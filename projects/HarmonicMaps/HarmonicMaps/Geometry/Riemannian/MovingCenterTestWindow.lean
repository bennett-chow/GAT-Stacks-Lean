/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.FramedMovingCenterGradient
import HarmonicMaps.Geometry.Riemannian.SquaredDistanceSmoothness
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # A common smooth test window for the actual moving-center error

The compact smaller ball and actual error field are determined by geometry
alone. Both ambient and original-open-source integrations use this same proof.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual two-center error is a smooth test field near the full compact
smaller ball and satisfies the pointwise bound there. This geometry is
independent of the Sobolev map and its open source. -/
theorem framed_inverse_direction_squaredDistance_error_test_window
    (g : SmoothRiemannianMetric I M) (x y : M) {K R : ℝ} (hR : 0 < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompacty : IsCompact (riemannianClosedBallOf g y R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hinjy : InjOn (framedExpMap g y) (Metric.ball (0 : E) R))
    (hsecx : ∀ z ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hsecy : ∀ z ∈ riemannianBallOf g y R, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Φ.source = Metric.ball (0 : E) R)
    (htgt : Φ.target = riemannianBallOf g x R) (hΦ : Φ.toFun = framedExpMap g x)
    {r : ℝ} (hwindow : 2 * r < R) (hxy : (riemannianEDistOf g x y).toReal ≤ r) :
    let D := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => Φ.symm y)
    let Yx := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2)
    let Yy := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2)
    let Z := fun q => Yx q - Yy q - D q
    let B := riemannianClosedBallOf g x r
    let O := riemannianBallOf g x R ∩ riemannianBallOf g y R
    IsCompact B ∧ B ⊆ O ∧
      ContMDiffOn I I.tangent ∞ (fun q => (⟨q, Z q⟩ : TangentBundle I M)) O ∧
      ∀ q ∈ B, Real.sqrt (g.inner q (Z q) (Z q)) ≤ (46 / 15 : ℝ) * K ^ 2 * r ^ 3 := by
  dsimp only
  have hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R) := by
    rw [← hsrc, ← hΦ]
    exact Φ.injOn
  let D := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => Φ.symm y)
  let fx := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2
  let fy := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2
  let Yx := gradFun g fx
  let Yy := gradFun g fy
  let Z := fun q => Yx q - Yy q - D q
  let B := riemannianClosedBallOf g x r
  let O := riemannianBallOf g x R ∩ riemannianBallOf g y R
  have hr : 0 ≤ r := ENNReal.toReal_nonneg.trans hxy
  have hrR : r < R := lt_of_le_of_lt (by linarith : r ≤ 2 * r) hwindow
  have hbc : IsCompact B := hcompactx.of_isClosed_subset
    (Geometry.Metric.isClosed_riemannianClosedBallOf g x r)
    (riemannianClosedBallOf_mono g x hrR.le)
  have hqx (q : M) (hq : q ∈ B) : (riemannianEDistOf g x q).toReal ≤ r :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq).trans_eq (ENNReal.toReal_ofReal hr)
  have ho (z : M) : IsOpen (riemannianBallOf g z R) :=
    isOpen_lt (continuous_riemannianEDist g z) continuous_const
  have hO : IsOpen O := (ho x).inter (ho y)
  have hBU : B ⊆ O := by
    intro q hq
    have hdist : (riemannianEDistOf g y q).toReal ≤ 2 * r := by
      have h := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨riemannianEDistOf_ne_top g y x, riemannianEDistOf_ne_top g x q⟩)
        (riemannianEDistOf_triangle g y x q)
      rw [ENNReal.toReal_add (riemannianEDistOf_ne_top g y x)
        (riemannianEDistOf_ne_top g x q), riemannianEDistOf_comm g y x] at h
      linarith [hqx q hq]
    constructor
    · apply (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g x q)
        ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal hR.le]
      exact (hqx q hq).trans_lt hrR
    · apply (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g y q)
        ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal hR.le]
      exact hdist.trans_lt hwindow
  have hs : K ^ 2 * R ^ 2 < (Real.pi / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hfx := contMDiffOn_squaredDistance_of_isCompact_closedBall g x hR hcompactx
    hs ((injOn_framedExpMap_iff g x R).mp hinjx) hsecx
  have hfy := contMDiffOn_squaredDistance_of_isCompact_closedBall g y hR hcompacty
    hs ((injOn_framedExpMap_iff g y R).mp hinjy) hsecy
  have hYx : ContMDiffOn I I.tangent ∞ (fun q => (⟨q, Yx q⟩ : TangentBundle I M)) O := by
    intro q hq
    exact (gradientFun_contMDiffAt g ((hfx q hq.1).contMDiffAt
      ((ho x).mem_nhds hq.1))).contMDiffWithinAt
  have hYy : ContMDiffOn I I.tangent ∞ (fun q => (⟨q, Yy q⟩ : TangentBundle I M)) O := by
    intro q hq
    exact (gradientFun_contMDiffAt g ((hfy q hq.2).contMDiffAt
      ((ho y).mem_nhds hq.2))).contMDiffWithinAt
  obtain ⟨hD, herror⟩ := framed_inverse_direction_squaredDistance_comparison
    g x y hR hcompactx hcompacty hsmall hinjy hsecx hsecy Φ hsrc htgt hΦ hwindow hxy
  have hZ : ContMDiffOn I I.tangent ∞ (fun q => (⟨q, Z q⟩ : TangentBundle I M)) O :=
    (hYx.sub_section hYy).sub_section (hD.mono inter_subset_left)
  exact ⟨hbc, hBU, hZ, fun q hq => herror q (hqx q hq)⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
