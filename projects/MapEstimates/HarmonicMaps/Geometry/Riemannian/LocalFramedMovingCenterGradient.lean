/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.NormalExponentialCurvature
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInjectivity
import DifferentialGeometry.Topology.VectorField.Transport
import DifferentialGeometry.Topology.VectorField.Pushforward
import HarmonicMaps.Geometry.Riemannian.LocalMovingCenterExponentialDirection

/-! # Smooth moving-center exponential directions

A single actual normal inverse fixes the logarithm of the second center and
transports that constant vector smoothly across the original metric ball.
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
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The single pushed constant direction is smooth on the entire normal ball
and satisfies the actual moving-center error at every smaller endpoint. -/
theorem framed_inverse_direction_squaredDistance_comparison_of_finite_edist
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
    {r : ℝ} (hwindow : 2 * r < R) (hxyfin : riemannianEDistOf g x y ≠ ⊤)
    (hxy : (riemannianEDistOf g x y).toReal ≤ r) :
    let D := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => Φ.symm y)
    ContMDiffOn I I.tangent ∞ (fun q => (⟨q, D q⟩ : TangentBundle I M))
      (riemannianBallOf g x R) ∧
    ∀ q, riemannianEDistOf g x q ≠ ⊤ → (riemannianEDistOf g x q).toReal ≤ r →
      let Yx := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) q
      let Yy := gradFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2) q
      let Z := Yx - Yy - D q
      Real.sqrt (g.inner q Z Z) ≤ (46 / 15 : ℝ) * K ^ 2 * r ^ 3 := by
  dsimp only
  have hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R) := by
    rw [← hsrc, ← hΦ]
    exact Φ.injOn
  let a : E := Φ.symm y
  let D := _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ.symm (fun _ => a)
  have hconst : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun z : E => (⟨z, a⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : E => a)).mpr contDiff_const
  have hD := DifferentialGeometry.VectorField.contMDiffOn_mpullback_partialDiffeomorph
    Φ.symm (m := ∞) (by simp) hconst.contMDiffOn
  have hsource : Φ.symm.source = riemannianBallOf g x R := htgt
  rw [hsource] at hD
  refine ⟨hD, ?_⟩
  intro q hxqfin hxq
  have hr : 0 ≤ r := ENNReal.toReal_nonneg.trans hxy
  have hrR : r < R := lt_of_le_of_lt (by linarith : r ≤ 2 * r) hwindow
  have hmem (z : M) (hfin : riemannianEDistOf g x z ≠ ⊤)
      (hz : (riemannianEDistOf g x z).toReal ≤ r) : z ∈ Φ.target := by
    rw [htgt]
    apply (ENNReal.toReal_lt_toReal hfin
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hR.le]
    exact hz.trans_lt hrR
  have hyΦ := hmem y hxyfin hxy
  have hqΦ := hmem q hxqfin hxq
  have hal : Real.sqrt (g.inner x (normalFrame g x a) (normalFrame g x a)) < R := by
    rw [normalFrame_sqrt]
    simpa only [a, hsrc, Metric.mem_ball, dist_zero_right] using! Φ.map_target hyΦ
  have hzl : Real.sqrt (g.inner x (normalFrame g x (Φ.symm q))
      (normalFrame g x (Φ.symm q))) < R := by
    rw [normalFrame_sqrt]
    simpa only [hsrc, Metric.mem_ball, dist_zero_right] using! Φ.map_target hqΦ
  have hay : expMap g x (normalFrame g x a) = y := by
    change framedExpMap g x a = y
    rw [← hΦ]
    exact Φ.right_inv hyΦ
  have hzq : expMap g x (normalFrame g x (Φ.symm q)) = q := by
    change framedExpMap g x (Φ.symm q) = q
    rw [← hΦ]
    exact Φ.right_inv hqΦ
  have hix := (injOn_framedExpMap_iff g x R).mp hinjx
  obtain ⟨u, v, _, huy, hulen, _, hvq, hvlen, hb⟩ :=
    exists_squaredDistance_grad_sub_exp_direction_le_of_framed_normal_balls
      g x y hR hcompactx hcompacty hsmall hinjx hinjy hsecx hsecy q hwindow hxyfin hxqfin hxy hxq
  have hueq : u = (show TangentSpace I x from normalFrame g x a) :=
    hix (hulen.trans_lt (hxy.trans_lt hrR)) hal (huy.trans hay.symm)
  have hveq : v = (show TangentSpace I x from normalFrame g x (Φ.symm q)) :=
    hix (hvlen.trans_lt (hxq.trans_lt hrR)) hzl (hvq.trans hzq.symm)
  have hdom : normalFrame g x (Φ.symm q) ∈ expDomain g x :=
    exp_dom_of_inj g x hinjx (hsrc ▸ Φ.map_target hqΦ)
  have hd := DifferentialGeometry.VectorField.mpullback_symm_partialDiffeomorph_apply
    Φ (by simp) (fun _ => a) (Φ.map_target hqΦ)
  have hd' : (D q : E) = mfderiv 𝓘(ℝ, E) I (framedExpMap g x) (Φ.symm q) a := by
    change (D (Φ (Φ.symm q)) : E) = mfderiv 𝓘(ℝ, E) I Φ (Φ.symm q) a at hd
    erw [Φ.right_inv hqΦ] at hd
    exact hd.trans (congrArg (fun f : E → M =>
      (mfderiv 𝓘(ℝ, E) I f (Φ.symm q) a : E)) hΦ)
  let F : E → E → E := fun z w => mfderiv 𝓘(ℝ, E) I
    (fun z : E => expMap g x (show TangentSpace I x from z)) z w
  have hder : (mfderiv 𝓘(ℝ, E) I (framedExpMap g x) (Φ.symm q) a : E) =
      F (normalFrame g x (Φ.symm q)) (normalFrame g x a) := by
    simpa only [ContinuousLinearMap.comp_apply, F] using!
      DFunLike.congr_fun (mfderiv_framedExpMap g x hdom) a
  have heval : (D q : E) = F (v : E) (u : E) :=
    (hd'.trans hder).trans (congrArg₂ F (show (normalFrame g x (Φ.symm q) : E) = v
      from hveq.symm) (show (normalFrame g x a : E) = u from hueq.symm))
  let Yx : M → E := fun q => gradFun g
    (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g x z).toReal ^ 2) q
  let Yy : M → E := fun q => gradFun g
    (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g y z).toReal ^ 2) q
  have hb' : Real.sqrt (g.inner q (Yx q - Yy q - F (v : E) (u : E))
      (Yx q - Yy q - F (v : E) (u : E))) ≤ (46 / 15 : ℝ) * K ^ 2 * r ^ 3 := hb
  rw [← heval] at hb'
  exact hb'

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
