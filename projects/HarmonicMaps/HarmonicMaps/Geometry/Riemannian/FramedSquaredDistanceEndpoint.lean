/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.FramedExponentialRadial
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInjectivity
import HarmonicMaps.Geometry.Riemannian.LocalExponentialReversal

/-! # Actual negative-gradient exponential endpoints on a normal window

Local reversal identifies the negative squared-distance gradient with the
original inverse exponential, without a global minimizing-vector choice.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential VolumeComparison DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On the actual normal ball, the gradient has the actual distance as its
metric length and its negative exponentiates back to the center. -/
theorem squaredDistance_gradient_endpoint_of_framedExpMap
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ} (hR : 0 < R)
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    {q : M} (hq : q ∈ riemannianBallOf g p R) :
    let Y := gradFun g (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) q
    Real.sqrt (g.inner q Y Y) = (riemannianEDistOf g p q).toReal ∧
      -Y ∈ expDomain g q ∧ expMap g q (-Y) = p := by
  obtain ⟨Φ, hsrc, htgt, hΦ, hnorm⟩ :=
    exists_framedExpMap_partialDiffeomorph_on_ball g p hR hinj hloc
  have hqΦ : q ∈ Φ.target := htgt.symm ▸ hq
  let z : E := Φ.symm q
  have hz : z ∈ Metric.ball (0 : E) R := hsrc ▸ Φ.map_target hqΦ
  have hF : framedExpMap g p z = q := by rw [← hΦ]; exact Φ.right_inv hqΦ
  let v : TangentSpace I p := normalFrame g p z
  have hdom : v ∈ expDomain g p := exp_dom_of_inj g p hinj hz
  let Y : TangentSpace I q :=
    gradFun g (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) q
  have hgrad : (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z z : E) = Y := by
    have h := mfderiv_framedExpMap_radial_eq_gradient_squaredDistance g p hR hinj hloc hz
    rw [hF] at h
    exact h
  have hnormY : Real.sqrt (g.inner q Y Y) = (riemannianEDistOf g p q).toReal := by
    have hgauss := gauss_lemma_framedExpMap g p z hdom
    change g.inner (framedExpMap g p z)
      (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z z)
      (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z z) = inner ℝ z z at hgauss
    rw [hgrad, hF] at hgauss
    rw [hgauss, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    exact (hnorm q hq).1
  let Z := velocityLift (I := I) (radialCurve (I := I) g p (v : E)) 1
  have hbase : Z.proj = q := by
    change radialCurve (I := I) g p (v : E) 1 = q
    exact (radialCurve_one g p (show E from v)).trans hF
  have hterminal : (Z.snd : E) = Y := by
    have hone : (1 : ℝ) • (show E from v) = (show E from v) := one_smul ℝ _
    have hr := mfderiv_expMap_smul g p (show E from v) 1 (by
      change ((1 : ℝ) • (show E from v)) ∈ (show Set E from expDomain g p)
      rw [hone]
      exact hdom)
    have hf := DFunLike.congr_fun (mfderiv_framedExpMap g p hdom) z
    have hd : (Z.snd : E) = mfderiv 𝓘(ℝ, E) I
        (fun b : E => expMap g p (show TangentSpace I p from b))
        (show E from v) (show E from v) := by
      let A : E → E := fun w => mfderiv 𝓘(ℝ, E) I
        (fun b : E => expMap g p (show TangentSpace I p from b)) w (show E from v)
      have hrE : (Z.snd : E) = A ((1 : ℝ) • (show E from v)) := hr
      rw [hone] at hrE
      exact hrE
    exact hd.trans (hf.symm.trans hgrad)
  have hb := expMap_neg_radial_terminal_velocity g p hdom
  change -Z.snd ∈ expDomain g Z.proj ∧ expMap g Z.proj (-Z.snd) = p at hb
  let domain : M → Set E := fun a => expDomain g a
  let ex : M → E → M := fun a w => expMap g a w
  change -(Z.snd : E) ∈ domain Z.proj ∧ ex Z.proj (-(Z.snd : E)) = p at hb
  rw [hbase, hterminal] at hb
  exact ⟨hnormY, hb⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Injectivity at the endpoint identifies the actual negative radial gradient
with any supplied short exponential vector back to the original center. -/
theorem gradient_squaredDistance_eq_neg_of_framedExpMap_eq
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ} (hR : 0 < R)
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    {q : M} (hq : q ∈ riemannianBallOf g p R)
    (hinjq : InjOn (expMap g q) {w : TangentSpace I q | Real.sqrt (g.inner q w w) < R})
    (u : TangentSpace I q) (hu : Real.sqrt (g.inner q u u) < R) (hup : expMap g q u = p) :
    gradFun g (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) q = -u := by
  let Y := gradFun g (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) q
  obtain ⟨hlen, _, hback⟩ := squaredDistance_gradient_endpoint_of_framedExpMap
    g p hR hinj hloc hq
  have hneg : -Y = u := by
    apply hinjq _ hu (hback.trans hup.symm)
    change Real.sqrt (g.inner q (-Y) (-Y)) < R
    simp only [map_neg, neg_apply, neg_neg]
    rw [hlen]
    exact ENNReal.toReal_lt_of_lt_ofReal hq
  simpa only [neg_neg] using congrArg Neg.neg hneg

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
