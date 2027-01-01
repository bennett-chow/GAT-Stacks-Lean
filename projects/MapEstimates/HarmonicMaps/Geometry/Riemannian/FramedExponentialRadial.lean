/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Framed
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph


/-! # Actual radial gradients on an injective exponential window

The inverse-radius identity and Gauss lemma identify the radial differential
with the gradient of half squared distance, including the center. No source
completeness or connectedness is needed.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Half squared distance is smooth on the entire actual injective normal
window, including its center and without a global metric completeness assumption. -/
theorem contMDiffOn_squaredDistance_of_framedExpMap
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ} (hR : 0 < R)
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p R) := by
  obtain ⟨Φ, _, htgt, _, hnorm⟩ :=
    exists_framedExpMap_partialDiffeomorph_on_ball g p hR hinj hloc
  have hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z : E => (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contMDiff
  intro q hq
  have hqΦ : q ∈ Φ.target := htgt.symm ▸ hq
  have hgerm : (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g p a).toReal ^ 2) =ᶠ[𝓝 q]
      (fun a => (1 / 2 : ℝ) * ‖Φ.symm a‖ ^ 2) := by
    filter_upwards [Φ.open_target.mem_nhds hqΦ] with a ha
    rw [(hnorm a (htgt ▸ ha)).1]
  exact ((hP.contMDiffAt.comp q ((Φ.contMDiffOn_invFun q hqΦ).contMDiffAt
    (Φ.open_target.mem_nhds hqΦ))).congr_of_eventuallyEq hgerm).contMDiffWithinAt

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual exponential radial differential is the actual half-distance
squared gradient throughout the full injective normal window, including zero. -/
theorem mfderiv_framedExpMap_radial_eq_gradient_squaredDistance
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ} (hR : 0 < R)
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R))
    {z : E} (hz : z ∈ Metric.ball (0 : E) R) :
    mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z z =
      gradFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
        (framedExpMap g p z) := by
  obtain ⟨Φ, hsrc, htgt, hΦ, hnorm⟩ :=
    exists_framedExpMap_partialDiffeomorph_on_ball g p hR hinj hloc
  have hzΦ : z ∈ Φ.source := hsrc.symm ▸ hz
  have hqΦ : Φ z ∈ Φ.target := Φ.map_source hzΦ
  let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
  let P := fun w : E => (1 / 2 : ℝ) * ‖w‖ ^ 2
  have hP : HasFDerivAt P (innerSL ℝ z) z := by
    convert (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    norm_num [P, smul_smul]
    ext w
    simp only [smul_apply, smul_eq_mul]
    ring
  have hfm : MDifferentiableAt I 𝓘(ℝ, ℝ) f (Φ z) :=
    (((contMDiffOn_squaredDistance_of_framedExpMap g p hR hinj hloc)
      (Φ z) (htgt ▸ hqΦ)).contMDiffAt
        ((htgt ▸ Φ.open_target).mem_nhds (htgt ▸ hqΦ))).mdifferentiableAt (by simp)
  have heq : f ∘ Φ =ᶠ[𝓝 z] P := by
    filter_upwards [Φ.open_source.mem_nhds hzΦ] with w hw
    dsimp only [Function.comp_def, f, P]
    rw [← (hnorm (Φ w) (htgt ▸ Φ.map_source hw)).1]
    exact congrArg (fun a : E => (1 / 2 : ℝ) * ‖a‖ ^ 2) (Φ.left_inv hw)
  have hresult : mfderiv 𝓘(ℝ, E) I Φ z z = gradFun g f (Φ z) := by
    apply DifferentialGeometry.Geometry.Connection.gradFun_unique
    intro v
    obtain ⟨a, ha⟩ := ((Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hzΦ).mfderivToContinuousLinearEquiv
      (by simp)).surjective v
    change mfderiv 𝓘(ℝ, E) I Φ z a = v at ha
    rw [← ha]
    have hchain : mfderiv I 𝓘(ℝ, ℝ) f (Φ z) (mfderiv 𝓘(ℝ, E) I Φ z a) =
        inner ℝ z a := by
      rw [← ContinuousLinearMap.comp_apply,
        ← mfderiv_comp z hfm (Φ.mdifferentiableAt (by simp) hzΦ),
        heq.mfderiv_eq, hP.hasMFDerivAt.mfderiv]
      rfl
    rw [hchain]
    change g.inner (Φ.toFun z) (mfderiv 𝓘(ℝ, E) I Φ.toFun z z)
      (mfderiv 𝓘(ℝ, E) I Φ.toFun z a) = _
    rw [hΦ]
    exact gauss_lemma_framedExpMap g p a (exp_dom_of_inj g p hinj hz)
  change mfderiv 𝓘(ℝ, E) I Φ.toFun z z = gradFun g f (Φ.toFun z) at hresult
  rw [hΦ] at hresult
  exact hresult

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
