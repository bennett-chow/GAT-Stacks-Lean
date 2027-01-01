/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RotationPullback

/-! # The pulled-back one-form dual to a rotation field in rescaled Euclidean coordinates -/

noncomputable section
open Manifold Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2
local notation "Vec" => Cₛ^∞⟮I₄; Cart, (TangentSpace I₄ : M → Type _)⟯

set_option backward.isDefEq.respectTransparency false in
/-- Naturality for a second tensor of any rank agreeing with its pullback near the tested point. -/
theorem PullbackGerm.normSq_iterCov_germ {Φ : PartialDiffeomorph I₄ I₄ Cart M ∞}
    {H : Two} {K : Set Cart} (P : PullbackGerm Φ g H K) {x : Cart} (hx : x ∈ P.region)
    {r : ℕ} (A : Tensor0SField (I := I₄) (M := Cart) ∞ r)
    (B : Tensor0SField (I := I₄) (M := M) ∞ r)
    (he : ∀ᶠ z in 𝓝 x, ∀ v : Fin r → Cart, A z v = B (Φ z) (fun j => mfderiv I₄ I₄ Φ z (v j)))
    (k : ℕ) :
    normSq0S P.metric x (r+k) (iterCov P.metric r A k x) =
      normSq0S g (Φ x) (r+k) (iterCov g r B k (Φ x)) := by
  obtain ⟨S,hS,ho,hxS⟩ := mem_nhds_iff.mp (he.and (P.region.isOpen.mem_nhds hx))
  let U : Opens Cart := ⟨S,ho⟩
  have hU : (U : Set Cart) ⊆ Φ.source := fun z hz => P.inside (hS hz).2
  let V : Opens M := ⟨Φ '' (U : Set Cart),image_opens_isOpen Φ hU⟩
  let ψ : U ≃ₘ⟮I₄,I₄⟯ V := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hU
  have hd (y : U) (v : Cart) : mfderiv I₄ I₄ ψ y v = mfderiv I₄ I₄ Φ (y : Cart) v :=
    DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hU y v
  apply Tensor.normSq0S_iterCov_of_metric_isometry_on_opens P.metric g U V ψ _ A B _ k
    (⟨x,hxS⟩ : U)
  · intro y v w
    rw [hd,hd]
    exact P.metric_eq y (hS y.property).2 v w
  · intro y v
    simp_rw [hd]
    exact (hS y.property).1 v

/-- A constant linear infinitesimal rotation as a smooth Euclidean tangent section. -/
def linearRotationSection (A : Cart →L[ℝ] Cart) :
    Cₛ^∞⟮I₄; Cart, (TangentSpace I₄ : Cart → Type _)⟯ :=
  ⟨fun x => A x,contMDiff_vectorSpace_iff_contDiff.mpr A.contDiff⟩

omit [T3Space M] in
/-- Differentiating the actual pullback chart takes the linear rotation to the lifted rotation. -/
theorem normalMovingChart_push_rotation (C : NormalEndChart g f) (A : Cart →L[ℝ] Cart)
    (ha : ∀ z, ⟪z, A z⟫_ℝ = 0) (U : Vec)
    (hU : ∀ y : Cart, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y)
    {R t : ℝ} (hr : 0 < R) {y : Cart} (hy : y ≠ 0)
    (hs : C.start + 2 < movingHeight R t (Real.log ‖y‖)) :
    let Φ := normalMovingChart C R t hr
    mfderiv I₄ I₄ Φ y (A y) = U (Φ y) := by
  let F := logPolarMap R t
  have h₀ : C.start < movingHeight R t (Real.log ‖y‖) := by linarith
  have hx : F y ∈ C.chart.source := (mem_normalMovingChart C hr hy h₀).2
  have hnorm : ‖F y‖ = movingHeight R t (Real.log ‖y‖) := by
    have hn : ‖radialDirection y‖ = 1 := NormalEndChart.norm_radialDirection (norm_pos_iff.mpr hy)
    rw [show F y = _ from logPolarMap_eq ..,norm_smul,Real.norm_of_nonneg
      (C.start_pos.trans h₀).le,hn,mul_one]
  have hcs := C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hx)
  have hd := (hcs.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    ((logPolarMap_contDiffAt R t hy).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt_model
  change mfderiv I₄ I₄ (C.chart ∘ F) y (A y) = U (C.chart (F y))
  rw [hd.mfderiv]
  change mfderiv I₄ I₄ C.chart (F y) (fderiv ℝ F y (A y)) = _
  rw [NormalEndChart.logPolarMap_rotation R t A ha hy,← hU _ (hnorm ▸ hs.le),C.chartField_push U hx]

/-- Parabolic invariance of the squared norm of the derivative of the metric dual of a vector. -/
theorem rotation_covector_scaled_norm (C : NormalEndChart g f) (A : Cart →L[ℝ] Cart)
    (ha : ∀ z, ⟪z, A z⟫_ℝ = 0) (U : Vec)
    (hU : ∀ y : Cart, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y)
    {R t : ℝ} (hr : 0 < R) {H : Two} {K : Set Cart}
    (P : PullbackGerm (normalMovingChart C R t hr) (scaleMetric R⁻¹ (inv_pos.mpr hr) g) H K)
    {y : Cart} (hy : y ∈ P.region) (hy₀ : y ≠ 0)
    (hs : C.start + 2 < movingHeight R t (Real.log ‖y‖)) :
    let Φ := normalMovingChart C R t hr
    let α := metricDualOneForm P.metric (linearRotationSection A)
    let β := metricDualOneForm g U
    normSq0S P.metric y 2 (metricNabla0S P.metric α y) =
      normSq0S g (Φ y) 2 (metricNabla0S g β (Φ y)) := by
  let Φ := normalMovingChart C R t hr
  let α := metricDualOneForm P.metric (linearRotationSection A)
  let β := metricDualOneForm g U
  have hcont : ContinuousAt (fun u : Cart => movingHeight R t (Real.log ‖u‖)) y :=
    continuousAt_const.add (continuousAt_const.mul
      ((Real.continuousAt_log (norm_ne_zero_iff.mpr hy₀)).comp continuous_norm.continuousAt))
  have he : ∀ᶠ z in 𝓝 y, ∀ v : Fin 1 → Cart, α z v =
      (R⁻¹ • β) (Φ z) (fun j => mfderiv I₄ I₄ Φ z (v j)) := by
    filter_upwards [P.region.isOpen.mem_nhds hy,isOpen_ne.mem_nhds hy₀,
      hcont.tendsto.eventually (lt_mem_nhds hs)] with z hz hz₀ hL v
    have htuple : v = fun _ => v 0 := funext fun j => congrArg v (Subsingleton.elim j 0)
    rw [htuple]
    change metricDualOneForm P.metric (linearRotationSection A) z (fun _ => v 0) =
      R⁻¹ * metricDualOneForm g U (Φ z) (fun _ => mfderiv I₄ I₄ Φ z (v 0))
    erw [metricDualOneForm_apply P.metric (linearRotationSection A) z (v 0),
      metricDualOneForm_apply g U (Φ z),P.metric_eq z hz,scaleMetric_inner]
    exact congrArg (fun a => R⁻¹*g.inner (Φ z) a (mfderiv I₄ I₄ Φ z (v 0)))
      (normalMovingChart_push_rotation C A ha U hU hr hz₀ hL)
  have h := P.normSq_iterCov_germ hy α (R⁻¹ • β) he 1
  rw [Tensor.iterCov_scaleMetric,Tensor.iterCov_smul,normSq0S_scale] at h
  change _ = ((R⁻¹)⁻¹)^2 * normSq0S g (Φ y) 2 (R⁻¹ • metricNabla0S g β (Φ y)) at h
  rw [Tensor0SBundle.normSq0S_smul] at h
  simp only [inv_inv,inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'),one_mul] at h
  change normSq0S P.metric y 2 (metricNabla0S P.metric α y) =
    normSq0S g (Φ y) 2 (metricNabla0S g β (Φ y))
  exact h

end BryantLaw
