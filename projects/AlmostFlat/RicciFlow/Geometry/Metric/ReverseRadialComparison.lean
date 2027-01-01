/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.AlongCurve.Congruence
import RicciFlow.Geometry.Connection.AlongCurve.LocalIsometry
import RicciFlow.Geometry.Connection.AlongCurve.Reparametrization
import RicciFlow.Geometry.Metric.ProjectedFrame

/-! # Exact comparison along a reverse radial lift

The differential of a local isometry projects actual parallel transport.
Uniqueness on the closed interval identifies its endpoint with the reverse
radial frame. The global extensions of the two base curves need not agree
outside that interval.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Exact endpoint comparison for actual Levi-Civita transport along a lift of
a reverse radial path. The initial equality and final equality are identities
of actual tangent vectors, not homotopy-class representatives. -/
theorem parallel_transport_endpoint_eq_of_reverse_radial_lift
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (g : SmoothRiemannianMetric I M)
    {F : E → M} (hF : ContMDiff 𝓘(ℝ, E) I ∞ F) {R : ℝ}
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ F (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = g.inner (F x) (mfderiv 𝓘(ℝ, E) I F x v)
        (mfderiv 𝓘(ℝ, E) I F x w))
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    {η : ℝ → E} (hη : ContDiff ℝ ∞ η)
    (hηball : MapsTo η (Icc (0 : ℝ) 1) (Metric.ball (0 : E) R))
    {z : E} (hz : z ∈ Metric.ball (0 : E) R)
    (hlift : EqOn (F ∘ η) (fun t : ℝ => F ((1 - t) • z)) (Icc (0 : ℝ) 1))
    (T : ∀ t, TangentSpace 𝓘(ℝ, E) (η 0) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (η t))
    (hT0 : ∀ v, T 0 v = v)
    (hTc : ∀ v, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
      (fun t => (⟨η t, T t v⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hTp : ∀ v t, (LeviCivita G).derivAlongWithin η (fun s => T s v) univ t = 0)
    (v w : E)
    (hinit : (show E from mfderiv 𝓘(ℝ, E) I F (η 0) (e (η 0) w)) =
      mfderiv 𝓘(ℝ, E) I F z (e z v)) :
    (show E from mfderiv 𝓘(ℝ, E) I F (η 1) (T 1 (e (η 0) w))) =
      mfderiv 𝓘(ℝ, E) I F 0 (e 0 v) := by
  let δ : ℝ → E := fun t => (1 - t) • z
  have hδ : ContDiff ℝ ∞ δ := by dsimp only [δ]; fun_prop
  have hδball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : δ t ∈ Metric.ball (0 : E) R := by
    simp only [δ, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    calc
      (1 - t) * ‖z‖ ≤ ‖z‖ := by nlinarith [mul_nonneg ht.1 (norm_nonneg z)]
      _ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hWsource : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
      (fun t => (⟨δ t, e (δ t) v⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    (he v).comp hδ.contMDiff
  have hWsourcep (t : ℝ) :
      (LeviCivita G).derivAlongWithin δ (fun s => e (δ s) v) univ t = 0 := by
    have hline : ContDiff ℝ ∞ (fun s : ℝ => s • z) := by fun_prop
    have hreverse : DifferentiableAt ℝ (fun s : ℝ => 1 - s) t := by fun_prop
    have hh := (LeviCivita G).derivAlongWithin_univ_comp
      (((he v).comp hline.contMDiff).mdifferentiable (by simp) (1 - t)) hreverse
    change (LeviCivita G).derivAlongWithin δ (fun s => e (δ s) v) univ t = _ at hh
    rw [hh, hrad, smul_zero]
  let Z : ∀ t, TangentSpace I ((F ∘ η) t) :=
    fun t => mfderiv 𝓘(ℝ, E) I F (η t) (T t (e (η 0) w))
  let W : ∀ t, TangentSpace I ((F ∘ δ) t) :=
    fun t => mfderiv 𝓘(ℝ, E) I F (δ t) (e (δ t) v)
  have hZc : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨(F ∘ η) t, Z t⟩ : TangentBundle I M)) :=
    (hF.contMDiff_tangentMap (by simp)).comp (hTc (e (η 0) w))
  have hWc : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (⟨(F ∘ δ) t, W t⟩ : TangentBundle I M)) :=
    (hF.contMDiff_tangentMap (by simp)).comp hWsource
  have hZp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (LeviCivita g).derivAlongWithin (F ∘ η) Z (Icc (0 : ℝ) 1) t = 0 := by
    apply (LeviCivita g).derivAlongWithin_eq_zero_mono
      (hZc.mdifferentiable (by simp) t).mdifferentiableWithinAt (subset_univ _)
    exact derivAlongWithin_leviCivita_map_eq_zero_of_local_isometry G g
      Metric.isOpen_ball hloc hmetric (hηball ht) hη.contMDiff.contMDiffAt
      ((hTc (e (η 0) w)).of_le (by simp)).contMDiffAt (hTp _ t)
  have hWp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (LeviCivita g).derivAlongWithin (F ∘ δ) W (Icc (0 : ℝ) 1) t = 0 := by
    apply (LeviCivita g).derivAlongWithin_eq_zero_mono
      (hWc.mdifferentiable (by simp) t).mdifferentiableWithinAt (subset_univ _)
    exact derivAlongWithin_leviCivita_map_eq_zero_of_local_isometry G g
      Metric.isOpen_ball hloc hmetric (hδball t ht) hδ.contMDiff.contMDiffAt
      (hWsource.of_le (by simp)).contMDiffAt (hWsourcep t)
  have hZW := (LeviCivita g).parallel_section_eq_on_interval_of_eqOn_curve
    inferInstance ordConnected_Icc (left_mem_Icc.mpr zero_le_one) hlift
    ((hF.comp hη.contMDiff).of_le (by simp)).contMDiffOn
    (hZc.mdifferentiable (by simp)).mdifferentiableOn
    (hWc.mdifferentiable (by simp)).mdifferentiableOn hZp hWp
    (show (show E from Z 0) = W 0 by
      change (mfderiv 𝓘(ℝ, E) I F (η 0) : E →L[ℝ] E) (T 0 (e (η 0) w)) =
        (mfderiv 𝓘(ℝ, E) I F ((1 - (0 : ℝ)) • z) : E →L[ℝ] E)
          ((e ((1 - (0 : ℝ)) • z) : E ≃L[ℝ] E) v)
      rw [hT0]
      exact hinit.trans (congrArg
        (fun x : E => (show E from mfderiv 𝓘(ℝ, E) I F x (e x v)))
        (by simp : z = (1 - (0 : ℝ)) • z)))
    1 (right_mem_Icc.mpr zero_le_one)
  change (mfderiv 𝓘(ℝ, E) I F (η 1) : E →L[ℝ] E) (T 1 (e (η 0) w)) =
    (mfderiv 𝓘(ℝ, E) I F ((1 - (1 : ℝ)) • z) : E →L[ℝ] E)
      ((e ((1 - (1 : ℝ)) • z) : E ≃L[ℝ] E) v) at hZW
  exact hZW.trans (congrArg
    (fun x : E => (show E from mfderiv 𝓘(ℝ, E) I F x (e x v)))
    (by simp : (1 - (1 : ℝ)) • z = 0))

/-- The exact frame-coordinate factorization behind the broken-loop comparison.
The middle factor is actual transport written in the radial frame. -/
theorem reverse_radial_lift_frame_factorization
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (g : SmoothRiemannianMetric I M)
    {F : E → M} (hF : ContMDiff 𝓘(ℝ, E) I ∞ F) {R : ℝ}
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ F (Metric.ball (0 : E) R))
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = g.inner (F x) (mfderiv 𝓘(ℝ, E) I F x v)
        (mfderiv 𝓘(ℝ, E) I F x w))
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    {η : ℝ → E} (hη : ContDiff ℝ ∞ η)
    (hηball : MapsTo η (Icc (0 : ℝ) 1) (Metric.ball (0 : E) R))
    {z : E} (hz : z ∈ Metric.ball (0 : E) R)
    (hlift : EqOn (F ∘ η) (fun t : ℝ => F ((1 - t) • z)) (Icc (0 : ℝ) 1))
    (T : ∀ t, TangentSpace 𝓘(ℝ, E) (η 0) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (η t))
    (hT0 : ∀ v, T 0 v = v)
    (hTc : ∀ v, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E)).tangent ∞
      (fun t => (⟨η t, T t v⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (hTp : ∀ v t, (LeviCivita G).derivAlongWithin η (fun s => T s v) univ t = 0)
    (hzero : (0 : E) ∈ Metric.ball (0 : E) R) :
    let V := fun x (hx : x ∈ Metric.ball (0 : E) R) => projectedFrame (hloc ⟨x, hx⟩) (e x)
    let U := ((e (η 0)).trans (T 1)).trans (e (η 1)).symm
    ∀ w : E,
      (V z hz).symm (tangentSpaceCast I (F (η 0)) (F z)
        (V (η 0) (hηball (left_mem_Icc.mpr zero_le_one)) w)) =
      (V 0 hzero).symm (tangentSpaceCast I (F (η 1)) (F 0)
        (V (η 1) (hηball (right_mem_Icc.mpr zero_le_one)) (U w))) := by
  dsimp only
  let V := fun x (hx : x ∈ Metric.ball (0 : E) R) => projectedFrame (hloc ⟨x, hx⟩) (e x)
  let U := ((e (η 0)).trans (T 1)).trans (e (η 1)).symm
  intro w
  let v : E := (V z hz).symm (tangentSpaceCast I (F (η 0)) (F z)
    (V (η 0) (hηball (left_mem_Icc.mpr zero_le_one)) w))
  have hstart : (show E from mfderiv 𝓘(ℝ, E) I F (η 0) (e (η 0) w)) =
      mfderiv 𝓘(ℝ, E) I F z (e z v) := by
    have hh := (V z hz).apply_symm_apply
      (tangentSpaceCast I (F (η 0)) (F z)
        (V (η 0) (hηball (left_mem_Icc.mpr zero_le_one)) w))
    change (V z hz) v = (show E from V (η 0) (hηball (left_mem_Icc.mpr zero_le_one)) w) at hh
    simpa only [V, projectedFrame_apply] using! hh.symm
  have hend := parallel_transport_endpoint_eq_of_reverse_radial_lift G g hF hloc hmetric
    e he hrad hη hηball hz hlift T hT0 hTc hTp v w hstart
  change v = (V 0 hzero).symm (tangentSpaceCast I (F (η 1)) (F 0)
    (V (η 1) (hηball (right_mem_Icc.mpr zero_le_one)) (U w)))
  apply (V 0 hzero).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (show E from mfderiv 𝓘(ℝ, E) I F 0 (e 0 v)) =
    mfderiv 𝓘(ℝ, E) I F (η 1) (e (η 1) (U w))
  simpa only [U, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply] using hend.symm

end DifferentialGeometry.Geometry.Connection
