/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
/-
The reservation applies only to original additions. Adapted DifferentialGeometry
material at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342 remains under
Apache License 2.0. See LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt. No upstream source is relicensed.
-/
/-
The parallel-frame assembly below adapts project and DifferentialGeometry
material at revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342. Upstream material
remains under Apache License 2.0; see LICENSES/DifferentialGeometry-NOTICE.txt.
-/
import DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame.IndexForm
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Analysis.ODE.IndexForm.Positivity
import HarmonicMaps.Analysis.ODE.JacobiEndpointBounds
import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.EndpointPositivity
import HarmonicMaps.Geometry.Riemannian.SectionalJacobiBounds
import DifferentialGeometry.Analysis.FiniteDimensional.QuadraticNormBound

/-!
# Quantitative bounds for actual geometric Jacobi fields

One private parallel-frame conversion supplies the endpoint pairing and
whole-field interpolation estimates. The full frame includes every tangent
vector, and the zero-dimensional case is retained. The original upstream
positivity endpoint remains imported unchanged. No comparison field or desired
norm inequality is an input to the interpolation theorem.

Adapted sources are DifferentialGeometry Jacobi/EndpointPositivity and
Variation/PerpendicularFrame/IndexForm at the recorded pinned revision. The
single private coefficient conversion is shared by the geometric bounds below.
-/

section
section
open Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem coeff_jacobi_ode
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t))
    (Y : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t)
    (hFdiff : ∀ i, DifferentiableAt ℝ (chartRepAt (I := I) γ (F i) t) t)
    (hYdiff : DifferentiableAt ℝ (chartRepAt (I := I) γ Y t) t)
    (hDYdiff : DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun s => covDerivAlong (I := I) g γ Y s) t) t)
    (hFpar : ∀ i, covDerivAlong (I := I) g γ (F i) t = 0)
    (hY : IsJacobiAt (I := I) g γ Y t)
    (hcard : Fintype.card ι = Module.finrank ℝ (TangentSpace I (γ t)))
    (hON : ∀ i j, g.inner (γ t) (F i t) (F j t) = if i = j then 1 else 0) :
    HasDerivAt (perpCoeff (I := I) g F Y)
      (perpCoeff (I := I) g F (fun s => covDerivAlong (I := I) g γ Y s) t) t ∧
    HasDerivAt (perpCoeff (I := I) g F (fun s => covDerivAlong (I := I) g γ Y s))
      (-(perpCurvOp (I := I) g γ F t) (perpCoeff (I := I) g F Y t)) t := by
  let L : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  constructor
  · have hpi := hasDerivAt_pi.mpr fun i =>
      parInner_deriv (I := I) le_rfl g γ (F i) Y t hγ
        (hFdiff i) hYdiff (hFpar i)
    exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
  · have hpi : HasDerivAt
        (fun s => (fun i => g.inner (γ s) (F i s)
          (covDerivAlong (I := I) g γ Y s) : ι → ℝ))
        ((EuclideanSpace.equiv ι ℝ)
          (-(perpCurvOp (I := I) g γ F t) (perpCoeff (I := I) g F Y t))) t := by
      rw [hasDerivAt_pi]
      intro i
      let : Nonempty ι := ⟨i⟩
      have hi := parInner_d2 (I := I) le_rfl g γ (F i) Y t hγ
        (hFdiff i) hDYdiff (hFpar i) hY
      have hcoeff : g.inner (γ t) (F i t)
          ((DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
            (Y t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) =
          perpCurvOp (I := I) g γ F t (perpCoeff (I := I) g F Y t) i := by
        rw [parInner_curv_expand (I := I) g γ t F Y hON hcard i, perpCurvOp_apply]
        simp only [perpCoeff_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [g.symm (γ t) (F i t)]
        exact mul_comm _ _
      rw [hcoeff] at hi
      simpa using! hi
    have h := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    simpa only [L, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using! h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [Fintype ι] [DecidableEq ι] in
/-- Quantitative endpoint pairing for an actual geometric Jacobi field on the
unit interval. Its curvature bound is along the actual field and curve; it does
not assume an endpoint inequality, minimizing property or Hessian estimate. -/
theorem jacobi_pair_at_one_lower_bound
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t : ℝ, TangentSpace I (γ t)) {U : Set ℝ}
    (hU : IsOpen U) (hseg : Icc (0 : ℝ) 1 ⊆ U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ U)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) γ J t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun s => covDerivAlong (I := I) g γ J s) t) t)
    (hJac : ∀ t ∈ Icc (0 : ℝ) 1, IsJacobiAt (I := I) g γ J t)
    (hJ0 : J 0 = 0) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ (Real.pi / 2) ^ 2)
    (hcurv : ∀ t ∈ Ioo (0 : ℝ) 1,
      g.inner (γ t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
          (J t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) (J t) ≤
        κ * g.inner (γ t) (J t) (J t)) :
    (1 - 4 * κ / Real.pi ^ 2) * g.inner (γ 1) (J 1) (J 1) ≤
      g.inner (γ 1) (covDerivAlong (I := I) g γ J 1) (J 1) := by
  classical
  cases subsingleton_or_nontrivial E with
  | inl hsub =>
      have hj : J 1 = 0 := @Subsingleton.elim E hsub (J 1) 0
      simp only [hj, map_zero, mul_zero]
      exact le_rfl
  | inr hntr =>
      let : Nontrivial E := hntr
      let : NeZero (Module.finrank ℝ E) := ⟨ne_of_gt (Module.finrank_pos (R := ℝ) (M := E))⟩
      have hrank (z : M) : Module.finrank ℝ (TangentSpace I z) = Module.finrank ℝ E :=
        (tangentSpaceModelContinuousLinearEquiv (I := I) z).toLinearEquiv.finrank_eq
      let : NeZero (Module.finrank ℝ (TangentSpace I (γ 0))) :=
        ⟨by rw [hrank]; exact NeZero.ne _⟩
      obtain ⟨basis, hbasis⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g (γ 0)
      obtain ⟨F, _, hFdiff, hFpar, hON⟩ :=
        exists_parallel_frame_on_Icc (I := I)
          g γ hγ hU zero_le_one hseg basis hbasis
      let R := perpCurvOp (I := I) g γ F
      let y := perpCoeff (I := I) g F J
      let v := perpCoeff (I := I) g F (fun s => covDerivAlong (I := I) g γ J s)
      have hγat t (ht : t ∈ Icc 0 1) : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t :=
        (hγ t (hseg ht)).contMDiffAt (hU.mem_nhds (hseg ht))
      have hode t (ht : t ∈ Icc 0 1) :
          HasDerivAt y (v t) t ∧ HasDerivAt v (-(R t) (y t)) t :=
        coeff_jacobi_ode g γ F J t ((hγat t ht).of_le (by norm_num))
          (fun i => hFdiff i t ht) (hJdiff t ht) (hDJdiff t ht)
          (fun i => hFpar i t ht) (hJac t ht) (by simp only [Fintype.card_fin, hrank]) (hON t ht)
      have hsol : DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn R 0 1 y v :=
        ⟨fun t ht => (hode t ht).1.hasDerivWithinAt,
          fun t ht => (hode t ht).2.hasDerivWithinAt⟩
      have hexp t (ht : t ∈ Icc 0 1) : (∑ i, y t i • F i t) = J t := by
        simpa only [y, perpCoeff_apply] using
          (gON_expand (I := I) g (γ t) (fun i => F i t) (hON t ht)
            (by simp only [Fintype.card_fin, hrank]) (J t)).symm
      have hinner t (ht : t ∈ Icc 0 1) :
          g.inner (γ t) (J t) (J t) = (inner ℝ (y t) (y t)) := by
        rw [← hexp t ht]
        exact perpLift_inner (I := I) g F (y t) (y t) t (hON t ht)
      have hupper t (ht : t ∈ Ioo 0 1) :
          ⟪R t (y t), y t⟫ ≤ κ * ‖y t‖ ^ 2 := by
        have h := perpCurv_inner (I := I) g γ F (y t) (y t) t
        rw [hexp t (Ioo_subset_Icc_self ht)] at h
        change ⟪R t (y t), y t⟫ = _ at h
        rw [h]
        exact (hcurv t ht).trans_eq (by
          rw [hinner t (Ioo_subset_Icc_self ht), real_inner_self_eq_norm_sq])
      have hread : g.inner (γ 1) (covDerivAlong (I := I) g γ J 1) (J 1) =
          inner ℝ (v 1) (y 1) := by
        rw [← hexp 1 (right_mem_Icc.mpr zero_le_one), map_sum, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show v 1 i = g.inner (γ 1) (F i 1)
            (covDerivAlong (I := I) g γ J 1) by simp only [v, perpCoeff_apply],
          g.symm (γ 1) (F i 1) (covDerivAlong (I := I) g γ J 1)]
        rw [map_smul]
        simp [RCLike.inner_apply]
      have hp :=
        DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn.inner_velocity_position_at_one_lower_bound
        hsol (perpCoeff_zero (I := I) g F J 0 hJ0) hκ0 hκ hupper
      have hnorm : ‖y 1‖ ^ 2 = g.inner (γ 1) (J 1) (J 1) := by
        rw [hinner 1 (right_mem_Icc.mpr zero_le_one), real_inner_self_eq_norm_sq]
      rw [hnorm, ← hread] at hp
      exact hp

end DifferentialGeometry.Geometry.Riemannian.Variation
end

end

section
noncomputable section
open Set Manifold Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

section InnerProductOn
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem g_inner_contDiffOn
    (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} {v w : ∀ t : ℝ, TangentSpace I (γ t)} {U : Set ℝ}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => TotalSpace.mk' E (E := TangentSpace I) (γ t) (v t)) U)
    (hw : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => TotalSpace.mk' E (E := TangentSpace I) (γ t) (w t)) U) :
    ContDiffOn ℝ ∞ (fun t => g.inner (γ t) (v t) (w t)) U := by
  let rb : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hinner := ContMDiffOn.inner_bundle (F := E) (B := M)
    (E := (TangentSpace I : M → Type _)) (b := γ) (v := v) (w := w) hv hw
  have hcm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t => g.inner (γ t) (v t) (w t)) U := by
    refine hinner.congr (fun t _ => ?_)
    rfl
  exact hcm.contDiffOn

end InnerProductOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem perpCurv_continuousOn
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (F : ι → ∀ t : ℝ, TangentSpace I (γ t)) {U : Set ℝ}
    (hF : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => TotalSpace.mk' E (E := TangentSpace I) (γ t) (F i t)) U) :
    ContinuousOn (perpCurvOp (I := I) g γ F) U := by
  classical
  have hunit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun t : ℝ => TotalSpace.mk' ℝ
        (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) t (1 : ℝ)) := by
    intro t
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (c := (1 : ℝ)))
  have hvel : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t : ℝ => TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) := by
    change ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (tangentMap 𝓘(ℝ, ℝ) I γ ∘ fun t : ℝ =>
        TotalSpace.mk' ℝ
          (E := (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)) t (1 : ℝ))
    exact (hγ.contMDiff_tangentMap (le_refl _)).comp hunit
  let : NormedAddCommGroup (E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E × (E →L[ℝ] E)) :=
    Prod.normedAddCommGroup
  let : NormedSpace ℝ (E × (E →L[ℝ] E)) :=
    Prod.normedSpace
  let : NormedAddCommGroup (E × (E →L[ℝ] E →L[ℝ] E)) :=
    Prod.normedAddCommGroup
  let : NormedSpace ℝ (E × (E →L[ℝ] E →L[ℝ] E)) :=
    Prod.normedSpace
  let : NormedAddCommGroup
      (E × (E →L[ℝ] E →L[ℝ] E →L[ℝ] E)) :=
    Prod.normedAddCommGroup
  let : NormedSpace ℝ
      (E × (E →L[ℝ] E →L[ℝ] E →L[ℝ] E)) :=
    Prod.normedSpace
  have hR0 :=
    (DifferentialGeometry.Geometry.Curvature.riemannOp_section_contMDiff
      (I := I) (M := M) g).comp hγ
  have hR1 (j : ι) :=
    ContMDiffOn.clm_bundle_apply
      (F₁ := E) (F₂ := E →L[ℝ] E →L[ℝ] E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M =>
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
      (b := γ)
      (ϕ := fun t =>
        DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
          (γ t))
      (v := fun t => F j t) hR0.contMDiffOn (hF j)
  have hR2 (j : ι) :=
    ContMDiffOn.clm_bundle_apply
      (F₁ := E) (F₂ := E →L[ℝ] E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
      (b := γ)
      (ϕ := fun t =>
        (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
          (γ t)) (F j t))
      (v := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
      (hR1 j) hvel.contMDiffOn
  have hR3 (j : ι) :=
    ContMDiffOn.clm_bundle_apply
      (F₁ := E) (F₂ := E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x)
      (b := γ)
      (ϕ := fun t =>
        (DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
          (γ t)) (F j t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))
      (v := fun t => mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
      (hR2 j) hvel.contMDiffOn
  have hcoeff (i j : ι) : ContDiffOn ℝ ∞
      (fun t : ℝ => g.inner (γ t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g)
          (γ t)) (F j t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
            (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))
        (F i t)) U :=
    g_inner_contDiffOn (I := I) g (hR3 j) (hF i)
  rw [continuousOn_clm_apply]
  intro y
  have h : ContDiffOn ℝ ∞ (fun t => perpCurvOp (I := I) g γ F t y) U := by
    rw [contDiffOn_euclidean]
    intro i
    simp only [perpCurvOp_apply]
    exact ContDiffOn.sum fun j _ => (hcoeff i j).mul contDiffOn_const
  exact h.continuousOn

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [Fintype ι] [DecidableEq ι] in
/-- Actual geometric Jacobi endpoint upper bound. Curvature bounds are for all
actual tangent vectors along the curve; matrix continuity and index positivity
are derived in the locally smooth parallel orthonormal frame. -/
theorem jacobi_pair_at_one_upper_bound
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (J : ∀ t : ℝ, TangentSpace I (γ t))
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) γ J t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun s => covDerivAlong (I := I) g γ J s) t) t)
    (hJac : ∀ t ∈ Icc (0 : ℝ) 1, IsJacobiAt (I := I) g γ J t)
    (hJ0 : J 0 = 0) {κ : ℝ} (hκ : κ ≤ (Real.pi / 2) ^ 2)
    (hupper : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ Z : TangentSpace I (γ t),
      g.inner (γ t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
          Z (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) Z ≤
        κ * g.inner (γ t) Z Z)
    (hlower : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ Z : TangentSpace I (γ t),
      -(κ * g.inner (γ t) Z Z) ≤ g.inner (γ t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
          Z (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) Z) :
    g.inner (γ 1) (covDerivAlong (I := I) g γ J 1) (J 1) ≤
      (1 + κ / 3) * g.inner (γ 1) (J 1) (J 1) := by
  classical
  cases subsingleton_or_nontrivial E with
  | inl hsub =>
      have hj : J 1 = 0 := @Subsingleton.elim E hsub (J 1) 0
      simp only [hj, map_zero, mul_zero]
      exact le_rfl
  | inr hntr =>
      let : Nontrivial E := hntr
      let : NeZero (Module.finrank ℝ E) :=
        ⟨ne_of_gt (Module.finrank_pos (R := ℝ) (M := E))⟩
      have hrank (z : M) : Module.finrank ℝ (TangentSpace I z) = Module.finrank ℝ E :=
        (tangentSpaceModelContinuousLinearEquiv (I := I) z).toLinearEquiv.finrank_eq
      obtain ⟨eps, heps, F, hFsmooth, hFdiff, hFpar, hON⟩ :=
        exists_smooth_parallel_orthonormal_frame_on_Ioo (I := I) g γ hγ
          (a := 0) (b := 1) zero_le_one
      have hseg : Icc (0 : ℝ) 1 ⊆ Ioo (0 - eps) (1 + eps) := by
        intro t ht
        constructor <;> linarith [ht.1, ht.2]
      let R := perpCurvOp (I := I) g γ F
      let y := perpCoeff (I := I) g F J
      let v := perpCoeff (I := I) g F (fun s => covDerivAlong (I := I) g γ J s)
      have hR : ContinuousOn R (Icc (0 : ℝ) 1) :=
        (perpCurv_continuousOn g γ hγ F hFsmooth).mono hseg
      have hode t (ht : t ∈ Icc (0 : ℝ) 1) :
          HasDerivAt y (v t) t ∧ HasDerivAt v (-(R t) (y t)) t :=
        coeff_jacobi_ode g γ F J t ((hγ t).of_le (by decide))
          (fun i => hFdiff i t (hseg ht)) (hJdiff t ht) (hDJdiff t ht)
          (fun i => hFpar i t (hseg ht)) (hJac t ht)
          (by simp only [Fintype.card_fin, hrank]) (hON t (hseg ht))
      have hsol : DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn R 0 1 y v :=
        ⟨fun t ht => (hode t ht).1.hasDerivWithinAt,
          fun t ht => (hode t ht).2.hasDerivWithinAt⟩
      have hnorm t (ht : t ∈ Icc (0 : ℝ) 1) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
          g.inner (γ t) (∑ i, z i • F i t) (∑ i, z i • F i t) = ‖z‖ ^ 2 := by
        rw [perpLift_inner (I := I) g F z z t (hON t (hseg ht)),
          real_inner_self_eq_norm_sq]
      have hup t (ht : t ∈ Ioo (0 : ℝ) 1) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
          ⟪R t z, z⟫ ≤ κ * ‖z‖ ^ 2 := by
        rw [show ⟪R t z, z⟫ = _ from perpCurv_inner (I := I) g γ F z z t]
        exact (hupper t ht (∑ i, z i • F i t)).trans_eq
          (by rw [hnorm t (Ioo_subset_Icc_self ht)])
      have hlo t (ht : t ∈ Ioo (0 : ℝ) 1) (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
          -(κ * ‖z‖ ^ 2) ≤ ⟪R t z, z⟫ := by
        rw [show ⟪R t z, z⟫ = _ from perpCurv_inner (I := I) g γ F z z t]
        simpa only [curveVelocity, hnorm t (Ioo_subset_Icc_self ht) z] using
          hlower t ht (∑ i, z i • F i t)
      have hexp t (ht : t ∈ Icc (0 : ℝ) 1) : (∑ i, y t i • F i t) = J t := by
        simpa only [y, perpCoeff_apply] using
          (gON_expand (I := I) g (γ t) (fun i => F i t) (hON t (hseg ht))
            (by simp only [Fintype.card_fin, hrank]) (J t)).symm
      have hread : g.inner (γ 1) (covDerivAlong (I := I) g γ J 1) (J 1) =
          inner ℝ (v 1) (y 1) := by
        rw [← hexp 1 (right_mem_Icc.mpr zero_le_one), map_sum, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show v 1 i = g.inner (γ 1) (F i 1)
            (covDerivAlong (I := I) g γ J 1) by simp only [v, perpCoeff_apply],
          g.symm (γ 1) (F i 1) (covDerivAlong (I := I) g γ J 1)]
        rw [map_smul]
        simp [RCLike.inner_apply]
      have hp :=
        DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn.inner_velocity_position_at_one_upper_bound
          hsol (perpCoeff_zero (I := I) g F J 0 hJ0) hR
          (fun t z w => perpCurv_symm (I := I) g γ F t z w) hκ hup hlo
      have hn : ‖y 1‖ ^ 2 = g.inner (γ 1) (J 1) (J 1) := by
        rw [← hnorm 1 (right_mem_Icc.mpr zero_le_one) (y 1),
          hexp 1 (right_mem_Icc.mpr zero_le_one)]
      rw [hn, ← hread] at hp
      exact hp

end DifferentialGeometry.Geometry.Riemannian.Variation
end

end

end

section
noncomputable section
open Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Two-endpoint interpolation for an actual geometric Jacobi field, with
intrinsic metric norms and an absolute curvature quadratic-form bound. -/
theorem jacobi_norm_le_two_endpoint_interpolation
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t : ℝ, TangentSpace I (γ t)) {U : Set ℝ}
    (hU : IsOpen U) (hseg : Icc (0 : ℝ) 1 ⊆ U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ U)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) γ J t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun s => covDerivAlong (I := I) g γ J s) t) t)
    (hJac : ∀ t ∈ Icc (0 : ℝ) 1, IsJacobiAt (I := I) g γ J t)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Z : TangentSpace I (γ t),
      |g.inner (γ t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
          Z (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) Z| ≤
        κ * g.inner (γ t) Z Z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (g.inner (γ t) (J t) (J t)) ≤
      2 * ((1 - t) * Real.sqrt (g.inner (γ 0) (J 0) (J 0)) +
        t * Real.sqrt (g.inner (γ 1) (J 1) (J 1))) := by
  classical
  cases subsingleton_or_nontrivial E with
  | inl hsub =>
      have hj (s : ℝ) : J s = 0 := @Subsingleton.elim E hsub (J s) 0
      simp only [hj, map_zero, Real.sqrt_zero, mul_zero, add_zero, le_refl]
  | inr hntr =>
      let : Nontrivial E := hntr
      let : NeZero (Module.finrank ℝ E) :=
        ⟨ne_of_gt (Module.finrank_pos (R := ℝ) (M := E))⟩
      have hrank (z : M) : Module.finrank ℝ (TangentSpace I z) = Module.finrank ℝ E :=
        (tangentSpaceModelContinuousLinearEquiv (I := I) z).toLinearEquiv.finrank_eq
      let : NeZero (Module.finrank ℝ (TangentSpace I (γ 0))) :=
        ⟨by rw [hrank]; exact NeZero.ne _⟩
      obtain ⟨basis, hbasis⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g (γ 0)
      obtain ⟨F, _, hFdiff, hFpar, hON⟩ :=
        exists_parallel_frame_on_Icc (I := I)
          g γ hγ hU zero_le_one hseg basis hbasis
      let R := perpCurvOp (I := I) g γ F
      let y := perpCoeff (I := I) g F J
      let v := perpCoeff (I := I) g F (fun s => covDerivAlong (I := I) g γ J s)
      have hγat s (hs : s ∈ Icc 0 1) : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s :=
        (hγ s (hseg hs)).contMDiffAt (hU.mem_nhds (hseg hs))
      have hode s (hs : s ∈ Icc 0 1) :
          HasDerivAt y (v s) s ∧ HasDerivAt v (-(R s) (y s)) s :=
        coeff_jacobi_ode g γ F J s ((hγat s hs).of_le (by norm_num))
          (fun i => hFdiff i s hs) (hJdiff s hs) (hDJdiff s hs)
          (fun i => hFpar i s hs) (hJac s hs)
          (by simp only [Fintype.card_fin, hrank]) (hON s hs)
      have hsol : DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn R 0 1 y v :=
        ⟨fun s hs => (hode s hs).1.hasDerivWithinAt,
          fun s hs => (hode s hs).2.hasDerivWithinAt⟩
      have hnorm s (hs : s ∈ Icc (0 : ℝ) 1)
          (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I (γ 0))))) :
          g.inner (γ s) (∑ i, z i • F i s) (∑ i, z i • F i s) = ‖z‖ ^ 2 := by
        rw [perpLift_inner (I := I) g F z z s (hON s hs), real_inner_self_eq_norm_sq]
      have hRnorm s (hs : s ∈ Icc (0 : ℝ) 1) : ‖R s‖ ≤ κ := by
        apply DifferentialGeometry.Analysis.opNorm_le_of_abs_inner_self_le
          (R s) (fun z w => perpCurv_symm (I := I) g γ F s z w) κ hκ0
        intro z
        rw [show inner ℝ (R s z) z = _ from perpCurv_inner (I := I) g γ F z z s]
        exact (hcurv s hs (∑ i, z i • F i s)).trans_eq (by rw [hnorm s hs z])
      have hexp s (hs : s ∈ Icc 0 1) : (∑ i, y s i • F i s) = J s := by
        simpa only [y, perpCoeff_apply] using
          (gON_expand (I := I) g (γ s) (fun i => F i s) (hON s hs)
            (by simp only [Fintype.card_fin, hrank]) (J s)).symm
      have hread s (hs : s ∈ Icc (0 : ℝ) 1) :
          Real.sqrt (g.inner (γ s) (J s) (J s)) = ‖y s‖ := by
        rw [← hexp s hs, hnorm s hs (y s), Real.sqrt_sq (norm_nonneg _)]
      rw [hread t ht, hread 0 (left_mem_Icc.mpr zero_le_one),
        hread 1 (right_mem_Icc.mpr zero_le_one)]
      exact hsol.norm_le_two_endpoint_interpolation hκ0 hκ hRnorm ht

end DifferentialGeometry.Geometry.Riemannian.Variation
end

end

/-! # Geometric Jacobi endpoint comparison

The same private frame conversion identifies the initial derivative and endpoint.
-/
noncomputable section
open Set Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual endpoint of a Jacobi field vanishing initially differs from
parallel transport of its initial covariant derivative by a curvature error. -/
theorem jacobi_sub_parallel_initial_derivative_at_one_le
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (J : ∀ t : ℝ, TangentSpace I (γ t)) {U : Set ℝ}
    (hU : IsOpen U) (hseg : Icc (0 : ℝ) 1 ⊆ U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ U)
    (hJdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) γ J t) t)
    (hDJdiff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun s => covDerivAlong (I := I) g γ J s) t) t)
    (hJac : ∀ t ∈ Icc (0 : ℝ) 1, IsJacobiAt (I := I) g γ J t)
    (hJ0 : J 0 = 0) (P : ∀ t : ℝ, TangentSpace I (γ t))
    (hPdiff : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t)
    (hPpar : ∀ t ∈ Icc (0 : ℝ) 1, covDerivAlong (I := I) g γ P t = 0)
    (hP0 : P 0 = covDerivAlong (I := I) g γ J 0)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ Z : TangentSpace I (γ t),
      |g.inner (γ t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g) (γ t))
          Z (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t)) Z| ≤
        κ * g.inner (γ t) Z Z)
    : Real.sqrt (g.inner (γ 1) (J 1 - P 1) (J 1 - P 1)) ≤
      (κ / (3 - κ)) * Real.sqrt (g.inner (γ 0)
        (covDerivAlong (I := I) g γ J 0) (covDerivAlong (I := I) g γ J 0)) := by
  classical
  cases subsingleton_or_nontrivial E with
  | inl hsub =>
      have hj : J 1 = 0 := @Subsingleton.elim E hsub (J 1) 0
      have hp : P 1 = 0 := @Subsingleton.elim E hsub (P 1) 0
      have hd : covDerivAlong (I := I) g γ J 0 = 0 :=
        @Subsingleton.elim E hsub (covDerivAlong (I := I) g γ J 0) 0
      simp only [hj, hp, hd, sub_zero, map_zero, Real.sqrt_zero, mul_zero, le_refl]
  | inr hntr =>
      let : Nontrivial E := hntr
      let : NeZero (Module.finrank ℝ E) :=
        ⟨ne_of_gt (Module.finrank_pos (R := ℝ) (M := E))⟩
      have hrank (z : M) : Module.finrank ℝ (TangentSpace I z) = Module.finrank ℝ E :=
        (tangentSpaceModelContinuousLinearEquiv (I := I) z).toLinearEquiv.finrank_eq
      let : NeZero (Module.finrank ℝ (TangentSpace I (γ 0))) :=
        ⟨by rw [hrank]; exact NeZero.ne _⟩
      obtain ⟨basis, hbasis⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g (γ 0)
      obtain ⟨F, _, hFdiff, hFpar, hON⟩ :=
        exists_parallel_frame_on_Icc (I := I)
          g γ hγ hU zero_le_one hseg basis hbasis
      let R := perpCurvOp (I := I) g γ F
      let y := perpCoeff (I := I) g F J
      let v := perpCoeff (I := I) g F (fun s => covDerivAlong (I := I) g γ J s)
      have hγat s (hs : s ∈ Icc 0 1) : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ s :=
        (hγ s (hseg hs)).contMDiffAt (hU.mem_nhds (hseg hs))
      have hode s (hs : s ∈ Icc 0 1) :
          HasDerivAt y (v s) s ∧ HasDerivAt v (-(R s) (y s)) s :=
        coeff_jacobi_ode g γ F J s ((hγat s hs).of_le (by norm_num))
          (fun i => hFdiff i s hs) (hJdiff s hs) (hDJdiff s hs)
          (fun i => hFpar i s hs) (hJac s hs)
          (by simp only [Fintype.card_fin, hrank]) (hON s hs)
      have hsol : DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn R 0 1 y v :=
        ⟨fun s hs => (hode s hs).1.hasDerivWithinAt,
          fun s hs => (hode s hs).2.hasDerivWithinAt⟩
      have hnorm s (hs : s ∈ Icc (0 : ℝ) 1)
          (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I (γ 0))))) :
          g.inner (γ s) (∑ i, z i • F i s) (∑ i, z i • F i s) = ‖z‖ ^ 2 := by
        rw [perpLift_inner (I := I) g F z z s (hON s hs), real_inner_self_eq_norm_sq]
      have hRnorm s (hs : s ∈ Icc (0 : ℝ) 1) : ‖R s‖ ≤ κ := by
        apply DifferentialGeometry.Analysis.opNorm_le_of_abs_inner_self_le
          (R s) (fun z w => perpCurv_symm (I := I) g γ F s z w) κ hκ0
        intro z
        rw [show inner ℝ (R s z) z = _ from perpCurv_inner (I := I) g γ F z z s]
        exact (hcurv s hs (∑ i, z i • F i s)).trans_eq (by rw [hnorm s hs z])
      have hexp s (hs : s ∈ Icc 0 1) : (∑ i, y s i • F i s) = J s := by
        simpa only [y, perpCoeff_apply] using
          (gON_expand (I := I) g (γ s) (fun i => F i s) (hON s hs)
            (by simp only [Fintype.card_fin, hrank]) (J s)).symm
      have hPcoeff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          perpCoeff (I := I) g F P s = v 0 := by
        ext i
        have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
            HasDerivAt (fun u => g.inner (γ u) (F i u) (P u)) 0 t := by
          simpa only [hPpar t ht, map_zero] using
            parInner_deriv (I := I) le_rfl g γ (F i) P t
              ((hγat t ht).of_le (by norm_num)) (hFdiff i t ht)
              (hPdiff t ht) (hFpar i t ht)
        have hc := constant_of_has_deriv_right_zero
          (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hd t (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt) s hs
        simpa only [v, perpCoeff_apply, hP0] using hc
      have hPexp : (∑ i, v 0 i • F i 1) = P 1 := by
        rw [← hPcoeff 1 (right_mem_Icc.mpr zero_le_one)]
        simpa only [perpCoeff_apply] using
          (gON_expand (I := I) g (γ 1) (fun i => F i 1)
            (hON 1 (right_mem_Icc.mpr zero_le_one))
            (by simp only [Fintype.card_fin, hrank]) (P 1)).symm
      have herror : (∑ i, (y 1 - v 0) i • F i 1) = J 1 - P 1 := by
        simp only [PiLp.sub_apply, sub_smul, Finset.sum_sub_distrib,
          hexp 1 (right_mem_Icc.mpr zero_le_one), hPexp]
      have hvexp : (∑ i, v 0 i • F i 0) = covDerivAlong (I := I) g γ J 0 := by
        simpa only [v, perpCoeff_apply] using
          (gON_expand (I := I) g (γ 0) (fun i => F i 0)
            (hON 0 (left_mem_Icc.mpr zero_le_one))
            (by simp only [Fintype.card_fin, hrank]) (covDerivAlong (I := I) g γ J 0)).symm
      rw [← herror, hnorm 1 (right_mem_Icc.mpr zero_le_one),
        Real.sqrt_sq (norm_nonneg _), ← hvexp,
        hnorm 0 (left_mem_Icc.mpr zero_le_one), Real.sqrt_sq (norm_nonneg _)]
      exact hsol.norm_position_sub_initial_velocity_at_one_le
        (perpCoeff_zero (I := I) g F J 0 hJ0) hκ0 hκ hRnorm

end DifferentialGeometry.Geometry.Riemannian.Variation
end
