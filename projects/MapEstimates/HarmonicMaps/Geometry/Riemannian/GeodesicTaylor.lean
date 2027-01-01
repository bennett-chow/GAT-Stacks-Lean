/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Calculus.Taylor.QuadraticBound
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
import HarmonicMaps.Geometry.Riemannian.RadialCurveLocal
import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.Derivative

/-! # Covariant Taylor remainder on a local geodesic

Actual local Hessian and metric speed bounds control the scalar remainder.
The exponential-segment specialization retains its domain and entire path. -/

noncomputable section
open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Variation CovariantDerivativeAlong Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem iteratedDeriv_two_comp_local_geodesic
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} {t : ℝ} (ht : γ t ∈ U)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hgeo : HasGeodesicEquationAt g γ t) :
    iteratedDeriv 2 (f ∘ γ) t =
      hessFun g f (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ (I := I) hU ht hf
  have hcomp : (F ∘ γ) =ᶠ[𝓝 t] (f ∘ γ) :=
    hγ.continuousAt.eventually hFf
  have h := abstractHessian_apply_velocity_of_hasGeodesicEquationAt g
    (hF.contMDiffAt.of_le (by norm_num)) hγ
    (BoundarylessManifold.isInteriorPoint (I := I)) hgeo
  have h1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1 =
      (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  dsimp only at h
  rw [h1, ← hessFun_eq_abstract g hF] at h
  have hderiv : iteratedDeriv 2 (F ∘ γ) t = iteratedDeriv 2 (f ∘ γ) t := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hcomp.deriv.deriv.eq_of_nhds
  rw [hderiv, hessFun_congr g hFf] at h
  exact h.symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A metric Hessian bound along a local geodesic gives the quadratic Taylor
remainder with constant one half. Only the actual segment is used. -/
theorem abs_sub_sub_deriv_le_of_local_geodesic_hessian_bound
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (γ : ℝ → M)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hgeo : ∀ t ∈ Icc (0 : ℝ) 1, HasGeodesicEquationAt g γ t)
    (hmem : MapsTo γ (Icc (0 : ℝ) 1) U)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt (g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t)) ≤ L)
    (hhess : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
      |hessFun g f (γ t) v v| ≤ C * g.inner (γ t) v v) :
    |f (γ 1) - f (γ 0) - deriv (f ∘ γ) 0| ≤ C / 2 * L ^ 2 := by
  have hsmooth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 2 (f ∘ γ) t :=
    contMDiffAt_iff_contDiffAt.mp
      ((((hf _ (hmem ht)).contMDiffAt (hU.mem_nhds (hmem ht))).of_le
        (by norm_num)).comp t (hγ t ht))
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ 2 (f ∘ γ) t‖ ≤ C * L ^ 2 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
      iteratedDeriv_two_comp_local_geodesic g hU hf (hmem ht) (hγ t ht) (hgeo t ht)]
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) hL).mpr (hspeed t ht)
    rw [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] at hs
    exact (hhess t ht _).trans (mul_le_mul_of_nonneg_left hs hC)
  have h := DifferentialGeometry.Analysis.norm_sub_sub_fderiv_le_of_iteratedFDeriv_two_le
    (f := f ∘ γ) (q := (0 : ℝ)) (y := 1)
    (fun t ht => by
      simpa only [sub_zero, smul_eq_mul, mul_one, zero_add] using hsmooth t ht)
    (fun t ht => by
      simpa only [sub_zero, smul_eq_mul, mul_one, zero_add] using hbound t ht)
  simpa only [Function.comp_apply, sub_zero, fderiv_apply_one_eq_deriv,
    Real.norm_eq_abs, abs_one, one_pow, mul_one, mul_div_assoc, div_mul_eq_mul_div] using h

end DifferentialGeometry.Geometry.Riemannian
end

noncomputable section
open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open Variation CovariantDerivativeAlong Geodesic Exponential VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On an actual exponential segment, the original covariant Hessian controls
the remainder from the differential at its actual starting point. -/
theorem abs_expMap_sub_linear_le_of_hessian_bound
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (x : M) (v : TangentSpace I x) (hv : v ∈ expDomain g x)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, expMap g x (t • v) ∈ U)
    {C : ℝ} (hC : 0 ≤ C)
    (hhess : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ w : TangentSpace I (expMap g x (t • v)),
        |hessFun g f (expMap g x (t • v)) w w| ≤
          C * g.inner (expMap g x (t • v)) w w) :
    |f (expMap g x v) - f x - mvfderiv I f x v| ≤
      C / 2 * g.inner x v v := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let γ := radialCurve (I := I) g x (v : E)
  obtain ⟨hT, hseg, hγ, hspeed⟩ := radialCurve_local_data g x v hv
  have hγat (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t :=
    (hγ t (hseg ht)).contMDiffAt (hT.mem_nhds (hseg ht))
  have hzero : γ 0 = x := radialCurve_zero g x v
  have hone : γ 1 = expMap g x v := radialCurve_one g x v
  have hvel : (curveVelocity (I := I) γ 0 : E) = v := by
    have h0 : (0 : ℝ) • (v : E) = (0 : E) := zero_smul ℝ _
    have hz : (show TangentSpace I x from (0 : ℝ) • (v : E)) ∈ expDomain g x := by
      change ((0 : ℝ) • (v : E)) ∈ (show Set E from expDomain g x)
      rw [h0]
      exact zero_mem_expDomain g x
    have h := mfderiv_expMap_smul g x (v : E) 0 hz
    let A : E → E := fun z => mfderiv 𝓘(ℝ, E) I
      (fun b : E => expMap g x (show TangentSpace I x from b)) z v
    have he : (curveVelocity (I := I) γ 0 : E) = A ((0 : ℝ) • (v : E)) := h
    rw [h0] at he
    dsimp only [A] at he
    rw [mfderiv_expMap_at_zero] at he
    exact he
  have hdiff : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ 0) :=
    ((hf _ (hmem 0 (by simp))).contMDiffAt
      (hU.mem_nhds (hmem 0 (by simp)))).mdifferentiableAt (by simp)
  have hderiv : deriv (f ∘ γ) 0 = mvfderiv I f x v := by
    let e : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
    have he : e = (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) := by
      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).injective
      simp only [e, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    have hd : deriv (f ∘ γ) 0 = mvfderiv 𝓘(ℝ, ℝ) (f ∘ γ) 0 e := by
      unfold mvfderiv
      rw [mfderiv_eq_fderiv]
      change deriv (f ∘ γ) 0 =
        fderiv ℝ (f ∘ γ) 0 (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ) e)
      rw [show NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ) e = 1 from
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).apply_symm_apply 1,
        fderiv_apply_one_eq_deriv]
    rw [hd, mvfderiv_comp_apply 0 hdiff
      ((hγat 0 (by simp)).mdifferentiableAt (by norm_num)) e, he]
    let D : M → E → ℝ := fun q w => mvfderiv I f q w
    change D (γ 0) (curveVelocity (I := I) γ 0) = D x v
    rw [hvel, hzero]
  have h := abs_sub_sub_deriv_le_of_local_geodesic_hessian_bound g hU hf γ hγat
    (fun t ht => hasGeodesicEquationAt_expMap_smul g x v (smul_mem_expDomain hv ht))
    hmem hC (Real.sqrt_nonneg (g.inner x v v))
    (fun t ht => (hspeed t ht).le) hhess
  rw [hone, hzero, hderiv, Real.sq_sqrt (metric_inner_self_nonneg g x v)] at h
  exact h

end DifferentialGeometry.Geometry.Riemannian
end
