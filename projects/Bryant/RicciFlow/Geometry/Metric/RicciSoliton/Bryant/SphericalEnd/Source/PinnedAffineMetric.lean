/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.RicciFlowSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.Intrinsic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorThirdOrder

/-! # Fixed spatial markings for a Ricci flow with parallel Ricci tensor

Qin's Ricci-flow variation of the Levi-Civita connection, and joint regularity
of the first covariant derivative of Ricci, are used on the ordinary regular
time domain of the solution.
-/
noncomputable section
open Set Filter MeasureTheory Topology Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Topology Manifold ContDiff
namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Parallelism at almost every time in an open interval gives parallelism
at every time there by continuity of the actual covariant Ricci derivative. -/
theorem parallel_ricci_on_open_of_ae {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {J : Set ℝ} (hJ : IsOpen J) (hsub : J ⊆ D.regular)
    (hRic : ∀ᵐ t ∂volume.restrict J, ∀ x,
      totalNabla0SFun 2 (S.family.connection t) (S.ricci t) x = 0) :
    ∀ t ∈ J, ∀ x, totalNabla0SFun 2 (S.family.connection t) (S.ricci t) x = 0 := by
  intro t ht x
  ext m
  let f := fun s => totalNabla0SFun 2 (S.family.connection s) (S.ricci s) x m
  have hf : ContinuousOn f J := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (nablaRicci_cont S hS).eval_continuous (P := J) continuous_subtype_val
      (fun j => hsub j.2) continuous_const (fun _ => continuous_const)
  have he : f =ᵐ[volume.restrict J] (0 : ℝ → ℝ) := by
    filter_upwards [hRic] with s hs
    dsimp only [f]
    rw [hs x]
    rfl
  exact Measure.eqOn_of_ae_eq he hf continuousOn_const
    (by rw [hJ.interior_eq]; exact subset_closure) ht

/-- Smooth fields at fixed carrier points have time-independent covariant
derivatives on every connected open regular time set with parallel Ricci. -/
theorem connection_frozen_of_parallel_ricci {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {J : Set ℝ} (hJ : IsOpen J) (hcon : IsPreconnected J) (hsub : J ⊆ D.regular)
    (hRic : ∀ t ∈ J, ∀ x, totalNabla0SFun 2 (S.family.connection t) (S.ricci t) x = 0)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    {Y : (x : M) → TangentSpace I x} {x : M} (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Y) x)
    (v : TangentSpace I x) :
    LeviCivita (S.family.metric s) Y x v = LeviCivita (S.family.metric t) Y x v := by
  let f := fun r => LeviCivita (S.family.metric r) Y x v
  have hd (r : ℝ) (hr : r ∈ J) : HasDerivAt f 0 r := by
    let w := leviCivitaVariation S.family.metric r x (Y x) v
    have hp := leviCivita_variation_pair_eq_neg_ricci_cov_deriv S hS ⟨r,hsub hr⟩ x v (Y x) w
    have hzero : totalNabla0SFun 2 (LeviCivita (S.family.metric r)) (S.ricci r) x = 0 :=
      hRic r hr x
    rw [hzero] at hp
    change (S.family.metric r).inner x w w = -0 - 0 + 0 at hp
    simp only [neg_zero, sub_zero, add_zero] at hp
    have hw : w = 0 := by
      by_contra hn
      exact ((S.family.metric r).pos x w hn).ne' hp
    exact hw ▸ leviCivita_hasDerivAt_of_solution S hS ⟨r,hsub hr⟩ hY v
  exact hJ.is_const_of_deriv_eq_zero hcon
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht

/-- Equality of covariant derivatives on differentiable sections gives
equality of the unraised Ricci tensors; contraction here is the linear trace
of the (1,3) curvature endomorphism. -/
theorem ricciTensor_eq_of_frozen_connection (g h : SmoothRiemannianMetric I M)
    (hc : ∀ (Z : (x : M) → TangentSpace I x) (x : M),
      MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Z) x → ∀ v : TangentSpace I x,
      LeviCivita g Z x v = LeviCivita h Z x v)
    (x : M) (v w : TangentSpace I x) : ricciTensor g x v w = ricciTensor h x v w := by
  rw [ricciTensor_apply, ricciTensor_apply]
  congr 1
  ext z
  simp only [ricciEndo_apply]
  let X := smoothExtensionTangent (I := I) x z
  let Y := smoothExtensionTangent (I := I) x v
  let Z := smoothExtensionTangent (I := I) x w
  have hX := smoothExtensionTangent_contMDiff (I := I) x z
  have hY := smoothExtensionTangent_contMDiff (I := I) x v
  have hZ := smoothExtensionTangent_contMDiff (I := I) x w
  have hr₁ := riemannOp_apply_smooth (LeviCivita g) hX hY hZ (x := x)
  have hr₂ := riemannOp_apply_smooth (LeviCivita h) hX hY hZ (x := x)
  simp only [smoothExtensionTangent_eq] at hr₁ hr₂
  rw [hr₁, hr₂]
  change riemannSec (LeviCivita g) X Y Z x = riemannSec (LeviCivita h) X Y Z x
  have hyz : covApply (LeviCivita g) Y Z = covApply (LeviCivita h) Y Z :=
    funext fun p => hc Z p (hZ.mdifferentiableAt (by simp)) (Y p)
  have hxz : covApply (LeviCivita g) X Z = covApply (LeviCivita h) X Z :=
    funext fun p => hc Z p (hZ.mdifferentiableAt (by simp)) (X p)
  rw [riemannSec_def, riemannSec_def, hyz, hxz]
  rw [hc _ x ((covApply_contMDiff (LeviCivita h) hY hZ).mdifferentiableAt (by simp)),
    hc _ x ((covApply_contMDiff (LeviCivita h) hX hZ).mdifferentiableAt (by simp)),
    hc Z x (hZ.mdifferentiableAt (by simp))]

/-- With parallel Ricci at almost every time in a connected open time set,
the metric on the fixed spatial carrier is affine in time with its true Ricci
tensor as slope. -/
theorem metric_affine_of_ae_parallel_ricci {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {J : Set ℝ} (hJ : IsOpen J) (hcon : IsPreconnected J) (hsub : J ⊆ D.regular)
    (hRic : ∀ᵐ t ∂volume.restrict J, ∀ x,
      totalNabla0SFun 2 (S.family.connection t) (S.ricci t) x = 0)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (x : M) (v w : TangentSpace I x) :
    (S.family.metric s).inner x v w = (S.family.metric t).inner x v w -
      2 * (s - t) * ricciTensor (S.family.metric t) x v w := by
  have hpar := parallel_ricci_on_open_of_ae S hS hJ hsub hRic
  have hfix (r : ℝ) (hr : r ∈ J) : ricciTensor (S.family.metric r) x v w =
      ricciTensor (S.family.metric t) x v w := by
    exact ricciTensor_eq_of_frozen_connection _ _ (fun _ _ hY u =>
      connection_frozen_of_parallel_ricci S hS hJ hcon hsub hpar hr ht hY u) x v w
  let k := ricciTensor (S.family.metric t) x v w
  let f := fun r => (S.family.metric r).inner x v w + 2 * k * r
  have hd (r : ℝ) (hr : r ∈ J) : HasDerivAt f 0 r := by
    have h := metricDerivAt S hS ⟨r,hsub hr⟩ x v w
    change HasDerivAt (fun a => _) (-2 * metricRicciAt (S.family.metric r) x (vec2 v w)) r at h
    rw [metricRicciAt_apply_eq_ricciTensor, hfix r hr] at h
    have hsum : HasDerivAt f (-2 * k + (2 * k) * 1) r :=
      h.add ((hasDerivAt_id r).const_mul (2 * k))
    convert hsum using 1
    ring
  have he := hJ.is_const_of_deriv_eq_zero hcon
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht
  dsimp only [f, k] at he
  linarith

end BryantBlueprint
