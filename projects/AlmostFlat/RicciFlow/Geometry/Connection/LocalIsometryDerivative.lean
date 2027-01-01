/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.AlongCurve.LocalIsometry
import DifferentialGeometry.Topology.Manifold.CurveExtension

/-! # Actual derivatives of related vector fields under a local isometry

Actual smooth curves realizing tangent vectors convert along-curve naturality
into the actual covariant derivative of related local vector fields. The
relation is only a germ at the source point; global field identities are not
required.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Related vector fields have related actual Levi-Civita derivatives under
an actual local isometry. Only the germ of the field relation is used. -/
theorem mfderiv_leviCivita_of_related_fields
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : IsLocalDiffeomorphOn I J ∞ f U)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    {x : M} (hx : x ∈ U) {Z : ∀ y : M, TangentSpace I y}
    {W : ∀ y : N, TangentSpace J y}
    (hZ : ContMDiffAt I I.tangent 2 (T% Z) x)
    (hW : MDifferentiableAt J J.tangent (T% W) (f x))
    (hrel : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Z y) = W (f y))
    (X : TangentSpace I x) :
    mfderiv I J f x ((LeviCivita g) Z x X) =
      (LeviCivita h) W (f x) (mfderiv I J f x X) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨γ, hγ, _, hjet⟩ := exists_contMDiff_curve_with_velocity_range_subset
    (I := I) (BoundarylessManifold.isInteriorPoint (I := I)) X (hU.mem_nhds hx)
  change (⟨γ 0, mfderiv 𝓘(ℝ, ℝ) I γ 0 1⟩ : TangentBundle I M) = ⟨x, X⟩ at hjet
  have hγ0 : γ 0 = x := congrArg TotalSpace.proj hjet
  have hv : (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = X :=
    congrArg (fun p : TangentBundle I M => (p.2 : E)) hjet
  subst x
  have hZγ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun t => (⟨γ t, Z (γ t)⟩ : TangentBundle I M)) 0 :=
    hZ.comp 0 (hγ.contMDiffAt.of_le (by simp))
  have hn := mfderiv_derivAlongWithin_leviCivita_of_local_isometry g h hU hf hmetric
    (γ := γ) (Z := fun t => Z (γ t)) (t := 0) hx hγ.contMDiffAt hZγ
  have hrelγ : ∀ᶠ t in 𝓝 (0 : ℝ),
      mfderiv I J f (γ t) (Z (γ t)) = W ((f ∘ γ) t) :=
    hγ.continuous.continuousAt.tendsto.eventually hrel
  have hfd := (hf ⟨γ 0, hx⟩).mdifferentiableAt (by simp)
  have hγd := hγ.mdifferentiableAt (by simp) (x := 0)
  have hfg : MDifferentiableAt 𝓘(ℝ, ℝ) J (f ∘ γ) 0 := hfd.comp 0 hγd
  rw [(LeviCivita h).derivAlongWithin_congr_of_eventuallyEq
    (by simpa only [nhdsWithin_univ] using hrelγ) hrelγ.self_of_nhds] at hn
  rw [(LeviCivita g).derivAlongWithin_section hγd.mdifferentiableWithinAt
    (hZ.mdifferentiableAt (by simp)),
    (LeviCivita h).derivAlongWithin_section hfg.mdifferentiableWithinAt hW,
    mfderivWithin_univ, mfderivWithin_univ,
    mfderiv_comp_apply 0 hfd hγd] at hn
  change mfderiv I J f (γ 0) ((LeviCivita g) Z (γ 0)
    (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)) =
      (LeviCivita h) W (f (γ 0))
        (mfderiv I J f (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 1)) at hn
  have hv' : mfderiv 𝓘(ℝ, ℝ) I γ 0 1 = X := hv
  rw [hv'] at hn
  exact hn

end DifferentialGeometry.Geometry.Connection
