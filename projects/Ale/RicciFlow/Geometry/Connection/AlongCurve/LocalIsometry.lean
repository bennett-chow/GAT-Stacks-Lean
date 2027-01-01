/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIso

/-! # Actual Levi-Civita differentiation under a local isometry

Connect the pinned pointwise naturality theorem with the actual
`CovariantDerivative.derivAlongWithin` API used by our transport constructions.
Only a local pullback identity is needed. Smooth along-curve fields need not
extend as vector fields on the source manifold.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
open Riemannian.CovariantDerivativeAlong
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- The actual local-isometry differential intertwines the actual Levi-Civita
derivatives of an along-curve field. -/
theorem mfderiv_derivAlongWithin_leviCivita_of_local_isometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : IsLocalDiffeomorphOn I J ∞ f U)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    {γ : ℝ → M} {Z : ∀ s, TangentSpace I (γ s)} {t : ℝ}
    (ht : γ t ∈ U) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun s => (⟨γ s, Z s⟩ : TangentBundle I M)) t) :
    mfderiv I J f (γ t) ((LeviCivita g).derivAlongWithin γ Z univ t) =
      (LeviCivita h).derivAlongWithin (f ∘ γ)
        (fun s => mfderiv I J f (γ s) (Z s)) univ t := by
  have hγd := hγ.mdifferentiableAt (by simp)
  have hfd := (hf ⟨γ t, ht⟩).mdifferentiableAt (by simp)
  rw [derivAlongWithin_leviCivita_eq_covDerivAlong g γ Z Filter.univ_mem hγd
    (BoundarylessManifold.isInteriorPoint (I := I)),
    derivAlongWithin_leviCivita_eq_covDerivAlong h (f ∘ γ) _ Filter.univ_mem
      (hfd.comp t hγd) (BoundarylessManifold.isInteriorPoint (I := J))]
  exact covDerivAlong_map_of_local_isometry_on g h hU hf hmetric γ Z ht hγ
    (differentiableAt_chartRepAt_of_contMDiffAt_two hZ)

/-- Actual Levi-Civita parallelism projects through a local isometry. -/
theorem derivAlongWithin_leviCivita_map_eq_zero_of_local_isometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : IsLocalDiffeomorphOn I J ∞ f U)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    {γ : ℝ → M} {Z : ∀ s, TangentSpace I (γ s)} {t : ℝ}
    (ht : γ t ∈ U) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hZ : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun s => (⟨γ s, Z s⟩ : TangentBundle I M)) t)
    (hp : (LeviCivita g).derivAlongWithin γ Z univ t = 0) :
    (LeviCivita h).derivAlongWithin (f ∘ γ)
      (fun s => mfderiv I J f (γ s) (Z s)) univ t = 0 := by
  rw [← mfderiv_derivAlongWithin_leviCivita_of_local_isometry g h hU hf hmetric ht hγ hZ,
    hp, map_zero]

end DifferentialGeometry.Geometry.Connection
