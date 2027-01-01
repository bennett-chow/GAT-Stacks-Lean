/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.LocalIsometryDerivative
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates

/-! # Actual frame derivatives through an inverse branch of a local isometry

A smooth local right inverse and the literal projected-field identity suffice.
The inverse local isometry, inverse differential, and covariant derivative
identification are proved. The conclusion uses the original two metrics.
-/

noncomputable section
open Bundle Set Function Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
open Connection
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Exact squared metric norm of a projected field derivative through a genuine
inverse branch. Neither inverse-metric compatibility nor derivative naturality
is assumed. -/
theorem inner_leviCivita_inverseBranch_eq
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) (g : SmoothRiemannianMetric I M)
    {f : E → M} {b : M → E} {U : Set M} {V : Set E} (hU : IsOpen U)
    (hf : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ f V)
    (hb : ContMDiffOn I 𝓘(ℝ, E) ∞ b U) (hbV : MapsTo b U V)
    (hright : EqOn (f ∘ b) id U)
    (hmetric : ∀ z ∈ V, ∀ v w : TangentSpace 𝓘(ℝ, E) z,
      G.inner z v w = g.inner (f z) (mfderiv 𝓘(ℝ, E) I f z v)
        (mfderiv 𝓘(ℝ, E) I f z w))
    {Z : ∀ z : E, TangentSpace 𝓘(ℝ, E) z} {W : ∀ y : M, TangentSpace I y}
    (hZ : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent 2 (T% Z) V)
    (hV : IsOpen V) (hW : ContMDiffOn I I.tangent 2 (T% W) U)
    (hproject : ∀ y ∈ U, (show F from W y) =
      mfderiv 𝓘(ℝ, E) I f (b y) (Z (b y)))
    {x : M} (hx : x ∈ U) (X : TangentSpace I x) :
    g.inner x ((LeviCivita g) W x X) ((LeviCivita g) W x X) =
      G.inner (b x)
        ((LeviCivita G) Z (b x) (mfderiv I 𝓘(ℝ, E) b x X))
        ((LeviCivita G) Z (b x) (mfderiv I 𝓘(ℝ, E) b x X)) := by
  have hright' (y : M) (hy : y ∈ U) : (f ∘ b) =ᶠ[𝓝 y] id :=
    eventuallyEq_of_mem (hU.mem_nhds hy) hright
  have hbd (y : M) (hy : y ∈ U) : MDifferentiableAt I 𝓘(ℝ, E) b y :=
    ((hb y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hfd (y : M) (hy : y ∈ U) := (hf ⟨b y, hbV hy⟩).mdifferentiableAt (by simp)
  have hD (y : M) (hy : y ∈ U) (v : TangentSpace I y) :
      (show F from mfderiv 𝓘(ℝ, E) I f (b y) (mfderiv I 𝓘(ℝ, E) b y v)) = v := by
    rw [← mfderiv_comp_apply y (hfd y hy) (hbd y hy), (hright' y hy).mfderiv_eq,
      mfderiv_id]
    rfl
  have hbl : IsLocalDiffeomorphOn I 𝓘(ℝ, E) ∞ b U := by
    intro y
    apply IsLocalDiffeomorphAt.of_comp_left (f := b) (e := f) (x := (y : M))
      (hf ⟨b y, hbV y.property⟩)
    · exact DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq
        (hright' y y.property) ((Diffeomorph.refl I M ∞).isLocalDiffeomorph y)
    · exact ((hb y y.property).contMDiffAt (hU.mem_nhds y.property)).continuousAt
  have hbm (y : M) (hy : y ∈ U) (v w : TangentSpace I y) :
      g.inner y v w = G.inner (b y) (mfderiv I 𝓘(ℝ, E) b y v)
        (mfderiv I 𝓘(ℝ, E) b y w) := by
    rw [hmetric (b y) (hbV hy)]
    change g.inner y v w = g.inner (f (b y))
      (show F from mfderiv 𝓘(ℝ, E) I f (b y) (mfderiv I 𝓘(ℝ, E) b y v))
      (show F from mfderiv 𝓘(ℝ, E) I f (b y) (mfderiv I 𝓘(ℝ, E) b y w))
    rw [hD y hy v, hD y hy w, show f (b y) = y from hright hy]
  have hrel : ∀ᶠ y in 𝓝 x, mfderiv I 𝓘(ℝ, E) b y (W y) = Z (b y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    apply (hf ⟨b y, hbV hy⟩).mfderivToContinuousLinearEquiv (by simp) |>.injective
    change (show F from mfderiv 𝓘(ℝ, E) I f (b y)
      (mfderiv I 𝓘(ℝ, E) b y (W y))) = mfderiv 𝓘(ℝ, E) I f (b y) (Z (b y))
    exact (hD y hy (W y)).trans (hproject y hy)
  have hd := mfderiv_leviCivita_of_related_fields g G hU hbl hbm hx
    ((hW x hx).contMDiffAt (hU.mem_nhds hx))
    (((hZ (b x) (hbV hx)).contMDiffAt (hV.mem_nhds (hbV hx))).mdifferentiableAt (by simp))
    hrel X
  rw [hbm x hx, hd]

end DifferentialGeometry.Geometry.Riemannian
