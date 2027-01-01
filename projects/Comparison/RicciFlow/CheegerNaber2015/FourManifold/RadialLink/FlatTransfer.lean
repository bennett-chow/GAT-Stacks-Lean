import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenRestriction
import DifferentialGeometry.Topology.Manifold.ImmersionInterior
import DifferentialGeometry.Topology.Manifold.OpenSubtypeDifferential

/-! Local flatness across a differential isometry between possibly distinct model spaces. -/
noncomputable section
open Set Manifold TopologicalSpace Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Curvature
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M] [T2Space N]

/-- An equal-dimensional smooth map pulling the metric back on an open set also pulls
the curvature back there, using the actual derivative on the ambient domain. -/
theorem metricRm04_of_local_isometric_differential (g : SmoothRiemannianMetric I M)
    (q : SmoothRiemannianMetric J N) (U : Opens M) {φ : M → N} (hφ : ContMDiff I J ∞ φ)
    (hn : Module.finrank ℝ E = Module.finrank ℝ F)
    (hi : ∀ x ∈ U, ∀ v w, q.inner (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w) = g.inner x v w)
    (x : M) (hx : x ∈ U) (v w z t : TangentSpace I x) :
    metricRm04StandardAt g x v w z t = metricRm04StandardAt q (φ x)
      (mfderiv I J φ x v) (mfderiv I J φ x w) (mfderiv I J φ x z) (mfderiv I J φ x t) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let f := φ ∘ (Subtype.val : U → M)
  have hf : ContMDiff I J ∞ f := hφ.comp contMDiff_subtype_val
  have hd (x : U) : mfderiv I J f x = mfderiv I J φ x.val :=
    Topology.Manifold.mfderiv_restrict_open I J U φ hφ x
  have hl : IsLocalDiffeomorph I J ∞ f := fun x => by
    apply Topology.Manifold.isLocalDiffeomorphAt_of_isInteriorPoint_of_injective_mfderiv hf
      BoundarylessManifold.isInteriorPoint hn
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hne
    have hpos := g.pos x.val (v := u) hne
    change mfderiv I J f x u = 0 at hu
    rw [hd] at hu
    let u₀ : TangentSpace I x.val := u
    have h₀ : mfderiv I J φ x.val u₀ = 0 := hu
    have HH := hi x.val x.property u₀ u₀
    rw [h₀,map_zero] at HH
    exact (ne_of_gt hpos) HH.symm
  have hg : g.restrictOpen U = localPullMetric q f hl := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner,hd]
    exact (hi x.val x.property v w).symm
  let y : U := ⟨x,hx⟩
  have H := metricRm04StandardAt_restrictOpen g U y (v : E) (w : E) (z : E) (t : E)
  rw [hg,mfderiv_subtype_val] at H
  have Hd := metricRm04StandardAt_localPullMetric q f hl y (v : E) (w : E) (z : E) (t : E)
  rw [hd] at Hd
  exact H.symm.trans Hd

end DifferentialGeometry.FourManifold
