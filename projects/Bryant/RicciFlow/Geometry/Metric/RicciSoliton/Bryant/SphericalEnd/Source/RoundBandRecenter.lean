/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.CylinderBuffers
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundBandCoordinates
import DifferentialGeometry.Geometry.Metric.CylinderRotation
import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction

/-! # Bounded recentering inside a physical whole-link cylinder chart -/
noncomputable section
open Set Function Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M]

/-- A point within controlled *ambient* distance of the image of the inner
part of a wide whole-link chart has a preimage in a fixed middle band. -/
theorem exists_mark_in_middle_band (h : SmoothRiemannianMetric (𝓡 3) RoundLink)
    (G : SmoothRiemannianMetric I₄ M) (F : PartialDiffeomorph Ic I₄ RoundCylinder M ∞)
    (q : RoundLink) {d s r b W L : ℝ} (hd : 0 ≤ d)
    (hdiam : ∀ x y, riemannianEDistOf h x y ≤ ENNReal.ofReal d)
    (hs : 0 < s) (hr : 2 * (d + s) < r) (hb : 12 * r < b) (hW : d + b < W)
    (hL : L ≤ 5 * r) (hL₀ : 0 ≤ L)
    (hsrc : univ ×ˢ Icc (-W) W ⊆ F.source)
    (hupper : ∀ x ∈ univ ×ˢ Icc (-W) W, ∀ v : TangentSpace Ic x,
      G.inner (F x) (mfderiv Ic I₄ F x v) (mfderiv Ic I₄ F x v) ≤
        2 ^ 2 * (cylinderMetric h).inner x v v)
    (hlower : ∀ x ∈ univ ×ˢ Icc (-W) W, ∀ v : TangentSpace Ic x,
      (cylinderMetric h).inner x v v ≤
        2 ^ 2 * G.inner (F x) (mfderiv Ic I₄ F x v) (mfderiv Ic I₄ F x v))
    (z : M) (hz : ∃ x ∈ (univ : Set RoundLink) ×ˢ Icc (-s) s,
      riemannianEDistOf G (F x) z ≤ ENNReal.ofReal L) :
    ∃ w ∈ (univ : Set RoundLink) ×ˢ Ioo (-b) b, F w = z := by
  obtain ⟨x,hx,hxz⟩ := hz
  obtain ⟨h₁,h₂,_⟩ := cylinder_bands_of_quadratic_bounds h G F q hd hdiam hs hr hb hW hsrc
    hupper hlower
  have hx' : riemannianEDistOf G (F (q,0)) (F x) < ENNReal.ofReal r :=
    h₁ (mem_image_of_mem F hx)
  apply h₂
  apply (riemannianEDistOf_triangle G _ (F x) _).trans_lt
  calc
    _ < ENNReal.ofReal r + ENNReal.ofReal L :=
      (add_le_add_right hxz _).trans_lt (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hx')
    _ ≤ ENNReal.ofReal (6*r) := by
      rw [← ENNReal.ofReal_add (by linarith : 0 ≤ r) hL₀]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Round rotations and axial translations preserve the shrinking metric at every
negative time, allowing a different recentering for every approximating chart. -/
theorem localPull_cylinderSliceMetric_motion (t : Set.Iio (0 : ℝ))
    (e : Euc 4 ≃ₗᵢ[ℝ] Euc 4) (a : ℝ) :
    localPullMetric (cylinderSliceMetric t) (roundCylinderDiffeomorph (n := 3) e a)
      (roundCylinderDiffeomorph (n := 3) e a).isLocalDiffeomorph = cylinderSliceMetric t := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner,cylinderSliceMetric_inner,cylinderSliceMetric_inner,
    roundCylinderDiffeomorph_mfderiv,roundCylinderDiffeomorph_mfderiv]
  exact congrArg (fun r : ℝ => (-4*(t : ℝ))*r + v.2*w.2)
    (roundInner_sphereDiffeo (n := 3) e x.1 v.1 w.1)

end BryantBlueprint.SphericalEnd
