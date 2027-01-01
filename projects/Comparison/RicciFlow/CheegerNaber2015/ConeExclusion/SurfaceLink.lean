/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
import DifferentialGeometry.Geometry.Metric.Sphere.TwoDimensionalQuotient
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SimplyConnectedSpaceForm
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.DeckCovering
import DifferentialGeometry.Topology.ProjectiveSpace.SphereQuotient

/-! Classification of the smooth Einstein surface link used in Theorem 5.12. -/

noncomputable section

open Metric Manifold Set Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry

/-- The antipodal orbit quotient used in space form classification is the space of real lines
used in the Euler characteristic and bordism theorem. -/
def realProjectiveSpaceHomeomorphProjectivization (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    RealProjectiveSpace E ≃ₜ Projectivization ℝ E := by
  let f : C(sphere (0 : E) 1, RealProjectiveSpace E) :=
    ⟨realProjectiveSpaceQuotientMap, realProjectiveSpaceQuotientMap_isOpenQuotientMap.continuous⟩
  let g : C(sphere (0 : E) 1, Projectivization ℝ E) :=
    ⟨ProjectiveSpace.sphereProjection, ProjectiveSpace.continuous_sphereProjection⟩
  have hf : IsQuotientMap f := realProjectiveSpaceQuotientMap_isOpenQuotientMap.isQuotientMap
  have hg : IsQuotientMap g := ProjectiveSpace.isQuotientMap_sphereProjection
  have hker (x y : sphere (0 : E) 1) : Setoid.ker f x y ↔ Setoid.ker g x y := by
    change realProjectiveSpaceQuotientMap x = realProjectiveSpaceQuotientMap y ↔
      ProjectiveSpace.sphereProjection x = ProjectiveSpace.sphereProjection y
    rw [realProjectiveSpaceQuotientMap_eq_iff, ProjectiveSpace.sphereProjection_eq_iff]
    exact or_congr_right (Subtype.ext_iff (a1 := x) (a2 := -y)).symm
  exact (hf.homeomorph.symm.trans (Homeomorph.Quotient.congrRight hker)).trans hg.homeomorph

namespace Geometry

open Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In dimension two, the equation Ric = g gives sectional curvature exactly one,
including the alternating identity on linearly dependent vectors. -/
theorem unit_sectional_of_surface_ricci_eq_metric (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 2) (x : M)
    (hRic : ∀ v w : TangentSpace I x, ricciTensor g x v w = g.inner x v w)
    (a b : TangentSpace I x) :
    metricRm04StandardAt g x a b b a = g.inner x a a * g.inner x b b - g.inner x a b ^ 2 := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let v := (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u
  have hv : v ≠ 0 := by simpa [v] using hu
  have he := ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two g hdim x v v
  rw [hRic] at he
  have hhalf : metricScalarAt g x / 2 = 1 := by
    have h := g.pos x v hv
    nlinarith
  rw [metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two g hdim, hhalf, one_mul, g.symm x b a]
  ring

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : E₃) 1
private local instance : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩

/-- Once the projective link has been excluded, a compact connected Einstein surface with
Ric = g admits a global smooth isometry to the unit round two-sphere. -/
theorem exists_round_surface_isometry_of_not_projective [SigmaCompactSpace M]
    [CompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 2)
    (hRic : ∀ x : M, ∀ v w : TangentSpace I x, ricciTensor g x v w = g.inner x v w)
    (hbound : ¬ Nonempty (M ≃ₜ Projectivization ℝ E₃)) :
    ∃ e : M ≃ₘ⟮I, 𝓡 2⟯ S², ∀ x : M, ∀ v w : TangentSpace I x,
      (roundMetric (E := E₃) (n := 2)).inner (e x)
        (mfderiv I (𝓡 2) e x v) (mfderiv I (𝓡 2) e x w) = g.inner x v w := by
  have hsec := fun x v w => unit_sectional_of_surface_ricci_eq_metric g hdim x (hRic x) v w
  have hs : ∀ x, ∀ v w : TangentSpace I x, metricRm04StandardAt g x v w w v =
      1 * (g.inner x v v * g.inner x w w - g.inner x v w * g.inner x v w) := by
    simpa only [one_mul, pow_two] using hsec
  have hd :=
    homeomorphic_two_sphere_or_real_projective_plane_of_constant_positive_sectional_curvature
      inferInstance inferInstance inferInstance hdim g 1 zero_lt_one hs
  obtain ha | hb := hd
  · obtain ⟨a⟩ := ha
    let : SimplyConnectedSpace S² :=
      RoundSphereQuotient.simplyConnectedSpace_sphere_of_one_lt (n := 2) (by decide)
    let : SimplyConnectedSpace M := a.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance
    obtain ⟨e, he⟩ := exists_isometry_round_sphere_of_constant_positive_sectional_curvature
      (n := 2) (by decide) hdim g 1 zero_lt_one hs
    exact ⟨e, fun x v w => (he x v w).trans (one_mul _)⟩
  · obtain ⟨b⟩ := hb
    exact (hbound ⟨b.symm.trans (realProjectiveSpaceHomeomorphProjectivization E₃)⟩).elim

end Geometry
end DifferentialGeometry
