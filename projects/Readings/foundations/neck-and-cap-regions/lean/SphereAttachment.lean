/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SphereDiffeomorphismIsotopyConnected
import DifferentialGeometry.Analysis.ODE.Flow.Planar.PlanarEscape
import DifferentialGeometry.Analysis.ODE.Flow.Planar.SquareExitTime
import DifferentialGeometry.Topology.Manifold.RelativeSquareIsotopy
import DifferentialGeometry.Topology.Manifold.CompactPlanarIsotopy
import DifferentialGeometry.Topology.Diffeomorph.SphereExtension

/-! # Straightening an oriented sphere gluing in Chapter 15 -/

noncomputable section
open Set Filter Metric Manifold
open DifferentialGeometry.Topology.Manifold
open scoped ContDiff Manifold

namespace RicciFlow.Topology.SphereAttachment

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

-- BEGIN READER sphere_isotopy
theorem sphere_isotopy (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)
    (hf : f.preservesOrientation (DifferentialGeometry.sphereOrientation 2 (by decide))
      (DifferentialGeometry.sphereOrientation 2 (by decide))) :
    DifferentialGeometry.Topology.SphereDiffeomorphIsotopicToIdentity f := by
  exact DifferentialGeometry.Topology.Manifold.smaleMunkresSphereIsotopy_holds f hf
-- END READER sphere_isotopy

-- BEGIN READER escape_compact
theorem escape_compact
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    {K : Set ℂ} (hK : IsCompact K) (z : ℂ) :
    ∀ᶠ t in atTop, φ t z ∉ K := by
  exact DifferentialGeometry.Analysis.eventually_not_mem_isCompact
    φ hv hnz hderiv hK z
-- END READER escape_compact

-- BEGIN READER exit_time
theorem exit_time
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {v : P × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : P → _root_.Flow ℝ ℂ)
    (hφ : ContDiff ℝ ∞ (fun q : P × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2))
    {ζ : P → ℂ} (hζ : ContDiff ℝ ∞ ζ) {S : Set P}
    (hnz : ∀ p ∈ S, ∀ z, v (p, z) ≠ 0)
    (hderiv : ∀ p ∈ S, ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ S, ∀ z : ℂ,
      z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v (p, z) = 1)
    (hinit : ∀ p ∈ S, (ζ p).re ∈ Ico 0 1 ∧ (ζ p).im ∈ Icc 0 1) :
    ∃ τ : P → ℝ, ContDiffOn ℝ ∞ τ S ∧
      (∀ p ∈ S, 0 < τ p) ∧
      (∀ p ∈ S, (φ p (τ p) (ζ p)).re = 1) ∧
      (∀ p ∈ S, ∀ t, (φ p t (ζ p)).re = 1 → t = τ p) ∧
      ∀ p ∈ S, ∀ s : ℝ, 0 ≤ s →
        φ p (τ p + s) (ζ p) = φ p (τ p) (ζ p) + s • (1 : ℂ) := by
  exact DifferentialGeometry.Analysis.exists_smooth_square_exitTime
    hv φ hφ hζ hnz hderiv hfixed hinit
-- END READER exit_time

-- BEGIN READER straighten_square
theorem straighten_square
    (f : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞) {δ : ℝ} (hδ : 0 < δ)
    (hfixed : ∀ z : ℂ, z.re ≤ δ ∨ 1 - δ ≤ z.re ∨ z.im ≤ δ ∨ 1 - δ ≤ z.im → f z = z) :
    ∃ H : ℝ → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ H q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (H q.1).symm q.2) ∧
      H 0 = f ∧ H 1 = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ ∧
      (∀ p, HasCompactSupport (fun z ↦ H p z - z)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ p z,
        z.re ≤ ε ∨ 1 - ε ≤ z.re ∨ z.im ≤ ε ∨ 1 - ε ≤ z.im → H p z = z := by
  exact DifferentialGeometry.Topology.Manifold.exists_relative_square_isotopy
    f hδ hfixed
-- END READER straighten_square

-- BEGIN READER straighten_plane
theorem straighten_plane
    (f : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞)
    (hf : HasCompactSupport (fun z ↦ f z - z)) :
    ∃ H : ℝ → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ H q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (H q.1).symm q.2) ∧
      H 0 = f ∧ H 1 = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞ ∧
      ∃ K : Set ℂ, IsCompact K ∧ ∀ p z, z ∉ K → H p z = z ∧ (H p).symm z = z := by
  exact DifferentialGeometry.Topology.Manifold.exists_compactly_supported_planar_isotopy
    f hf
-- END READER straighten_plane

-- BEGIN READER extend_on_a_collar
theorem extend_on_a_collar
    (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) :
    ∃ D : E3 ≃ₘ[ℝ] E3, (∀ x, ‖D x‖ = ‖x‖) ∧
      ∀ (z : S2) (r : ℝ), r ∈ Icc (1 / 2 : ℝ) (3 / 2) →
        D (r • (z : E3)) = r • (f z : E3) := by
  exact exists_norm_preserving_diffeomorph_extension_sphere_collar
    f
-- END READER extend_on_a_collar


-- BEGIN READER antipodal_obstruction
theorem antipodal_obstruction :
    ¬ DifferentialGeometry.Topology.SphereDiffeomorphIsotopicToIdentity
      (DifferentialGeometry.Topology.Manifold.sphereAntipodalDiffeomorph
        (E := E3) (n := 2)) := by
  exact DifferentialGeometry.Topology.Manifold.sphereAntipodalDiffeomorph_not_isotopicToIdentity
-- END READER antipodal_obstruction

end RicciFlow.Topology.SphereAttachment
