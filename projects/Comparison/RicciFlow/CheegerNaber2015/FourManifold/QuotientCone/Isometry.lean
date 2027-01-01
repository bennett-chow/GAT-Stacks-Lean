/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.LiftedDistance
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.OrbitRays
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.OrbitGeodesics
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Distance.RadialExtension

/-! Exact isometry of the full original transverse cone with the Euclidean quotient. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone.SmoothAngularLink
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.FourManifold
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩
variable {n k : ℕ} {Z : Type*} [MetricSpace Z] [CompactSpace Z]

/-- Each positive original cone chart descends from an actual Euclidean quotient chart. -/
theorem exists_local_orbit_ray_distance (S : SmoothAngularLink n k 3 Z) (hn : n = k + 3 + 1)
    (Q : RoundSphereQuotient V₄ 3) [Fintype Q.ρ.range] :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q), Diffeomorph.pullbackMetricCross Q.gQuot e = S.linkMetric →
    ∀ p : positiveRadius × Z, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      dist (quotientRay Q a.1 (e a.2)) (quotientRay Q b.1 (e b.2)) =
        dist (transverseParameterRay a) (transverseParameterRay b) := by
  let := S.linkAtlas
  let := S.linkManifold
  intro e he p
  obtain ⟨q,rfl⟩ := rayCover_surjective Q e p
  let F := rayCover Q e
  let y (p : positiveRadius × S³) := p.1.val • p.2.val
  have hY : Continuous y := (continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)
  let ρ := q.1.val / (4 * (Fintype.card Q.ρ.range : ℝ))
  have hcard : 0 < (Fintype.card Q.ρ.range : ℝ) := by exact_mod_cast Fintype.card_pos
  have hρ : 0 < ρ := div_pos q.1.property (by positivity)
  have hsep : 4*ρ*(Fintype.card Q.ρ.range : ℝ) ≤ ‖y q‖ := by
    have hey : ‖y q‖ = q.1.val := by
      simp [y, norm_smul, abs_of_pos (show 0 < q.1.val from q.1.property)]
    rw [hey]; dsimp [ρ]; field_simp; rfl
  obtain ⟨A,hA,ha⟩ := S.exists_local_quotient_lift_distance hn Q e he q
  let B := A ∩ y ⁻¹' ball (y q) ρ
  have hB : B ∈ 𝓝 q := inter_mem hA (hY.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hρ))
  refine ⟨F '' B, (isLocalDiffeomorph_rayCover Q e).isOpenMap.image_mem_nhds hB, ?_⟩
  rintro _ ⟨a,ha',rfl⟩ _ ⟨b,hb',rfl⟩
  have heval (w : positiveRadius × S³) : quotientRay Q (F w).1 (e (F w).2) =
      orbitProjection Q.ρ.range (y w) := by
    change quotientRay Q w.1 (e (e.symm (Q.proj w.2))) = _
    rw [e.apply_symm_apply, quotientRay_proj]
  rw [heval,heval, ha _ ha'.1 _ hb'.1]
  exact dist_orbitProjection_eq_on_closedBall _ (deckRange_free Q) hsep
    (ball_subset_closedBall ha'.2) (ball_subset_closedBall hb'.2)

/-- The isometry includes the tip and matches each ray with the orbit of its Euclidean
polar lift; it compares the actual completed metric spaces. -/
theorem exists_transverse_orbit_isometry (S : SmoothAngularLink n k 3 Z) (hn : n = k + 3 + 1)
    (hgeo : ∀ a b : SplitCone k Z, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (Q : RoundSphereQuotient V₄ 3) [Fintype Q.ρ.range] :
    letI := S.linkAtlas
    letI := S.linkManifold
    ∀ (e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q), Diffeomorph.pullbackMetricCross Q.gQuot e = S.linkMetric →
      ∃ F : EuclideanCone Z ≃ᵢ euclideanOrbitSpace Q.ρ.range,
        F .vertex = orbitProjection Q.ρ.range 0 ∧
        ∀ (r : Ioi (0 : ℝ)) z, F (.ray r z) = quotientRay Q ⟨r.val,r.property⟩ (e z) := by
  let := S.linkAtlas
  let := S.linkManifold
  intro e he
  let i := puncturedConeHomeomorph (Z := Z)
  let j := puncturedOrbitHomeomorph Q e
  have hrad (a : positiveRadius × Z) :
      dist (j a).val (orbitProjection Q.ρ.range 0) = dist (i a).val EuclideanCone.vertex := by
    rw [puncturedOrbitHomeomorph_val, dist_quotientRay_origin]
    rfl
  obtain ⟨F, hF, hP⟩ := exists_isometryEquiv_of_common_punctured_coordinates
    EuclideanCone.vertex (orbitProjection Q.ρ.range 0) i j hrad
    (S.exists_local_orbit_ray_distance hn Q e he)
    (exists_factor_geodesics_of_L2_product (0 : EuclideanSpace ℝ (Fin k)) hgeo)
    (exists_orbit_geodesic Q.ρ.range)
  exact ⟨F,hF,fun r z => hP (⟨r.val,r.property⟩,z)⟩

end Metric.SplitCone.SmoothAngularLink
