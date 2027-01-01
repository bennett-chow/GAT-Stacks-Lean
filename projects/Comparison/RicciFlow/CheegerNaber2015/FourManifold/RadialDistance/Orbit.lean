import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.Isometry

/-! The exact local ambient orbit distance in canonical round quotient polar coordinates. -/
noncomputable section
open Set Manifold Metric Filter Function Metric.SplitCone
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => sphere (0 : V) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

/-- At every nonzero orbit the canonical smooth round cone distance agrees, for all nearby
pairs, with the original finite Euclidean orbit-space distance. -/
theorem exists_round_orbit_polar_distance (Q : RoundSphereQuotient V 3) [Fintype Q.ρ.range]
    (p : positiveRadius × Q.Q) : ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ z ∈ U,
      riemannianEDistOf (smoothConeMetric Q.gQuot) x z =
        edist (quotientRay Q x.1 x.2) (quotientRay Q z.1 z.2) := by
  let : CompactSpace Q.Q := Q.proj_surjective.compactSpace Q.proj_smooth.continuous
  let e := Diffeomorph.refl (𝓡 3) Q.Q ∞
  obtain ⟨q,rfl⟩ := rayCover_surjective Q e p
  let F := rayCover Q e
  let y (s : positiveRadius × S³) := s.1.val • s.2.val
  have hY : Continuous y := (continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)
  let R := q.1.val / (4 * (Fintype.card Q.ρ.range : ℝ))
  have hcard : 0 < (Fintype.card Q.ρ.range : ℝ) := by exact_mod_cast Fintype.card_pos
  have hR : 0 < R := div_pos q.1.property (by positivity)
  have hsep : 4 * R * (Fintype.card Q.ρ.range : ℝ) ≤ ‖y q‖ := by
    have hnorm : ‖y q‖ = q.1.val := by
      simp [y,norm_smul,abs_of_pos (show 0 < q.1.val from q.1.property)]
    rw [hnorm]; dsimp [R]; field_simp; rfl
  have hlocal := isLocalDiffeomorph_rayCover Q e
  obtain ⟨A,hA,hd⟩ := exists_local_distance_of_isometric_differential
    (smoothConeMetric (roundMetric (E := V) (n := 3))) (smoothConeMetric Q.gQuot) F hlocal
    (inner_rayCover Q e Q.gQuot (Diffeomorph.pullbackMetricCross_refl _)) q
  obtain ⟨B,hB,hp⟩ := exists_local_roundPolarFour_distance q
  let T := A ∩ B ∩ y ⁻¹' ball (y q) R
  have hT : T ∈ 𝓝 q := inter_mem (inter_mem hA hB)
    (hY.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hR))
  refine ⟨F '' T,hlocal.isOpenMap.image_mem_nhds hT,?_⟩
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  have hy (w : positiveRadius × S³) : quotientRay Q (F w).1 (F w).2 =
      orbitProjection Q.ρ.range (y w) := quotientRay_proj Q w.1 w.2
  rw [← hd s hs.1.1 t ht.1.1,hp s hs.1.2 t ht.1.2,hy,hy]
  rw [edist_dist,edist_dist]
  exact congrArg ENNReal.ofReal (dist_orbitProjection_eq_on_closedBall _ (deckRange_free Q) hsep
    (ball_subset_closedBall hs.2) (ball_subset_closedBall ht.2)).symm

end DifferentialGeometry.FourManifold
