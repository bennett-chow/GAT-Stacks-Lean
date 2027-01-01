import RicciFlow.CheegerNaber2015.FourManifold.Attaching.SmallLift
import RicciFlow.CheegerNaber2015.FourManifold.FlatAnnulus.Displacement

/-! Small lifts automatically preserve every actual deck action in the spherical quotient. -/
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.Topology.Manifold
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private theorem deck_orbit_separation (D : RoundSphereQuotient V 3) (γ δ : D.Γ)
    (hne : γ ≠ δ) (a : S) :
    1 ≤ (Nat.card D.Γ : ℝ) * dist (D.ρ γ a) (D.ρ δ a) := by
  let g := γ⁻¹ * δ
  have hfix (y : V) (hy : D.ρ g y = y) : y = 0 := by
    by_contra hn
    let z : S := ⟨‖y‖⁻¹ • y,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hn)⟩
    have hh : sphereDiffeo (n := 3) (D.ρ g) z = z := by
      apply Subtype.ext
      change D.ρ g (‖y‖⁻¹ • y) = ‖y‖⁻¹ • y
      rw [map_smul,hy]
    exact hne (inv_mul_eq_one.mp (D.action_free g z hh))
  have h := norm_le_order_mul_displacement (D.ρ g) (N := Nat.card D.Γ) Nat.card_pos
    (by rw [← map_pow,pow_card_eq_one',map_one]) hfix a
  rw [norm_eq_of_mem_sphere] at h
  convert h using 2
  rw [show D.ρ g = (D.ρ γ)⁻¹ * D.ρ δ by simp [g],← (D.ρ γ).dist_map (a : V)]
  change dist _ _ = dist _ ((D.ρ γ) ((D.ρ γ).symm (D.ρ δ a)))
  rw [(D.ρ γ).apply_symm_apply]

/-- A lift whose displacement is less than half the deck-orbit separation commutes with
all deck transformations. -/
theorem round_lift_centralizes_of_small (D : RoundSphereQuotient V 3)
    (f : D.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Q) (L : S ≃ₘ⟮𝓡 3, 𝓡 3⟯ S)
    (hp : ∀ z, f (D.proj z) = D.proj (L z)) (c : ℝ)
    (hc : 2 * (Nat.card D.Γ : ℝ) * c < 1) (hd : ∀ z : S, ‖(L z : V) - z‖ ≤ c) :
    ∀ γ z, L (sphereDiffeo (n := 3) (D.ρ γ) z) = sphereDiffeo (n := 3) (D.ρ γ) (L z) := by
  intro γ
  obtain ⟨δ,hδ⟩ := round_lift_deck_action D D L.continuous (fun z => (hp z).symm) γ
  suffices γ = δ by simpa only [this] using hδ
  by_contra hne
  let a : S := Classical.choice (NormedSpace.sphere_nonempty_rclike ℝ (r := (1 : ℝ)) zero_le_one)
  have h := deck_orbit_separation D γ δ hne a
  have h₁ : dist (D.ρ γ a) (D.ρ δ (L a)) ≤ c := by
    have hh := hd (sphereDiffeo (n := 3) (D.ρ γ) a)
    rw [hδ] at hh
    rw [dist_comm,dist_eq_norm]
    exact hh
  have h₂ : dist (D.ρ δ (L a)) (D.ρ δ a) ≤ c := by
    rw [(D.ρ δ).dist_map,dist_eq_norm]
    exact hd a
  have hle := (dist_triangle (D.ρ γ a) (D.ρ δ (L a)) (D.ρ δ a)).trans (add_le_add h₁ h₂)
  have hm := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (Nat.card D.Γ) : (0:ℝ) ≤ _)
  nlinarith

end DifferentialGeometry.FourManifold
