import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCatalogue.Patterns
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCatalogue.Normalize

/-! A scale-invariant relative catalogue for bounded end patterns. -/
noncomputable section
open Set Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
open DifferentialGeometry.Topology.Morse
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I" => bodyMorseCoordinates 4

set_option maxHeartbeats 1600000 in
-- The manifold and its boundary chart instances depend on both the end pattern and its body.
/-- Body-dependent scales are allowed. The inputs are relative neck scales, the original
Ricci lower bound in the corresponding units and an original harmonic-radius bound on the
buffered cut. The actual boundary embeddings and cut sets are preserved through rescaling. -/
theorem exists_scale_invariant_collared_body_catalogue {K : Type} [Finite K]
    (Q : K → RoundSphereQuotient.{0, 0} V 3) (N : ℕ) (A : FourBodyEndPattern K N → Type*)
    (M : (b : FourBodyEndPattern K N) → A b → Type)
    [∀ b i, TopologicalSpace (M b i)] [∀ b i, ChartedSpace V (M b i)]
    [∀ b i, IsManifold (𝓡 4) ∞ (M b i)] [∀ b i, T2Space (M b i)]
    [∀ b i, T2Space (TangentBundle (𝓡 4) (M b i))] [∀ b i, SigmaCompactSpace (M b i)]
    [∀ b i, ConnectedSpace (M b i)] (g : ∀ b i, SmoothRiemannianMetric (𝓡 4) (M b i))
    (hg : ∀ b i, RiemannianMetricComplete (g b i)) (p : ∀ b i, M b i)
    (h : ∀ b (i : A b) (j : Fin b.1.val), FixedModelBodyEnd (g b i) (Q (b.2 j).1))
    (r : ∀ b, A b → ℝ) (hr : ∀ b i, 0 < r b i) {κ R a₀ a₁ : ℝ}
    (hκ : 0 ≤ κ) (hR : 0 ≤ R) (ha₀ : 0 < a₀)
    (hRic : ∀ b i, Riemannian.BonnetMyers.RicciBoundedBelow (g b i) (3 * (-((κ / r b i) ^ 2))))
    (hlo : ∀ b i j, a₀ ≤ (h b i j).scale * r b i)
    (hup : ∀ b i j, (h b i j).scale * r b i ≤ a₁) :
    let ends b i j := (h b i j).central (b.2 j).2
    let f b i := jointBodyCut fun j => (ends b i j).face
    let body b i := {z | f b i z ≤ 3 / 32}
    (∀ b i, Pairwise fun j k => Disjoint (ends b i j).endRegion (ends b i k).endRegion) →
    (∀ b i, (body b i).Nonempty) →
    (∀ b i z, z ∈ body b i → ENNReal.ofReal (r b i) < harmonicRadius (g b i) z) →
    (∀ b i, body b i ⊆ riemannianClosedBallOf (g b i) (p b i) (R * r b i)) →
    ∃ (hf : ∀ b i, ContMDiff I 𝓘(ℝ) ∞ (f b i))
      (hreg : ∀ b i z, f b i z = 0 → ¬ IsCriticalPointAt I (f b i) z),
      (∀ b i, IsCompact {z | f b i z ≤ 0}) ∧
      ∃ S : Finset ((b : FourBodyEndPattern K N) × A b), ∀ b i, ∃ j : A b, ⟨b,j⟩ ∈ S ∧
        EquivalentCollaredFourBodyCuts (ends b i) (ends b j) (fun _ => Equiv.refl _)
          (hf b i) (hf b j) (hreg b i) (hreg b j) := by
  intro ends f body hs hne hreg hbound
  let c b i := (r b i)⁻¹ ^ 2
  have hc b i : 0 < c b i := sq_pos_of_pos (inv_pos.mpr (hr b i))
  let G b i := scaleMetric (c b i) (hc b i) (g b i)
  let h' b i j := (h b i j).normalize (hr b i)
  have hRic' b i : Riemannian.BonnetMyers.RicciBoundedBelow (G b i) (3 * (-(κ ^ 2))) := by
    have he : 3 * (-((κ/r b i)^2)) / c b i = 3 * (-(κ^2)) := by
      dsimp [c]; field_simp [(hr b i).ne']
    exact he ▸ (hRic b i).scaleMetric _ (hc b i)
  have hreg' b i z (hz : z ∈ body b i) : ENNReal.ofReal 1 < harmonicRadius (G b i) z := by
    have H := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hr b i))).ne'
      ENNReal.ofReal_ne_top (hreg b i z hz)
    rwa [← ENNReal.ofReal_mul (inv_nonneg.mpr (hr b i).le),inv_mul_cancel₀ (hr b i).ne',
      ← harmonicRadius_scaleMetric (g b i) (r b i)⁻¹ (inv_pos.mpr (hr b i)) z] at H
  have hbound' b i : body b i ⊆ riemannianClosedBallOf (G b i) (p b i) R := by
    have H := riemannianClosedBallOf_scaleMetric (c b i) (hc b i) (g b i) (p b i) (R*r b i)
    rw [show Real.sqrt (c b i) = (r b i)⁻¹ from Real.sqrt_sq (inv_nonneg.mpr (hr b i).le),
      show (r b i)⁻¹*(R*r b i) = R by field_simp [(hr b i).ne']] at H
    exact H ▸ hbound b i
  apply exists_finite_collared_catalogue_of_bounded_ends Q N A M G
    (fun b i => (hg b i).scaleMetric _ (hc b i)) p h' hκ hR zero_lt_one ha₀ hRic' hlo hup
    _ hne hreg' hbound'
  intro b i j k hjk
  change Disjoint (((h b i j).normalize (hr b i)).central _).endRegion
    (((h b i k).normalize (hr b i)).central _).endRegion
  rw [FixedModelBodyEnd.normalize_endRegion,FixedModelBodyEnd.normalize_endRegion]
  exact hs b i hjk

end DifferentialGeometry.FourManifold
