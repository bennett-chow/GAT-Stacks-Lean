import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Original.UniformModels
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Curvature.RicciLowerScaling

/-! Scale-independent smooth body models for original four-manifolds with Ricci bounded below. -/
noncomputable section
open Set Metric Manifold TopologicalSpace
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
universe u

/-- The finite smooth catalogue depends only on the normalized Ricci lower bound and the
ratio of the enclosing radius to the harmonic radius. The core and its positive scale are
arbitrary. The body diffeomorphism is for the original smooth structure. -/
theorem exists_scale_invariant_four_body_models {κ D : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D) :
    ∃ F : Finset SmoothFourBodyModel.{u},
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M), RiemannianMetricComplete g → ∀ (p : M) (K : Set M)
      (r : ℝ), 0 < r → Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g (3 * (-((κ / r) ^ 2))) →
      (∀ x ∈ K, ENNReal.ofReal r < harmonicRadius g x) → K ⊆ riemannianClosedBallOf g p (D * r) →
      ∃ P ∈ F, ∃ W : Opens M, bodyTube g K (r / 2) ⊆ W ∧ (W : Set M) ⊆ bodyTube g K r ∧
        Nonempty (W ≃ₘ⟮𝓡 4, 𝓡 4⟯ P.carrier) := by
  obtain ⟨F,hF⟩ := exists_uniform_four_body_models.{u} hκ hD zero_lt_one
  refine ⟨F,?_⟩
  intro M _ _ _ _ _ _ _ g hg p K r hr hRic hreg hbound
  let c := r⁻¹ ^ 2
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hr)
  let G := scaleMetric c hc g
  have hscale : Real.sqrt c = r⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hr.le)
  have hR : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow G (3 * (-(κ ^ 2))) := by
    have he : 3 * (-((κ/r)^2)) / c = 3 * (-(κ^2)) := by dsimp [c]; field_simp
    exact he ▸ hRic.scaleMetric c hc
  have hh (x : M) (hx : x ∈ K) : ENNReal.ofReal 1 < harmonicRadius G x := by
    have hlim := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)).ne'
      ENNReal.ofReal_ne_top (hreg x hx)
    rwa [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),inv_mul_cancel₀ hr.ne',
      ← harmonicRadius_scaleMetric g r⁻¹ (inv_pos.mpr hr) x] at hlim
  have hb := riemannianClosedBallOf_scaleMetric c hc g p (D*r)
  rw [hscale,show r⁻¹*(D*r) = D by field_simp] at hb
  have ht (t : ℝ) : bodyTube G K t = bodyTube g K (r*t) := by
    apply iUnion₂_congr
    intro x _
    have H := riemannianBallOf_scaleMetric c hc g x (r*t)
    rwa [hscale,inv_mul_cancel_left₀ hr.ne'] at H
  obtain ⟨P,hP,W,h₁,h₂,hd⟩ := hF M G (hg.scaleMetric c hc) p K hR hh (hb ▸ hbound)
  rw [ht,show r*(1/2) = r/2 by ring] at h₁
  rw [ht,mul_one] at h₂
  exact ⟨P,hP,W,h₁,h₂,hd⟩

end DifferentialGeometry.FourManifold
