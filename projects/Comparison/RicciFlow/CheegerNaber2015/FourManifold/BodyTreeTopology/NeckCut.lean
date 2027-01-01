import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldNecks.RescaledRestriction
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCatalogue.OriginalEnd

/-! Cut a single original marked neck twice, retaining one angular variable along its cylinder. -/

noncomputable section
open Set Metric Manifold
open scoped ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  {Q : RoundSphereQuotient.{0, 0} V 3} {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
  {a b ε s : ℝ} {P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

private theorem edist_rescaled_length_unit (hs : 0 < s) (y : M) :
    (riemannianEDistOf (scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g) y p).toReal =
      (riemannianEDistOf g y p).toReal / s := by
  rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hs.le),div_eq_inv_mul]

/-- The clipped coordinate of the short end chart agrees with the clipped radial coordinate on
the entire long chart, including its plateaus beyond the short chart's normalized range. -/
theorem IsInwardQuotientChart.clipped_on_neck (H : IsInwardQuotientChart g p Q a b ε P)
    (hε : ε ≤ 1 / 64) (hs : 0 < s) {u : M → ℝ}
    (hu : IsBoundaryRadius Q (scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g) p
      (rescaledRoundShellMap Q P hs) u) (z : positiveRadius × Q.Q) (hz : z ∈ P.source) :
    u (P z) = collarRadiusProfile (z.1.val/s) := by
  let t := z.1.val/s
  have htz : t*s = z.1.val := div_mul_cancel₀ _ hs.ne'
  have ht : 0 < t := div_pos z.1.property hs
  let w : positiveRadius × Q.Q := (⟨t,ht⟩,z.2)
  have hw : roundShellDilation Q s hs w = z := by
    apply Prod.ext
    · apply Subtype.ext
      change s*t = z.1.val
      linarith
    · rfl
  obtain ⟨hl,hr⟩ := abs_le.mp (H.radial z hz)
  have hsmall := mul_le_mul_of_nonneg_right hε z.1.property.le
  rcases lt_or_ge t (1/2) with ht₁ | ht₁
  · rw [hu.inside,collarRadiusProfile_low (show z.1.val/s ≤ 5/4 by change t ≤ _; linarith)]
    rw [edist_rescaled_length_unit hs,div_le_iff₀ hs]
    have h := mul_lt_mul_of_pos_right ht₁ hs
    linarith
  rcases le_or_gt t 2 with ht₂ | ht₂
  · have hmem : w ∈ roundShell Q (1/2) 2 := ⟨ht₁,ht₂⟩
    have he := hu.model w hmem
    change u (P (roundShellDilation Q s hs w)) = collarRadiusProfile t at he
    rwa [hw] at he
  · rw [hu.outside,collarRadiusProfile_high (show 7/4 ≤ z.1.val/s by change _ ≤ t; linarith)]
    rw [edist_rescaled_length_unit hs,le_div_iff₀ hs]
    have h := mul_lt_mul_of_pos_right ht₂ hs
    linarith

/-- The closed region between the original inward and outward body cuts is exactly the image
of a closed product cylinder under their common neck map. -/
theorem IsInwardQuotientChart.region_between_cuts (H : IsInwardQuotientChart g p Q a b ε P)
    (hε : ε ≤ 1 / 64) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (ha : a < s₁ / 2) (hb : 2 * s₂ < b) {u₁ u₂ : M → ℝ}
    (h₁ : IsBoundaryRadius Q (scaleMetric (s₁⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs₁)) g) p
      (rescaledRoundShellMap Q P hs₁) u₁)
    (h₂ : IsBoundaryRadius Q (scaleMetric (s₂⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs₂)) g) p
      (rescaledRoundShellMap Q P hs₂) u₂) {c : ℝ} (hc : c ∈ Ioo (11 / 8 : ℝ) (13 / 8)) :
    {y : M | c ≤ u₁ y ∧ u₂ y ≤ c} =
      P '' {z : positiveRadius × Q.Q | c * s₁ ≤ z.1.val ∧ z.1.val ≤ c * s₂} := by
  obtain ⟨hc₁,hc₂⟩ := hc
  have htest (w : ℝ) := collarRadiusProfile_compare ⟨hc₁,hc₂⟩ w
  have hge (w : ℝ) : c ≤ collarRadiusProfile w ↔ c ≤ w := by
    simpa only [not_lt] using (htest w).1.not
  have hle (w : ℝ) : collarRadiusProfile w ≤ c ↔ w ≤ c := by
    rw [le_iff_lt_or_eq,(htest w).1,(htest w).2,← le_iff_lt_or_eq]
  ext y
  constructor
  · rintro ⟨hyi,hyo⟩
    have hi : 9/8 < (riemannianEDistOf g y p).toReal/s₁ := by
      by_contra! h
      rw [← edist_rescaled_length_unit hs₁] at h
      rw [h₁.inside y h] at hyi
      linarith
    have ho : (riemannianEDistOf g y p).toReal/s₂ < 15/8 := by
      by_contra! h
      rw [← edist_rescaled_length_unit hs₂] at h
      rw [h₂.outside y h] at hyo
      linarith
    have hy : y ∈ P.target := H.capture ⟨by linarith [(lt_div_iff₀ hs₁).mp hi],
      by linarith [(div_lt_iff₀ hs₂).mp ho]⟩
    let z := P.symm y
    have hz : z ∈ P.source := P.map_target hy
    have hzy : P z = y := P.right_inv hy
    rw [← hzy,H.clipped_on_neck hε hs₁ h₁ z hz] at hyi
    rw [← hzy,H.clipped_on_neck hε hs₂ h₂ z hz] at hyo
    exact ⟨z,⟨(le_div_iff₀ hs₁).mp ((hge _).mp hyi),
      (div_le_iff₀ hs₂).mp ((hle _).mp hyo)⟩,hzy⟩
  · rintro ⟨z,⟨hzi,hzo⟩,rfl⟩
    have hz : z ∈ P.source := H.source ⟨by nlinarith [mul_lt_mul_of_pos_right hc₁ hs₁],
      by nlinarith [mul_lt_mul_of_pos_right hc₂ hs₂]⟩
    exact ⟨(H.clipped_on_neck hε hs₁ h₁ z hz).symm ▸ (hge _).mpr ((le_div_iff₀ hs₁).mpr hzi),
      (H.clipped_on_neck hε hs₂ h₂ z hz).symm ▸ (hle _).mpr ((div_le_iff₀ hs₂).mpr hzo)⟩

end DifferentialGeometry.FourManifold
