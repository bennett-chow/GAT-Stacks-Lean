import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.Cover
import RicciFlow.CheegerNaber2015.FourManifold.ShellScaling.Marked

/-! Marked unit collars inherited from one long quotient chart by literal radial dilation. -/
noncomputable section
open Set Manifold Metric Function
open scoped ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  {Q : RoundSphereQuotient V 3} {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {a b ε s : ℝ}
  {P : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}

/-- Recenter the length unit of a long chart at any inner scale. Its exact angular
coordinate and original points are retained by the returned partial diffeomorphism. -/
theorem IsInwardQuotientChart.marked_rescaled (H : IsInwardQuotientChart g p Q a b ε P)
    (hε : 0 < ε) (hsmall : ε ≤ 1 / 2) (hs : 0 < s) (ha : a < s / 2) (hb : 2 * s < b) :
    IsMarkedC1RoundShellApproximation Q (scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g)
      p (1/2) 2 (5*ε) (rescaledRoundShellMap Q P hs) := by
  let d (x : M) := (riemannianEDistOf g x p).toReal
  let G := scaleMetric (s⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hs)) g
  let A := roundShellDilation Q s hs
  have hscale (x : M) : (riemannianEDistOf G x p).toReal = d x / s := by
    dsimp only [G,d]
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hs.le),div_eq_inv_mul]
  have hmem (z : positiveRadius × Q.Q) (hz : z ∈ roundShell Q (1/2) 2) : A z ∈ P.source := by
    apply H.source
    change a < s*z.1.val ∧ s*z.1.val < b
    constructor
    · nlinarith only [ha,mul_le_mul_of_nonneg_left hz.1 hs.le]
    · nlinarith only [hb,mul_le_mul_of_nonneg_left hz.2 hs.le]
  constructor
  · refine ⟨fun z hz => ⟨trivial,hmem z hz⟩,?_,?_,?_⟩
    · intro z hz u v
      apply (H.metric.rescaled hs z hz u v).trans
      gcongr
      linarith
    · intro z hz
      change |(riemannianEDistOf G (P (A z)) p).toReal-z.1.val| < _
      rw [hscale]
      have hmark := H.radial _ (hmem z hz)
      change |d (P (A z))-s*z.1.val| ≤ ε*(s*z.1.val) at hmark
      have hrew : d (P (A z))/s-z.1.val = (d (P (A z))-s*z.1.val)/s := by field_simp
      rw [hrew,abs_div,abs_of_pos hs,div_lt_iff₀ hs]
      have hm := mul_le_mul_of_nonneg_left hz.2 (mul_nonneg hε.le hs.le)
      nlinarith [mul_pos hs hε]
    · intro y hy hy'
      change 1/2 ≤ (riemannianEDistOf G y p).toReal at hy
      change (riemannianEDistOf G y p).toReal ≤ 2 at hy'
      rw [hscale,le_div_iff₀ hs] at hy
      rw [hscale,div_le_iff₀ hs] at hy'
      have hyt : y ∈ P.target := H.capture ⟨by linarith,by linarith⟩
      refine ⟨⟨hyt,trivial⟩,?_⟩
      let t := (P.symm y).1.val
      have hp := H.radial _ (P.map_target hyt)
      rw [P.right_inv hyt] at hp
      change |d y-t| ≤ ε*t at hp
      have ht : 0 < t := (P.symm y).1.property
      have ht' : t ≤ 4*s := by
        nlinarith [(abs_le.mp hp).1,mul_le_mul_of_nonneg_right hsmall ht.le]
      change |s⁻¹*t-(riemannianEDistOf G y p).toReal| < _
      rw [hscale,←div_eq_inv_mul,←sub_div,abs_div,abs_of_pos hs,div_lt_iff₀ hs,abs_sub_comm]
      nlinarith [mul_le_mul_of_nonneg_left ht' hε.le,mul_pos hε hs]
  · intro x hx hx'
    have hx₀ : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hx)
    have hy := smul_ne_zero hs.ne' hx₀
    have hnorm : ‖s • x‖ = s*‖x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    have hps : roundShellCover Q (s • x) ∈ P.source := by
      apply H.source
      change a < (roundShellCover Q (s • x)).1.val ∧ (roundShellCover Q (s • x)).1.val < b
      rw [roundShellCover_radius Q _ hy,hnorm]
      exact ⟨by nlinarith only [ha,mul_le_mul_of_nonneg_left hx hs.le],
        by nlinarith only [hb,mul_le_mul_of_nonneg_left hx' hs.le]⟩
    obtain ⟨h₁,h₂⟩ := rescaledRoundShellMap_cartesian Q g P hs hx₀ hps
    have hjet := H.cartesian (s • x) hy hps
    let B := pullbackMetricCoefficients g (P ∘ roundShellCover Q)
    change ‖B (s • x)-cartesianFlatMetric‖ + ‖s • x‖*‖fderiv ℝ B (s • x)‖ ≤ ε at hjet
    rw [hnorm] at hjet
    refine ⟨h₁ ▸ lt_of_le_of_lt ((le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hs.le (norm_nonneg x)) (norm_nonneg _))).trans hjet) (by linarith),
      h₂.trans_lt ?_⟩
    have hj := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hs.le)
      (norm_nonneg (fderiv ℝ B (s • x)))
    nlinarith [norm_nonneg (B (s • x)-cartesianFlatMetric)]

end DifferentialGeometry.FourManifold
