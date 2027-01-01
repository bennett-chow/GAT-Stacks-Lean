import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.RegularCore
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.Order

/-! The original rescaling at a terminal center and its strict angular group order decrease. -/

noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {hg : RiemannianMetricComplete g} {δ : ℝ} {a : M}

/-- The length unit in which the center-covering core has fixed radius sixteen and the incoming
marked collar has physical length twenty. -/
def TerminalBodySeed.unit (A : TerminalBodySeed g hg δ a) : ℝ := dyadicRadius A.last / 16

omit [T2Space (TangentBundle (𝓡 4) M)] in
theorem TerminalBodySeed.unit_pos (A : TerminalBodySeed g hg δ a) : 0 < A.unit :=
  div_pos (dyadicRadius_pos _) (by norm_num)

omit [T2Space (TangentBundle (𝓡 4) M)] in
theorem TerminalBodySeed.unit_le_one (A : TerminalBodySeed g hg δ a) : A.unit ≤ 1 := by
  have h : dyadicRadius A.last ≤ 1 := dyadicRadius_antitone (Nat.zero_le _)
  dsimp [unit]; linarith

def TerminalBodySeed.rescaled (A : TerminalBodySeed g hg δ a) : SmoothRiemannianMetric (𝓡 4) M :=
  scaleMetric (A.unit⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr A.unit_pos)) g

omit [T2Space (TangentBundle (𝓡 4) M)] in
theorem TerminalBodySeed.complete (A : TerminalBodySeed g hg δ a) :
    RiemannianMetricComplete A.rescaled := hg.scaleMetric _ _

omit [T2Space (TangentBundle (𝓡 4) M)] in
theorem TerminalBodySeed.normalized_distance (A : TerminalBodySeed g hg δ a) (x y : M) :
    (riemannianEDistOf A.rescaled x y).toReal = (riemannianEDistOf g x y).toReal / A.unit := by
  rw [rescaled, edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr A.unit_pos.le), div_eq_inv_mul]

omit [T2Space (TangentBundle (𝓡 4) M)] in
theorem TerminalBodySeed.rescaled_Ricci (A : TerminalBodySeed g hg δ a) (hδ : 0 ≤ δ)
    (hRic : ∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) (x : M) :
    Real.sqrt (normSq0S A.rescaled x 2 (metricRicciAt A.rescaled x)) ≤ 3 * δ := by
  rw [rescaled,metricRicci_norm_scale,inv_pow,inv_inv]
  exact (mul_le_mul_of_nonneg_left (hRic x) (sq_nonneg _)).trans
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ A.unit_pos.le A.unit_le_one))

/-- Original relocated child centers lie in the parent terminal test ball, and their genuine
order is strictly smaller. Whole-parent Vitali thinning is independent of this comparison. -/
theorem TerminalBodySeed.child_order (A : TerminalBodySeed g hg δ a) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hRic : ∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ)
    {z : M} (hz : z ∈ riemannianClosedBallOf A.rescaled A.center 16)
    (B : DeepBodySeed A.rescaled A.complete δ z) :
    (riemannianEDistOf A.rescaled B.center A.center).toReal < 17 ∧
      Nat.card B.model.Γ < Nat.card A.model.Γ := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := A.rescaled.toPseudoMetricSpace
  have hz' : dist A.center z ≤ 16 :=
    (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _) (by norm_num)).mp hz
  have h₁ := B.displacement
  change dist B.center z ≤ δ / 256 * dyadicRadius B.index at h₁
  have h₂ : dyadicRadius B.index ≤ 1 := dyadicRadius_antitone (Nat.zero_le _)
  have h₃ := mul_le_mul_of_nonneg_right hδ₁ (dyadicRadius_pos B.index).le
  have hnear : (riemannianEDistOf A.rescaled B.center A.center).toReal < 17 := by
    change dist B.center A.center < 17
    rw [dist_comm A.center z] at hz'
    nlinarith [dist_triangle B.center z A.center]
  have hR : RicciBoundedBelow g (-3*δ) := by
    simpa only [neg_mul] using ricciBoundedBelow_of_metricRicci_norm_le g (3*δ) hRic
  refine ⟨hnear,A.label.child_order_lt g hg hδ hδ₁ hR A.greatest ?_ A.unit_pos ?_ B.label⟩
  · rw [A.normalized_distance,div_lt_iff₀ A.unit_pos] at hnear
    change riemannianEDistOf g A.center B.center < ENNReal.ofReal (2*dyadicRadius A.last)
    rw [riemannianEDistOf_comm,← ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top _ _ _)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity [dyadicRadius_pos A.last])]
    dsimp only [unit] at hnear
    linarith [dyadicRadius_pos A.last]
  · dsimp [unit]; linarith [dyadicRadius_pos A.last]

/-- Original outer-shell regularity also controls every point of the incoming body collar
outside its central radius-sixteen selection ball, in precisely the same rescaled metric. -/
theorem exists_incoming_body_collar_radius {v : ℝ} (hv : 0 < v) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (hg : RiemannianMetricComplete g) (δ : ℝ) (a : M) (A : TerminalBodySeed g hg δ a),
      0 < δ → δ ≤ η → (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      HasFourVolumeLowerBound g v → ∀ y : M, 16 ≤ (riemannianEDistOf A.rescaled y A.center).toReal →
        (riemannianEDistOf A.rescaled y A.center).toReal ≤ 48 →
        HasEllipticChart A.rescaled (1 / 2) 2 y r := by
  obtain ⟨s,hs,σ,hσ,H⟩ := exists_elliptic_charts_on_body_seed_annuli hv
    zero_lt_one (show (3:ℝ) < 4 by norm_num)
  refine ⟨16*s,by positivity,σ/4,by positivity,?_⟩
  intro M _ _ _ _ _ _ _ g hg δ a A hδ hδσ hRic hV y hinner houter
  have hl := ricciBoundedBelow_of_metricRicci_norm_le g _ hRic
  have H' := A.label.neck_volume_pinching g hg hδ (by simpa only [neg_mul] using hl) A.greatest.1
  have hdepth := A.depth A.last A.greatest
  let R := dyadicRadius A.last
  have hR : 0 < R := dyadicRadius_pos _
  have hp := H' (R/4) (4*R) le_rfl (by linarith only [hR])
    (by dsimp only [R] at *; linarith)
  have hdrop : annularVolumeDrop g δ A.center R ≤ σ := by
    have hlower := logVolumeRatio_monotoneOn g hg hδ.le (by simpa [mul_neg] using hl) A.center
      (show 0 < R/4 by positivity) (show 0 < 4*R by positivity) (by linarith only [hR])
    change |logVolumeRatio g δ A.center (4*R)-logVolumeRatio g δ A.center (R/4)| ≤ σ
    rw [abs_of_nonneg (sub_nonneg.mpr hlower)]; linarith
  rw [A.normalized_distance, le_div_iff₀ A.unit_pos] at hinner
  rw [A.normalized_distance, div_le_iff₀ A.unit_pos] at houter
  have hh := H M g hg A.center δ R hδ.le (by linarith) hR (dyadicRadius_antitone (Nat.zero_le _))
    hRic hV hdrop y (by dsimp only [TerminalBodySeed.unit] at hinner; dsimp [R]; linarith)
    (by dsimp only [TerminalBodySeed.unit] at houter; dsimp [R]; linarith)
  have hx := hh.scaleMetric _ (inv_pos.mpr A.unit_pos)
  have he : A.unit⁻¹ * (s*R) = 16*s := by
    dsimp only [TerminalBodySeed.unit,R]
    field_simp [(dyadicRadius_pos A.last).ne']
  exact he ▸ hx

end DifferentialGeometry.FourManifold
