import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.OriginalContraction
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ContractionMass
import RicciFlow.CheegerNaber2015.CodimensionTwo.Noncollapse

/-! # Quantitative propagation of a radial volume deficit to every nested ball -/
noncomputable section
open Manifold MeasureTheory Set
open scoped ContDiff Manifold ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The mass discrepancy of the radial contraction of a smaller ball lies between zero
and the discrepancy of the whole ball, with the same curvature factor for both radii. -/
theorem radial_volume_deficit_nested (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    {q a r R : ℝ} (hq : 0 ≤ q) (ha : 0 < a) (ha₁ : a ≤ 1) (hrR : r ≤ R)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    let V := fun b => (riemannianVolumeMeasure I M g).real (riemannianBallOf g o b)
    let C := a⁻¹ ^ Module.finrank ℝ E * Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R)
    0 ≤ C * V (a * r) - V r ∧ C * V (a * r) - V r ≤ C * V (a * R) - V R := by
  intro V C
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I _
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let B := riemannianBallOf g o
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hB (b : ℝ) : B b = Metric.ball o b := by
    ext y
    change edist o y < ENNReal.ofReal b ↔ dist y o < b
    rw [edist_lt_ofReal, dist_comm]
  have hf (b : ℝ) : μ (B b) ≠ ⊤ := by rw [hB]; exact measure_ball_ne_top
  obtain ⟨P, hd, hm, hpush, _⟩ := exists_original_radial_contraction g hg hn o hq hRic
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _) (Real.exp_pos _).le
  have hpre : P a ⁻¹' B (a * r) = B r := by
    ext z
    change riemannianEDistOf g o (P a z) < ENNReal.ofReal (a * r) ↔
      riemannianEDistOf g o z < ENNReal.ofReal r
    have he : (riemannianEDistOf g o (P a z)).toReal = a * (riemannianEDistOf g o z).toReal :=
      hd _ ⟨ha.le, ha₁⟩ z
    rw [ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _),
      ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _), he,
      mul_lt_mul_iff_right₀ ha]
  have h₁ := hpush a ⟨ha, ha₁⟩ r (fun _ => 1) measurable_const
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at h₁
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf (a*r))) h₁
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
  have hcmp : a⁻¹ ^ Module.finrank ℝ E * Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r)
      ≤ C := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrR
        (by positivity))) (by positivity)
  have h₂ := measureReal_preimage_ge_of_contraction μ
    (S := B R) (T := B (a*R)) (V := B (a*r)) (hB R ▸ Metric.isOpen_ball.measurableSet)
    (hB _ ▸ Metric.isOpen_ball.measurableSet) (riemannianBallOf_mono g o
      (mul_le_mul_of_nonneg_left hrR ha.le)) (hf _) (hf _) (hm a) hC (hpush a ⟨ha, ha₁⟩ R)
  rw [hpre, inter_eq_right.mpr (riemannianBallOf_mono g o hrR)] at h₂
  change V R - C * (V (a*R) - V (a*r)) ≤ V r at h₂
  exact ⟨sub_nonneg.mpr (hle.trans (mul_le_mul_of_nonneg_right hcmp measureReal_nonneg)),
    by linarith⟩

end DifferentialGeometry
