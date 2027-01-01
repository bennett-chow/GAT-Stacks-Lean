/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PoissonAverage
import RicciFlow.Geometry.Comparison.MovingBallAverages

/-! The actual 20r-to-10r Poisson coordinate energy transfer. The separation
hypothesis remains explicit: it must later be obtained from the geometric
configuration. Poisson existence and the enlarged-domain estimate are not assumed
proved by this reduction. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Explicit volume loss in the 20r-to-10r transfer; the centers move by at most r. -/
def poissonTransferVolumeLoss (n : ℕ) (δ r : ℝ) : ℝ :=
  Real.exp (21 * ((n : ℝ) - 1) * (δ * r)) * (21 / 10 : ℝ) ^ n

omit [NeZero (Module.finrank ℝ E)] in
/-- The volume loss is independent of scale when the curvature-scale product is bounded. -/
theorem poissonTransferVolumeLoss_le {n : ℕ} (hn : 1 ≤ n) {δ r : ℝ} (hδr : δ * r ≤ 1) :
    poissonTransferVolumeLoss n δ r ≤ Real.exp (21 * ((n : ℝ) - 1)) * (21 / 10 : ℝ) ^ n := by
  unfold poissonTransferVolumeLoss
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_of_le_one_right (by positivity) hδr

/-- The normalized energy estimate on B10r from two actual B20r Poisson inputs.
The coordinate uses the actual intrinsic distance between the two vertices.
No independence-to-separation or Poisson existence claim is hidden here. -/
theorem poisson_coordinate_energy_on_ball (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ r α : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) (hα : 0 < α)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (x z₀ z₁ : M) (hz₀ : z₀ ∈ riemannianBallOf g x r)
    (hz₁ : z₁ ∈ riemannianBallOf g x r)
    (hsep : α * r ≤ (riemannianEDistOf g z₀ z₁).toReal)
    {h₀ h₁ : M → ℝ}
    (h₀s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₀ (riemannianBallOf g z₀ (20 * r)))
    (h₁s : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h₁ (riemannianBallOf g z₁ (20 * r)))
    {e₀ e₁ : ℝ≥0∞}
    (he₀ : (∫⁻ y, ENNReal.ofReal (sharpPoissonEnergy g (Module.finrank ℝ E) δ h₀ y)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z₀ (20 * r)]) ≤ e₀)
    (he₁ : (∫⁻ y, ENNReal.ofReal (sharpPoissonEnergy g (Module.finrank ℝ E) δ h₁ y)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g z₁ (20 * r)]) ≤ e₁) :
    ENNReal.ofReal (r ^ 2) *
      (∫⁻ y, ENNReal.ofReal (sharpScalarEnergy g (Module.finrank ℝ E) δ
        (poissonDifferenceCoordinate h₀ h₁ (riemannianEDistOf g z₀ z₁).toReal) y)
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (10 * r)]) ≤
      ENNReal.ofReal ((2 * α ^ 2)⁻¹) *
        ENNReal.ofReal (poissonTransferVolumeLoss (Module.finrank ℝ E) δ r) * (e₁ + e₀) := by
  let μ := riemannianVolumeMeasure I M g
  let n := Module.finrank ℝ E
  let d := (riemannianEDistOf g z₀ z₁).toReal
  let S := riemannianBallOf g x (10 * r)
  let D := ENNReal.ofReal (poissonTransferVolumeLoss n δ r)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hd : 0 < d := (mul_pos hα hr).trans_le hsep
  have hs : IsOpen S := isOpen_lt (continuous_riemannianEDist g x) continuous_const
  have hsub (z : M) (hz : z ∈ riemannianBallOf g x r) :
      S ⊆ riemannianBallOf g z (20 * r) := by
    intro y hy
    have hzx : riemannianEDistOf g z x ≤ ENNReal.ofReal r := by
      simpa only [riemannianEDistOf_comm] using
        (show riemannianEDistOf g x z < ENNReal.ofReal r from hz).le
    have ht := (riemannianEDistOf_triangle g z x y).trans_lt
      (ENNReal.add_lt_add_of_le_of_lt
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hzx) hzx hy)
    have ht' : riemannianEDistOf g z y < ENNReal.ofReal (r + 10 * r) := by
      simpa only [ENNReal.ofReal_add hr.le (by positivity : 0 ≤ 10 * r)] using ht
    exact ht'.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have htransfer (z : M) (hz : z ∈ riemannianBallOf g x r) (F : M → ℝ≥0∞) :
      (∫⁻ y, F y ∂μ[|S]) ≤ D *
        (∫⁻ y, F y ∂μ[|riemannianBallOf g z (20 * r)]) := by
    have hh := moving_ball_average_le_scaledRicci_power g hg hδ hRic x z hr.le
      (by positivity : 0 < 10 * r) (show riemannianEDistOf g x z ≤ ENNReal.ofReal r from
        (show riemannianEDistOf g x z < ENNReal.ofReal r from hz).le)
      (by linarith : r + 10 * r ≤ 20 * r) F
    have hquot : (r + 20 * r) / (10 * r) = (21 / 10 : ℝ) := by field_simp; ring
    have hexp : δ * ((n : ℝ) - 1) * (r + 20 * r) =
        21 * ((n : ℝ) - 1) * (δ * r) := by ring
    dsimp only [n] at hexp
    simpa only [hquot, hexp, D, poissonTransferVolumeLoss] using hh
  have hb := average_sharpEnergy_poissonDifferenceCoordinate_le_budget g hn δ hRic
    hs hs.measurableSet (Subset.refl S) (h₀s.mono (hsub z₀ hz₀))
    (h₁s.mono (hsub z₁ hz₁)) μ hd
    ((htransfer z₀ hz₀ _).trans (mul_le_mul' le_rfl he₀))
    ((htransfer z₁ hz₁ _).trans (mul_le_mul' le_rfl he₁))
  have hcoeff : r ^ 2 * (2 * d ^ 2)⁻¹ ≤ (2 * α ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh : (α * r) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hsep 2
    nlinarith
  calc
    _ ≤ ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal ((2 * d ^ 2)⁻¹) * (D * e₁ + D * e₀)) :=
      mul_le_mul' le_rfl hb
    _ = ENNReal.ofReal (r ^ 2 * (2 * d ^ 2)⁻¹) * D * (e₁ + e₀) := by
      rw [ENNReal.ofReal_mul (sq_nonneg r)]
      ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff) le_rfl) le_rfl

end CheegerJiangNaber
