/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.EllipsoidDescent
import RicciFlow.CheegerJiangNaber.Necks.TauBounds

/-! Explicit dimensional tolerance and the actual fixed neck factor for ellipsoid descent. -/

noncomputable section
namespace CheegerJiangNaber

/-- The cross-center transition coefficient is positive in positive dimension. -/
theorem nearbyTransitionConstant_pos {n : ℕ} (hn : 0 < n) :
    0 < nearbyTransitionConstant n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hD := nearbyBallVolumeLoss_pos n
  unfold nearbyTransitionConstant gramTransitionConstant
  positivity

/-- A conservative explicit tolerance for the matrix portion of the covering descent. -/
def ellipsoidDescentTolerance (n : ℕ) : ℝ :=
  min (1 / (2 * ((n : ℝ) + 1) * adjacentBallVolumeLoss n))
    (min (1 / (4 * ((n : ℝ) + 1) * (nearbyBallVolumeLoss n + 1)))
      (min (1 / (((n : ℝ) + 1) * adjacentTransitionConstant n))
        (min (1 / (((n : ℝ) + 1) * nearbyTransitionConstant n))
          (Real.log 2 / adjacentTransitionConstant n))))

theorem ellipsoidDescentTolerance_pos {n : ℕ} (hn : 0 < n) :
    0 < ellipsoidDescentTolerance n := by
  have hA := adjacentBallVolumeLoss_pos n
  have hD := nearbyBallVolumeLoss_pos n
  have hC := adjacentTransitionConstant_pos hn
  have hN := nearbyTransitionConstant_pos hn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold ellipsoidDescentTolerance
  positivity

/-- The explicit error budgets bound the coordinate loss by a linear rank factor. -/
theorem ellipsoidDescentLoss_le {n k : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (ha1 : adjacentTransitionConstant n * ε ≤ 1)
    (hexp : adjacentTransitionConstant n * ε / Real.log 2 ≤ 1)
    (hka : (k : ℝ) * (adjacentTransitionConstant n * ε) ≤ 1)
    (hkη : (k : ℝ) * (nearbyTransitionConstant n * ε) ≤ 1) :
    ellipsoidDescentLoss n k ε ≤ 64 * (k : ℝ) := by
  have ha := mul_nonneg (adjacentTransitionConstant_pos hn).le hε
  have hη := mul_nonneg (nearbyTransitionConstant_pos hn).le hε
  have hpow : (8 : ℝ) ^ (adjacentTransitionConstant n * ε / Real.log 2) ≤ 8 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hexp
  dsimp only [ellipsoidDescentLoss]
  calc
    _ ≤ (k : ℝ) * (2 * 8) * 2 * 2 := by gcongr <;> linarith
    _ = _ := by ring

/-- The explicit tolerance supplies both comparison smallness requirements
and the final rank bound; no unspecified small-error choice is used. -/
theorem ellipsoidDescentTolerance_budgets {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ ellipsoidDescentTolerance n) :
    (n : ℝ) * (adjacentBallVolumeLoss n * ε) ≤ 1 / 2 ∧
    (n : ℝ) * (2 * (nearbyBallVolumeLoss n + 1) * ε) ≤ 1 / 2 ∧
    ellipsoidDescentLoss n k ε ≤ 64 * (k : ℝ) := by
  have hD := adjacentBallVolumeLoss_pos n
  have hN := nearbyBallVolumeLoss_pos n
  have hA := adjacentTransitionConstant_pos hn
  have hC := nearbyTransitionConstant_pos hn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ := hsmall.trans (min_le_left _ _)
  have htail := hsmall.trans (min_le_right _ _)
  have h₂ := htail.trans (min_le_left _ _)
  have htail₂ := htail.trans (min_le_right _ _)
  have h₃ := htail₂.trans (min_le_left _ _)
  have htail₃ := htail₂.trans (min_le_right _ _)
  have h₄ := htail₃.trans (min_le_left _ _)
  have h₅ := htail₃.trans (min_le_right _ _)
  have hb₁ := (le_div_iff₀ (by positivity :
    0 < 2 * ((n : ℝ) + 1) * adjacentBallVolumeLoss n)).mp h₁
  have hb₂ := (le_div_iff₀ (by positivity :
    0 < 4 * ((n : ℝ) + 1) * (nearbyBallVolumeLoss n + 1))).mp h₂
  have hb₃ := (le_div_iff₀ (by positivity :
    0 < ((n : ℝ) + 1) * adjacentTransitionConstant n)).mp h₃
  have hb₄ := (le_div_iff₀ (by positivity :
    0 < ((n : ℝ) + 1) * nearbyTransitionConstant n)).mp h₄
  have hb₅ := (le_div_iff₀ hA).mp h₅
  have ha : 0 ≤ adjacentTransitionConstant n * ε := mul_nonneg hA.le hε
  have hη : 0 ≤ nearbyTransitionConstant n * ε := mul_nonneg hC.le hε
  have hna : (n : ℝ) * (adjacentTransitionConstant n * ε) ≤ 1 := by nlinarith only [hb₃, ha]
  have hnη : (n : ℝ) * (nearbyTransitionConstant n * ε) ≤ 1 := by nlinarith only [hb₄, hη]
  have ha1 : adjacentTransitionConstant n * ε ≤ 1 := by
    nlinarith only [hb₃, mul_nonneg (Nat.cast_nonneg n) ha]
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hka := (mul_le_mul_of_nonneg_right hknR ha).trans hna
  have hkη := (mul_le_mul_of_nonneg_right hknR hη).trans hnη
  refine ⟨?_, ?_, ellipsoidDescentLoss_le hn hε ha1 ?_ hka hkη⟩
  · nlinarith only [hb₁, mul_nonneg hD.le hε]
  · nlinarith only [hb₂, mul_nonneg (by linarith : 0 ≤ nearbyBallVolumeLoss n + 1) hε]
  · exact (div_le_iff₀ hlog).mpr (by nlinarith only [hb₅])


/-- The paper's actual fixed neck factor satisfies the strict descent budget
once the explicit dimensional splitting tolerance is imposed. -/
theorem ellipsoidDescentLoss_mul_three_neckTau_lt {n k : ℕ}
    (hn : 0 < n) (hkn : k ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε ≤ ellipsoidDescentTolerance n) :
    ellipsoidDescentLoss n k ε * (3 * (neckTau n : ℝ)) < 1 / 4 := by
  have hbound := (ellipsoidDescentTolerance_budgets hn hkn hε hsmall).2.2
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  calc
    _ ≤ (64 * (k : ℝ)) * (3 * (neckTau n : ℝ)) :=
      mul_le_mul_of_nonneg_right hbound (by positivity)
    _ ≤ (64 * (n : ℝ)) * (3 * (neckTau n : ℝ)) := by gcongr
    _ = 192 * ((n : ℝ) * (neckTau n : ℝ)) := by ring
    _ < 192 * (1 / 1000 : ℝ) :=
      mul_lt_mul_of_pos_left (dimension_mul_neckTau_lt hn) (by norm_num)
    _ < 1 / 4 := by norm_num

open Set Manifold Matrix WithLp
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The fixed CJN neck factor and explicit dimensional tolerance suffice for
admissible quarter-scale entry from an actual nearby coordinate approximation. -/
theorem PositiveNormalizedSplittingFamily.initial_or_quarter_entry_of_neck_close
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p x y : M} {R₀ δ ρ₁ ρ₂ ε S d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ₁ ε)
    (G : PositiveNormalizedSplittingFamily g u y ρ₂ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hS : 0 < S) (hS1 : S ≤ 1 / 4)
    (hρ₁ : ρ₁ ≤ S) (hρ₂ : ρ₂ ≤ 2 * S)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal S)
    (hd : 0 ≤ d) (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d)
    (hbuffer : d + 3 * S < R₀)
    (hsmall : ε ≤ ellipsoidDescentTolerance (Module.finrank ℝ E))
    (z w : EuclideanSpace ℝ (Fin k))
    (hdisplacement : ‖(F.matrix S).toEuclideanLin (w - z)‖ ≤
      (3 * (neckTau (Module.finrank ℝ E) : ℝ)) * S) :
    w ∈ (G.matrix ρ₂).inverseEllipsoid z ρ₂ ∨
      (ρ₂ ≤ S / 4 ∧ w ∈ (G.matrix (S / 4)).inverseEllipsoid z (S / 4)) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨hA, hC, _⟩ := ellipsoidDescentTolerance_budgets hn hkn F.tolerance_pos.le hsmall
  exact F.initial_or_quarter_entry_of_coordinate_close hg hκ hκ1 hRic h G hkn hS hS1
    hρ₁ hρ₂ hxy hd hxp hbuffer hA hC
    (ellipsoidDescentLoss_mul_three_neckTau_lt hn hkn F.tolerance_pos.le hsmall)
    z w hdisplacement

end CheegerJiangNaber
