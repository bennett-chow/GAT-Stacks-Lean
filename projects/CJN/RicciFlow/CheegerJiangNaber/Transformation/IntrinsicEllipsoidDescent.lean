/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.IntrinsicFamilyGrowth
import RicciFlow.CheegerJiangNaber.Transformation.EllipsoidDescentBudget
import RicciFlow.Analysis.LinearAlgebra.InverseEllipsoidTransitions

/-! Intrinsic admissible ellipsoid descent from actual nearby coordinate approximation. -/

noncomputable section
open Set Manifold Matrix WithLp
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A nearby center with a sufficiently accurate coordinate displacement
provides quarter-scale entry, unless its initial ellipsoid already covers the
point. All invoked matrices lie in their families' valid intervals. -/
theorem PositiveNormalizedSplittingFamily.initial_or_quarter_entry_of_coordinate_close_intrinsic
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {x y : M} {ρ₁ ρ₂ ε S b : ℝ}
    (F : PositiveNormalizedSplittingFamily g u x ρ₁ ε)
    (G : PositiveNormalizedSplittingFamily g u y ρ₂ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hS : 0 < S) (hS1 : S ≤ 1 / 4)
    (hρ₁ : ρ₁ ≤ S) (hρ₂ : ρ₂ ≤ 2 * S)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal S)
    (hsmallA : (Module.finrank ℝ E : ℝ) *
      (adjacentBallVolumeLoss (Module.finrank ℝ E) * ε) ≤ 1 / 2)
    (hsmallC : (Module.finrank ℝ E : ℝ) *
      (2 * (nearbyBallVolumeLoss (Module.finrank ℝ E) + 1) * ε) ≤ 1 / 2)
    (hbudget : ellipsoidDescentLoss (Module.finrank ℝ E) k ε * b < 1 / 4)
    (z w : EuclideanSpace ℝ (Fin k))
    (hdisplacement : ‖(F.matrix S).toEuclideanLin (w - z)‖ ≤ b * S) :
    w ∈ (G.matrix ρ₂).inverseEllipsoid z ρ₂ ∨
      (ρ₂ ≤ S / 4 ∧ w ∈ (G.matrix (S / 4)).inverseEllipsoid z (S / 4)) := by
  let a := adjacentTransitionConstant (Module.finrank ℝ E) * ε
  let η := nearbyTransitionConstant (Module.finrank ℝ E) * ε
  let L := (1 + a) * (8 : ℝ) ^ (a / Real.log 2)
  have hε := F.tolerance_pos
  have hC := adjacentTransitionConstant_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  have ha : 0 ≤ a := mul_nonneg hC.le hε.le
  have hη : 0 ≤ η := by
    have hc := gramTransitionConstant_nonneg (Module.finrank ℝ E)
    have hD := nearbyBallVolumeLoss_pos (Module.finrank ℝ E)
    dsimp [η, nearbyTransitionConstant]
    positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hS2 : 2 * S ≤ 1 := by linarith
  have hS' : S ≤ 1 := by linarith
  have hρ₁2 : ρ₁ ≤ 2 * S := by linarith
  have hUp := (F.norm_comparable_transitions_intrinsic hg hκ hκ1 hRic hkn
    hρ₁ (by linarith : S ≤ 2 * S) hS2 le_rfl hsmallA).2
  have hCross := (F.norm_overlapping_transitions_intrinsic hg hκ hκ1 hRic G hkn hρ₁2 hρ₂
    (by linarith : 2 * S ≤ 1 / 2)
    (hxy.trans (ENNReal.ofReal_le_ofReal (by linarith : S ≤ 2 * S)))
    hsmallC).2
  let t := max ρ₂ (S / 4)
  have hρt : ρ₂ ≤ t := le_max_left _ _
  have hqt : S / 4 ≤ t := le_max_right _ _
  have ht : 0 < t := G.radius_pos.trans_le hρt
  have ht2 : t ≤ 2 * S := max_le hρ₂ (by linarith)
  have ht1 : t ≤ 1 := ht2.trans hS2
  have hpow := (G.norm_transitions_le_power_intrinsic hg hκ hκ1 hRic hkn
    hρt ht2 hS2 hsmallA).1
  have hratio : (2 * S) / t ≤ 8 := (div_le_iff₀ ht).mpr (by linarith)
  have hpowle : ((2 * S) / t) ^ (a / Real.log 2) ≤ (8 : ℝ) ^ (a / Real.log 2) :=
    Real.rpow_le_rpow (by positivity) hratio
      (div_nonneg ha (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
  have hDown : ‖G.matrix t * (G.matrix (2 * S))⁻¹‖ ≤ L :=
    hpow.trans (mul_le_mul_of_nonneg_left hpowle (by linarith))
  have hUpV := Matrix.norm_toEuclideanLin_le_of_transition_error
    (F.matrix (2 * S)) (F.matrix S) (F.det_pos hρ₁ hS').ne' hUp (w - z)
  have hCrossV := Matrix.norm_toEuclideanLin_le_of_transition_error
    (G.matrix (2 * S)) (F.matrix (2 * S)) (F.det_pos hρ₁2 hS2).ne' hCross (w - z)
  have hDownV := Matrix.norm_toEuclideanLin_le_of_transition_norm
    (G.matrix t) (G.matrix (2 * S)) (G.det_pos hρ₂ hS2).ne' hDown (w - z)
  have hmem : w ∈ (G.matrix t).inverseEllipsoid z t := by
    apply (Matrix.mem_inverseEllipsoid_iff _ (G.det_pos hρt ht1).ne' z w t).mpr
    calc
      _ ≤ (k : ℝ) * L * ‖(G.matrix (2 * S)).toEuclideanLin (w - z)‖ := hDownV
      _ ≤ (k : ℝ) * L * ((1 + (k : ℝ) * η) *
          ((1 + (k : ℝ) * a) * (b * S))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg k) hL)
        exact hCrossV.trans (mul_le_mul_of_nonneg_left
          (hUpV.trans (mul_le_mul_of_nonneg_left hdisplacement (by positivity)))
          (by positivity))
      _ = ellipsoidDescentLoss (Module.finrank ℝ E) k ε * b * S := by
        dsimp [ellipsoidDescentLoss, L, a, η]
        ring
      _ < S / 4 := by
        nlinarith only [mul_lt_mul_of_pos_right hbudget hS]
      _ ≤ t := hqt
  rcases le_total ρ₂ (S / 4) with hq | hq
  · exact Or.inr ⟨hq, by simpa only [t, max_eq_right hq] using hmem⟩
  · exact Or.inl (by simpa only [t, max_eq_left hq] using hmem)

/-- The fixed CJN neck factor and explicit dimensional tolerance suffice for
admissible quarter-scale entry from an actual nearby coordinate approximation. -/
theorem PositiveNormalizedSplittingFamily.initial_or_quarter_entry_of_neck_close_intrinsic
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {x y : M} {ρ₁ ρ₂ ε S : ℝ}
    (F : PositiveNormalizedSplittingFamily g u x ρ₁ ε)
    (G : PositiveNormalizedSplittingFamily g u y ρ₂ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hS : 0 < S) (hS1 : S ≤ 1 / 4)
    (hρ₁ : ρ₁ ≤ S) (hρ₂ : ρ₂ ≤ 2 * S)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal S)
    (hsmall : ε ≤ ellipsoidDescentTolerance (Module.finrank ℝ E))
    (z w : EuclideanSpace ℝ (Fin k))
    (hdisplacement : ‖(F.matrix S).toEuclideanLin (w - z)‖ ≤
      (3 * (neckTau (Module.finrank ℝ E) : ℝ)) * S) :
    w ∈ (G.matrix ρ₂).inverseEllipsoid z ρ₂ ∨
      (ρ₂ ≤ S / 4 ∧ w ∈ (G.matrix (S / 4)).inverseEllipsoid z (S / 4)) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨hA, hC, _⟩ := ellipsoidDescentTolerance_budgets hn hkn F.tolerance_pos.le hsmall
  exact F.initial_or_quarter_entry_of_coordinate_close_intrinsic hg hκ hκ1 hRic G hkn hS hS1
    hρ₁ hρ₂ hxy hA hC
    (ellipsoidDescentLoss_mul_three_neckTau_lt hn hkn F.tolerance_pos.le hsmall)
    z w hdisplacement

end CheegerJiangNaber
