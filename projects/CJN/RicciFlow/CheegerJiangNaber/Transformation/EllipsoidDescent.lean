/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.CenteredFamilyGrowth
import RicciFlow.CheegerJiangNaber.Transformation.OverlappingTransitions
import RicciFlow.Analysis.LinearAlgebra.InverseEllipsoidTransitions

/-! An admissible quarter-scale ellipsoid entry from an actual nearby coordinate approximation. -/

noncomputable section
open Set Manifold Matrix WithLp
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers

/-- Explicit coordinate loss for going up one scale, changing center, then
descending by a factor at most eight inside the new family's valid interval. -/
def ellipsoidDescentLoss (n k : ℕ) (ε : ℝ) : ℝ :=
  let a := adjacentTransitionConstant n * ε
  let η := nearbyTransitionConstant n * ε
  (k : ℝ) * ((1 + a) * (8 : ℝ) ^ (a / Real.log 2)) *
    (1 + (k : ℝ) * η) * (1 + (k : ℝ) * a)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A nearby center with a sufficiently accurate coordinate displacement
provides quarter-scale entry, unless its initial ellipsoid already covers the
point. All invoked matrices lie in their families' valid intervals. -/
theorem PositiveNormalizedSplittingFamily.initial_or_quarter_entry_of_coordinate_close
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p x y : M} {R₀ δ ρ₁ ρ₂ ε S d b : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ₁ ε)
    (G : PositiveNormalizedSplittingFamily g u y ρ₂ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hS : 0 < S) (hS1 : S ≤ 1 / 4)
    (hρ₁ : ρ₁ ≤ S) (hρ₂ : ρ₂ ≤ 2 * S)
    (hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal S)
    (hd : 0 ≤ d) (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d)
    (hbuffer : d + 3 * S < R₀)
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
  have hbuffer2 : d + 2 * S < R₀ := by linarith
  have hUp := (F.norm_comparable_transitions_of_center_buffer hg hκ hκ1 hRic h hkn
    hρ₁ (by linarith : S ≤ 2 * S) hS2 le_rfl hd hxp hbuffer2 hsmallA).2
  have hCross := (F.norm_overlapping_transitions hg hκ hκ1 hRic h G hkn hρ₁2 hρ₂
    (by linarith : 2 * S ≤ 1 / 2)
    (hxy.trans (ENNReal.ofReal_le_ofReal (by linarith : S ≤ 2 * S)))
    hd hxp hbuffer2 hsmallC).2
  have hyp : riemannianEDistOf g y p ≤ ENNReal.ofReal (d + S) := by
    have hyx : riemannianEDistOf g y x ≤ ENNReal.ofReal S := by
      simpa only [riemannianEDistOf_comm] using hxy
    have ht := (riemannianEDistOf_triangle g y x p).trans (add_le_add hyx hxp)
    rw [ENNReal.ofReal_add hd hS.le]
    simpa only [add_comm] using ht
  let t := max ρ₂ (S / 4)
  have hρt : ρ₂ ≤ t := le_max_left _ _
  have hqt : S / 4 ≤ t := le_max_right _ _
  have ht : 0 < t := G.radius_pos.trans_le hρt
  have ht2 : t ≤ 2 * S := max_le hρ₂ (by linarith)
  have ht1 : t ≤ 1 := ht2.trans hS2
  have hpow := (G.norm_transitions_le_power_of_center_buffer hg hκ hκ1 hRic h hkn
    hρt ht2 hS2 (by positivity : 0 ≤ d + S) hyp (by linarith) hsmallA).1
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

end CheegerJiangNaber
