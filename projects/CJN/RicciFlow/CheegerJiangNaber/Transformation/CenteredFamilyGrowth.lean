/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Transformation.CenteredTransitions
import RicciFlow.Analysis.LinearAlgebra.OrderedMatrixProducts
import RicciFlow.Analysis.Series.DyadicPowerGrowth

/-! Correctly ordered scale growth at arbitrary buffered family centers. -/

noncomputable section
open Manifold Matrix
open scoped Manifold ContDiff ENNReal Matrix.Norms.Operator
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Dyadic growth at a buffered family center. Every intermediate scale is
inside both the family interval and the original map's smooth domain. -/
theorem PositiveNormalizedSplittingFamily.norm_dyadic_transitions_of_center_buffer
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {δ r ε R R₀ d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x r ε)
    (hkn : k ≤ Module.finrank ℝ E) (N : ℕ) (hR : R ≤ 1)
    (hr : r ≤ R / 2 ^ N) (hd : 0 ≤ d)
    (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d) (hbuffer : d + R < R₀)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (adjacentBallVolumeLoss (Module.finrank ℝ E) * ε) ≤ 1 / 2) :
    ‖F.matrix (R / 2 ^ N) * (F.matrix R)⁻¹ - 1‖ ≤
      (1 + adjacentTransitionConstant (Module.finrank ℝ E) * ε) ^ N - 1 ∧
    ‖F.matrix R * (F.matrix (R / 2 ^ N))⁻¹ - 1‖ ≤
      (1 + adjacentTransitionConstant (Module.finrank ℝ E) * ε) ^ N - 1 := by
  have hR0 : 0 < R := by
    have hh := F.radius_pos.trans_le hr
    exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ N)).mp hh
  have hscale (j : ℕ) (hj : j ≤ N) : r ≤ R / 2 ^ j ∧ R / 2 ^ j ≤ 1 := by
    constructor
    · apply hr.trans
      apply div_le_div_of_nonneg_left hR0.le (by positivity)
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
    · apply le_trans _ hR
      exact div_le_self hR0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  let T := fun j : ℕ => F.matrix (R / 2 ^ j)
  have hdet (j : ℕ) (hj : j ≤ N) : (T j).det ≠ 0 :=
    (F.det_pos (hscale j hj).1 (hscale j hj).2).ne'
  have hC0 : 0 < adjacentTransitionConstant (Module.finrank ℝ E) :=
    adjacentTransitionConstant_pos (Nat.pos_of_ne_zero (NeZero.ne _))
  have hstep (j : ℕ) (hj : j < N) :
      ‖T (j + 1) * (T j)⁻¹ - 1‖ ≤ adjacentTransitionConstant (Module.finrank ℝ E) * ε ∧
      ‖T j * (T (j + 1))⁻¹ - 1‖ ≤ adjacentTransitionConstant (Module.finrank ℝ E) * ε := by
    have hs := hscale (j + 1) (by omega)
    have he : 2 * (R / 2 ^ (j + 1)) = R / 2 ^ j := by
      rw [pow_succ]
      field_simp
    have ht := hscale j (by omega)
    have htr : R / 2 ^ j ≤ R :=
      div_le_self hR0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hh := F.norm_comparable_transitions_of_center_buffer hg hκ hκ1 hRic h hkn
      hs.1 (by rw [← he]; linarith [F.radius_pos.trans_le hs.1]) ht.2
      (by rw [he]) hd hxp (by linarith) hsmall
    simpa only [he] using hh
  have hh := Matrix.norm_transition_chain_sub_one_le T
    (mul_nonneg hC0.le F.tolerance_pos.le) N hdet hstep
  simpa only [T, pow_zero, div_one] using hh


/-- Arbitrary-scale polynomial growth at a buffered family center. The original
map is kept on its background ball, and both ordered transition bounds hold. -/
theorem PositiveNormalizedSplittingFamily.norm_transitions_le_power_of_center_buffer
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {δ ρ ε s R R₀ d : ℝ}
    (h : IsHarmonicSplittingOnBall g u p R₀ δ)
    (F : PositiveNormalizedSplittingFamily g u x ρ ε)
    (hkn : k ≤ Module.finrank ℝ E) (hρs : ρ ≤ s) (hsR : s ≤ R) (hR : R ≤ 1)
    (hd : 0 ≤ d) (hxp : riemannianEDistOf g x p ≤ ENNReal.ofReal d)
    (hbuffer : d + R < R₀)
    (hsmall : (Module.finrank ℝ E : ℝ) *
      (adjacentBallVolumeLoss (Module.finrank ℝ E) * ε) ≤ 1 / 2) :
    let a := adjacentTransitionConstant (Module.finrank ℝ E) * ε
    ‖F.matrix s * (F.matrix R)⁻¹‖ ≤ (1 + a) * (R / s) ^ (a / Real.log 2) ∧
      ‖F.matrix R * (F.matrix s)⁻¹‖ ≤ (1 + a) * (R / s) ^ (a / Real.log 2) := by
  dsimp only
  let a := adjacentTransitionConstant (Module.finrank ℝ E) * ε
  have ha : 0 ≤ a := mul_nonneg
    (adjacentTransitionConstant_pos (Nat.pos_of_ne_zero (NeZero.ne _))).le F.tolerance_pos.le
  have hs : 0 < s := F.radius_pos.trans_le hρs
  have hR0 : 0 < R := hs.trans_le hsR
  have hratio : 1 ≤ R / s := (le_div_iff₀ hs).mpr (by simpa using hsR)
  obtain ⟨N, hlow, hhigh⟩ := exists_nat_pow_near hratio (by norm_num : (1 : ℝ) < 2)
  let t := R / 2 ^ N
  have hst : s ≤ t := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ N)).mpr
    have hh := (le_div_iff₀ hs).mp hlow
    nlinarith only [hh]
  have htR : t ≤ R := div_le_self hR0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have ht2s : t ≤ 2 * s := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ N)).mpr
    have hh := (div_lt_iff₀ hs).mp hhigh
    rw [pow_succ] at hh
    nlinarith only [hh]
  have hρt := hρs.trans hst
  have ht1 := htR.trans hR
  obtain ⟨hdyad, hdyadInv⟩ := F.norm_dyadic_transitions_of_center_buffer
    hg hκ hκ1 hRic h hkn N hR hρt hd hxp hbuffer hsmall
  obtain ⟨hpart, hpartInv⟩ := F.norm_comparable_transitions_of_center_buffer hg hκ hκ1 hRic h hkn
    hρs hst ht1 ht2s hd hxp (by linarith) hsmall
  have hinv : (F.matrix t)⁻¹ * F.matrix t = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (F.det_pos hρt ht1).ne')
  have hforward : F.matrix s * (F.matrix R)⁻¹ =
      (F.matrix s * (F.matrix t)⁻¹) * (F.matrix t * (F.matrix R)⁻¹) := by
    simp only [mul_assoc, ← mul_assoc (F.matrix t)⁻¹ (F.matrix t), hinv, one_mul]
  have hbackward : F.matrix R * (F.matrix s)⁻¹ =
      (F.matrix R * (F.matrix t)⁻¹) * (F.matrix t * (F.matrix s)⁻¹) := by
    simp only [mul_assoc, ← mul_assoc (F.matrix t)⁻¹ (F.matrix t), hinv, one_mul]
  have hp0 : 0 ≤ (1 + a) ^ N - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hF : ‖F.matrix s * (F.matrix R)⁻¹ - 1‖ ≤ (1 + a) ^ (N + 1) - 1 := by
    rw [hforward]
    calc
      _ ≤ ‖F.matrix s * (F.matrix t)⁻¹ - 1‖ + ‖F.matrix t * (F.matrix R)⁻¹ - 1‖ +
          ‖F.matrix s * (F.matrix t)⁻¹ - 1‖ * ‖F.matrix t * (F.matrix R)⁻¹ - 1‖ :=
        norm_mul_sub_one_le_errors _ _
      _ ≤ a + ((1 + a) ^ N - 1) + a * ((1 + a) ^ N - 1) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have hB : ‖F.matrix R * (F.matrix s)⁻¹ - 1‖ ≤ (1 + a) ^ (N + 1) - 1 := by
    rw [hbackward]
    calc
      _ ≤ ‖F.matrix R * (F.matrix t)⁻¹ - 1‖ + ‖F.matrix t * (F.matrix s)⁻¹ - 1‖ +
          ‖F.matrix R * (F.matrix t)⁻¹ - 1‖ * ‖F.matrix t * (F.matrix s)⁻¹ - 1‖ :=
        norm_mul_sub_one_le_errors _ _
      _ ≤ ((1 + a) ^ N - 1) + a + ((1 + a) ^ N - 1) * a := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have hone : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ≤ 1 := by
    cases isEmpty_or_nonempty (Fin k) with
    | inl hk =>
      let := hk
      have hz : (1 : Matrix (Fin k) (Fin k) ℝ) = 0 := Subsingleton.elim _ _
      rw [hz, norm_zero]
      norm_num
    | inr hk =>
      let := hk
      exact le_of_eq norm_one
  have hnorm (X : Matrix (Fin k) (Fin k) ℝ) (hX : ‖X - 1‖ ≤ (1 + a) ^ (N + 1) - 1) :
      ‖X‖ ≤ (1 + a) ^ (N + 1) := by
    calc
      _ = ‖(X - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖X - 1‖ + ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ := norm_add_le _ _
      _ ≤ ((1 + a) ^ (N + 1) - 1) + 1 := add_le_add hX hone
      _ = _ := by ring
  have hp := Real.pow_succ_le_rpow_of_pow_le (by norm_num : (1 : ℝ) < 2)
    (div_pos hR0 hs) ha N hlow
  exact ⟨(hnorm _ hF).trans hp, (hnorm _ hB).trans hp⟩


end CheegerJiangNaber
