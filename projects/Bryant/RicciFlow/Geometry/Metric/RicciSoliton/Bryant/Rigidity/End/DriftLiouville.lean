/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.DriftMaximum
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.DriftBochner
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.PotentialCutoff

/-! # Bounded drift-harmonic functions on a steady soliton with a proper potential

This follows the proper-potential cutoff proof in the Bryant uniqueness manuscript.
Brighton's weighted Liouville theorem supplies the general comparison result in the
literature. The proof here builds its cutoff, applies the Bochner formula, and uses
compact sublevel maxima.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Bounded drift-harmonic functions on a connected steady soliton with a nonnegative
compact-sublevel exhaustion satisfying `Δ_p f = 1` and `|df|² ≤ 1` are constant. -/
theorem bounded_drift_harmonic_eq_const [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p f u : C^∞⟮I, M; ℝ⟯)
    (hsol : gradientRicciSoliton g p 0)
    (hc : ∀ t : ℝ, IsCompact {x : M | f x ≤ t}) (hf₀ : ∀ x, 0 ≤ f x)
    (hE : ∀ x, normGradSqFun g f x ≤ 1) (hL : ∀ x, weightedLaplacian g p f x = 1)
    (hu : ∀ x, weightedLaplacian g p u x = 0) {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ x, |u x| ≤ B) : ∃ c : ℝ, ∀ x, u x = c := by
  obtain ⟨K, hK, hcut⟩ := exists_potential_cutoffs g p f hf₀ hE hL
  have hTbound (x : M) (T : ℝ) (hT : 1 ≤ T) (hx : f x ≤ T) :
      normGradSqFun g u x ≤ K / T * B ^ 2 := by
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hKT := div_nonneg hK.le hTpos.le
    obtain ⟨ψ, hψ, hψ₁, hψ₀, hcoef⟩ := hcut T hT
    let G : C^∞⟮I, M; ℝ⟯ := (ψ * ψ) * gradientEnergy g u + (K / T) • (u * u)
    have hG (y : M) : 0 ≤ weightedLaplacian g p G y := by
      have he := normGradSqFun_nonneg g u y
      have h₁ := weightedLaplacian_cutoff_gradientEnergy_ge g p u ψ hsol hu y (hψ y)
      have h₂ := mul_le_mul_of_nonneg_right (hcoef y) he
      have h₃ : weightedLaplacian g p (u * u) y = 2 * normGradSqFun g u y := by
        rw [weightedLaplacian_mul, hu]
        simp only [mul_zero, add_zero, zero_add]
        rfl
      change 0 ≤ weightedLaplacian g p ((ψ * ψ) * gradientEnergy g u + (K / T) • (u * u)) y
      rw [weightedLaplacian_add, weightedLaplacian_const_smul, h₃]
      nlinarith only [h₁, h₂, mul_nonneg hKT he]
    have hbd (y : M) (hy : f y = 2 * T) : G y ≤ K / T * B ^ 2 := by
      have hs := sq_le_sq.mpr (show |u y| ≤ |B| by rw [abs_of_nonneg hB]; exact hub y)
      change ψ y * ψ y * normGradSqFun g u y + K / T * (u y * u y) ≤ _
      rw [hψ₀ y hy, zero_mul, zero_mul, zero_add, ← sq]
      exact mul_le_mul_of_nonneg_left hs hKT
    have hm := le_of_weightedLaplacian_nonneg_on_sublevel g p f G (hc (2 * T))
      (fun y _ => by rw [hL]; norm_num) (fun y _ => hG y) hbd x (by linarith)
    change ψ x * ψ x * normGradSqFun g u x + K / T * (u x * u x) ≤ K / T * B ^ 2 at hm
    rw [hψ₁ x hx, one_mul, one_mul] at hm
    exact (le_add_of_nonneg_right (mul_nonneg hKT (mul_self_nonneg _))).trans hm
  have hzero (x : M) : normGradSqFun g u x = 0 := by
    apply le_antisymm _ (normGradSqFun_nonneg g u x)
    by_contra! h
    let T := max (max 1 (f x)) (K * B ^ 2 / normGradSqFun g u x + 1)
    have ht₁ : 1 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
    have htx : f x ≤ T := (le_max_right _ _).trans (le_max_left _ _)
    have ht : K * B ^ 2 / normGradSqFun g u x < T :=
      (lt_add_one _).trans_le (le_max_right _ _)
    have ht' := (div_lt_iff₀ h).mp ht
    have hb := hTbound x T ht₁ htx
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one ht₁
    rw [div_mul_eq_mul_div, le_div_iff₀ hTpos] at hb
    linarith only [ht', hb]
  have hlocal := isLocallyConstant_of_mfderiv_eq_zero
    (u.contMDiff.mdifferentiable (by simp)) (fun x => normGradSqFun_eq_zero_iff.mp (hzero x))
  obtain ⟨c, hh⟩ := hlocal.exists_eq_const
  exact ⟨c, fun x => congrFun hh x⟩

end BryantBlueprint
