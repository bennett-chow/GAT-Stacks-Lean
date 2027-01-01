/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.ImmersedNumeratorBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

/-! # Pointwise intrinsic curvature norms of a regular steady potential level -/

noncomputable section
open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology
namespace BryantBlueprint.SphericalEnd
open NormalEndChart BryantLaw
local notation "I₄" => 𝓡 4
local notation "I₃" => 𝓡 3
variable {M L : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [TopologicalSpace L] [ChartedSpace (Euc 3) L] [IsManifold I₃ ∞ L] [T3Space L]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {h : SmoothRiemannianMetric I₃ L} {F : L → M}

/-- The intrinsic norm is controlled by one ambient tensor with an explicit lower
bound for the squared potential speed. No radius or injectivity bound is needed here. -/
theorem IsPotentialLevelImmersion.curvature_le_numerator (H : IsPotentialLevelImmersion g f h F)
    (hs : gradientRicciSoliton g (-f) 0) {E : ℝ} (he : ∀ p, hamiltonEnergy g f p = E)
    (hr : ∀ q, metricScalarAt g (F q) < E) (j : ℕ) (q : L) {η : ℝ} (hη : 0 < η)
    (hρ : η ≤ E - metricScalarAt g (F q)) :
    curvDerivNorm j h q ≤ √((3:ℝ)^(4+j)) / η^(j+1) *
      covariantJetSize g (levelCurvatureNumerator g f E j) 0 (F q) := by
  let A := levelCurvatureNumerator g f E j
  let B := covariantJetSize g A 0 (F q)
  have hB : 0 ≤ B := covariantJetSize_nonneg ..
  let U := iterCov h 4 (metricRm04 h) j q
  let D := mfderiv I₃ I₄ F q
  obtain ⟨a, ha⟩ := exists_orthonormal_basis g (F q)
  obtain ⟨b, hb⟩ := exists_orthonormal_basis h q
  let ρ := E - metricScalarAt g (F q)
  have hr₀ : 0 ≤ ρ := hη.le.trans hρ
  have hcmp (idx : Fin (4+j) → Fin (Module.finrank ℝ (TangentSpace I₃ q))) :
      |component0S b U idx| ≤ B / η^(j+1) := by
    let v := fun i => b (idx i)
    have huv := H.curvature_identity hs he hr j q v
    change ρ^(j+1) * U v = A (F q) (fun i => D (v i)) at huv
    have hn := abs_apply_le_sqrt_normSq0S g (F q) (4+j) a ha (A (F q)) (fun i => D (v i))
    have hunit (i) : g.inner (F q) (D (v i)) (D (v i)) = 1 := by
      change g.inner (F q) (mfderiv I₃ I₄ F q _) (mfderiv I₃ I₄ F q _) = 1
      rw [← H.inner]
      simp [v, hb]
    simp only [hunit, Real.sqrt_one, Finset.prod_const_one, mul_one] at hn
    change |A (F q) (fun i => D (v i))| ≤ B at hn
    rw [← huv, abs_mul, abs_of_nonneg (pow_nonneg hr₀ _)] at hn
    exact (le_div_iff₀' (pow_pos hη _)).mpr
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hη.le hρ _) (abs_nonneg _)).trans hn)
  have ht := normSq0S_le_card_of_component_bound h q (4+j) b
    (metricInverseInBasis_of_orthonormal h b hb) U (B/η^(j+1))
    (div_nonneg hB (pow_nonneg hη.le _)) hcmp
  have hdim : Module.finrank ℝ (TangentSpace I₃ q) = 3 := finrank_euclideanSpace_fin
  simp only [hdim, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at ht
  rw [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq]
  apply (Real.sqrt_le_sqrt ht).trans_eq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (div_nonneg hB (pow_nonneg hη.le _))]
  change _ = _ * B
  ring

end BryantBlueprint.SphericalEnd
