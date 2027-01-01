/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicTimePotentialCutoff
import RicciFlow.VolumeDichotomy.ClosedCharacteristicJointRadiusCutoff

/-! # Compactly supported radius cutoffs on bounded physical potential sublevels -/
noncomputable section
open Function Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- One multiplier works for all radii on the bounded potential sublevel. Multiplication
gives compact support from compactness of the localized positive-radius set. Its
directional derivative can be nonzero only in the strict radius shell and there costs
at most the radius cutoff budget times the explicit speed on this sublevel. -/
theorem exists_localized_radius_cutoff_on_potential_sublevel
    (G : SmoothRiemannianMetric I M) (τ F : M → ℝ) (sτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (sF : ContMDiff I 𝓘(ℝ) ∞ F) (Z : (x : M) → TangentSpace I x)
    (conserved : ∀ x, mvfderiv I F x (Z x) = 0)
    (speed : ∀ x, (0 - τ x) * (G.inner x (Z x) (Z x) - 1) ≤ F x)
    {l a b u : ℝ} (la : l < a) (bu : b < u) (past : b < 0) (k : ℕ) :
    ∃ m : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ m ∧ (∀ x, m x ∈ Icc 0 1) ∧
      (∀ x, τ x ∈ Icc a b → F x ≤ k → m x = 1) ∧
      ∀ (R : M → ℝ≥0∞) (r D : ℝ), 0 ≤ D →
        IsCompact (closure {x | τ x ∈ Ioo l u ∧ F x < k + 1 ∧ ENNReal.ofReal r < R x}) →
        ∀ (χ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ χ → (∀ x, χ x ∈ Icc 0 1) →
        (∀ x, R x ≤ ENNReal.ofReal r → χ x = 0) →
        (∀ x, ENNReal.ofReal (2 * r) ≤ R x → χ x = 1) →
        (∀ x, |mvfderiv I χ x (Z x)| ≤ D * Real.sqrt (G.inner x (Z x) (Z x))) →
        let η (x : M) := m x * χ x
        ContMDiff I 𝓘(ℝ) ∞ η ∧ HasCompactSupport η ∧
          (∀ x, ENNReal.ofReal (2 * r) ≤ R x → η x = m x) ∧
          ∀ x, τ x ∈ Icc a b → mvfderiv I η x (Z x) ≠ 0 →
            F x < k + 1 ∧ R x ∈ Ioo (ENNReal.ofReal r) (ENNReal.ofReal (2 * r)) ∧
            |mvfderiv I η x (Z x)| ≤ D * Real.sqrt (1 + ((k : ℝ) + 1) / (-b)) := by
  obtain ⟨m,sm,unit,supp,one,flat⟩ := exists_time_potential_cutoff_on_characteristic τ F
    sτ sF Z conserved la bu (k : ℝ)
  refine ⟨m,sm,unit,one,?_⟩
  intro R r D hD compact χ sχ uχ low high cost η
  refine ⟨sm.mul sχ,?_,fun x hx => by simp only [η,high x hx,mul_one],?_⟩
  · apply HasCompactSupport.intro compact
    intro x outside
    by_contra active
    obtain ⟨hm,hχ⟩ := mul_ne_zero_iff.mp active
    have hp := supp ▸ (show x ∈ support m from hm)
    exact outside (subset_closure ⟨hp.1,hp.2,lt_of_not_ge (fun h => hχ (low x h))⟩)
  · intro x hx nonzero
    have eq := flat χ sχ x hx
    change mvfderiv I η x (Z x) = m x * mvfderiv I χ x (Z x) at eq
    obtain ⟨hm,hχ⟩ := mul_ne_zero_iff.mp (eq ▸ nonzero)
    have hp := supp ▸ (show x ∈ support m from hm)
    have hF : F x < (k : ℝ) + 1 := hp.2
    have hage : -b ≤ 0 - τ x := by linarith only [hx.2]
    have gain : G.inner x (Z x) (Z x) - 1 ≤ ((k : ℝ) + 1) / (-b) := by
      apply (le_div_iff₀ (neg_pos.mpr past)).mpr
      by_cases h : 0 ≤ G.inner x (Z x) (Z x) - 1
      · exact (mul_le_mul_of_nonneg_left hage h).trans (by
          rw [mul_comm]
          exact (speed x).trans hF.le)
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (neg_nonneg.mpr past.le)).trans
          (by positivity)
    refine ⟨hF,joint_radius_cutoff_directional_support G R χ sχ uχ low high x (Z x) hχ,?_⟩
    rw [eq,abs_mul,abs_of_nonneg (unit x).1]
    exact ((mul_le_mul_of_nonneg_right (unit x).2 (abs_nonneg _)).trans_eq (one_mul _)).trans
      ((cost x).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hD))

end RicciFlow.VolumeDichotomy
