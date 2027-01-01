/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeChartOpenMass
import OriginalIntervalRangeSources

/-! # Slope control by a linear energy bound -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- For large X, the squared slope cannot be of order X²
anywhere on K. The energy and first jet bounds use the same X. -/
def nativeLocalEnergySlopeContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (K V : Set E) (p : E → M), IsCompact K → IsOpen V → K ⊆ V →
    (∀ W : Set E, IsOpen W → W ⊆ V → IsOpen (p '' W)) →
    ∀ (L P ε : ℝ), 1 ≤ L → 0 ≤ P → 0 < ε → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (X : ℝ) (H : M → ℝ) (u : E → ℝ), C < X → Integrable H μ →
        (∀ y, 0 ≤ H y) → (∫ y, H y ∂μ) ≤ P * X →
        nativeJetBound V (L * X) 1 u →
        (∀ z ∈ V, ∀ v : E, ‖v‖ ≤ 1 → ‖fderiv ℝ u z v‖ ^ 2 ≤ H (p z)) →
        ∀ z ∈ K, ∀ v : E, ‖v‖ ≤ 1 → ‖fderiv ℝ u z v‖ ≤ ε * X

/-- A large directional derivative at z persists for the
same direction on one of the fixed positive mass sets. -/
theorem native_local_energy_slope : nativeLocalEnergySlopeContract := by
  intro E _ _ M _ _ _ μ _ _ K V p hk ho hs hp L P ε hl _ he
  have hL := zero_lt_one.trans_le hl
  let a := ε / 2 / L
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨m, hm, h⟩ := native_chart_open_mass E M μ K V p hk ho hs hp (a ^ 2) (by positivity)
  let b := m * (ε / 2) ^ 2
  have hb : 0 < b := by unfold b; positivity
  refine ⟨max 1 (P / b), le_max_left _ _, ?_⟩
  intro X H u hx hi hn hE hu hH z hz v hv
  have hX : 0 < X := zero_lt_one.trans_le ((le_max_left _ _).trans hx.le)
  have hP : P < X * b := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt hx)
  by_contra! hbad
  obtain ⟨W, hw, hw', hm'⟩ := h z hz
  have hlo (y) (hy : y ∈ p '' W) : (ε / 2 * X) ^ 2 ≤ H y := by
    obtain ⟨x, hxy, rfl⟩ := hy
    have h₁ := hw hxy
    have h₂ : Real.sqrt ‖z - x‖ ≤ a := by
      rw [← dist_eq_norm, dist_comm]
      exact (Real.sqrt_le_iff.mpr ⟨ha.le, (Metric.mem_ball.mp h₁.2).le⟩)
    have h₃ := ((hu.2 v hv).2.2 z (hs hz) x h₁.1).trans
      (mul_le_mul_of_nonneg_left h₂ (mul_pos hL hX).le)
    rw [show L * X * a = ε / 2 * X by unfold a; field_simp] at h₃
    have h₄ : ε / 2 * X ≤ ‖fderiv ℝ u x v‖ := by
      linarith only [hbad, h₃, norm_sub_norm_le (fderiv ℝ u z v) (fderiv ℝ u x v)]
    exact (pow_le_pow_left₀ (by positivity) h₄ 2).trans (hH x h₁.1 v hv)
  have hle : b * X ^ 2 ≤ P * X := calc
    _ = m * (ε / 2 * X) ^ 2 := by unfold b; ring
    _ ≤ μ.real (p '' W) * (ε / 2 * X) ^ 2 :=
      mul_le_mul_of_nonneg_right hm' (sq_nonneg _)
    _ = ∫ _ in p '' W, (ε / 2 * X) ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in p '' W, H y ∂μ :=
      setIntegral_mono_on (integrable_const _) hi.integrableOn hw' hlo
    _ ≤ ∫ y in univ, H y ∂μ :=
      setIntegral_mono_set hi.integrableOn (ae_of_all _ hn) (ae_of_all _ fun _ _ => trivial)
    _ ≤ P * X := by rwa [setIntegral_univ]
  exact (not_lt.mpr hle) ((mul_lt_mul_of_pos_right hP hX).trans_eq (by ring))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_local_energy_slope))

end DifferentialGeometry.PDE.RicciFlow
end
