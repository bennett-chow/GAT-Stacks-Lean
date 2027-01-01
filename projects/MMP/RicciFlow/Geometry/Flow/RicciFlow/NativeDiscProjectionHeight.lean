/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectionGlue

/-! # Projection heights at the exceptional divisor -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Form the height on a whole patch and bound the projection
differential on compact subsets with a positive weight threshold.
The height may vanish on such a subset. -/
def nativeDiscProjectionHeightContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (K U : Set E) (d R M L : E → ℝ) (D s : E → ℂ) (b y : E → E),
    IsCompact K → IsOpen U → K ⊆ U →
    AnalyticOnNhd ℂ s U → AnalyticOnNhd ℂ b U →
    ContDiffOn ℝ ∞ M U → ContDiffOn ℝ ∞ d U →
    ContDiffOn ℝ 2 L U → AnalyticOnNhd ℂ D U →
    (∀ z ∈ U, R z = Real.exp (L z) * ‖D z‖ ^ 2) →
    (∀ z ∈ U, 0 < M z ∧ d z = nativeDiscProjectionMass s b z / M z ∧
      (0 < d z → s z • y z = b z)) →
    let q := fun z => d z * R z
    let w := fun z => R z / M z
    let H := fun z => L z - Real.log (M z)
    nativeDiscPatch K U q w s b ∧ ContDiffOn ℝ 2 H U ∧
    (∀ z ∈ U, w z = Real.exp (H z) * ‖D z‖ ^ 2) ∧
    (∀ z ∈ U, 0 < q z → s z • y z = b z) ∧
    ∀ δ : ℝ, 0 < δ → ∃ P : ℝ, 0 < P ∧
      ∀ z ∈ K, δ ≤ d z → ∀ v, ‖fderiv ℂ y z v‖ ^ 2 ≤ P * ‖v‖ ^ 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private theorem derivative_on_core {K U : Set E} {d : E → ℝ} {y : E → E}
    (hk : IsCompact K) (hu : K ⊆ U) (hd : ContinuousOn d U)
    (hy : ∀ z ∈ U, 0 < d z → AnalyticAt ℂ y z) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : ℝ, 0 < P ∧ ∀ z ∈ K, δ ≤ d z → ∀ v, ‖fderiv ℂ y z v‖ ^ 2 ≤ P * ‖v‖ ^ 2 := by
  have hc := (hd.mono hu).upperSemicontinuousOn.isCompact_inter_preimage_Ici hk δ
  have ha : AnalyticOnNhd ℂ y (K ∩ d ⁻¹' Ici δ) :=
    fun z hz => hy z (hu hz.1) (hδ.trans_le hz.2)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn ha.fderiv.continuousOn
  refine ⟨(max C 1) ^ 2, by positivity, fun z hz h v => ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℂ y z).le_of_opNorm_le
    ((hC z ⟨hz, h⟩).trans (le_max_left C 1)) v) 2

/-- The divisor zeros enter the smooth height but do not
enter the threshold used to control the projection. -/
theorem native_disc_projection_height : nativeDiscProjectionHeightContract := by
  intro E _ _ _ K U d R M L D s b y hk ho hu hs hb hM hd hL hD hR he q w H
  have hm (z) (hz : z ∈ U) : M z ≠ 0 := (he z hz).1.ne'
  have hr : ContDiffOn ℝ 2 R U := by
    have hn : ContDiffOn ℝ 2 (fun z => ‖D z‖ ^ 2) U :=
      fun z hz => (((hD z hz).contDiffAt.restrict_scalars ℝ).norm_sq ℂ).contDiffWithinAt
    exact (hL.exp.mul hn).congr hR
  have hy (z) (hz : z ∈ U) (h : 0 < d z) : AnalyticAt ℂ y z := by
    have hn : s z ≠ 0 := by
      intro hzero
      rw [(he z hz).2.1] at h
      simp [nativeDiscProjectionMass, hzero] at h
    apply (((hs z hz).inv hn).smul (hb z hz)).congr
    filter_upwards [ho.mem_nhds hz, (hs z hz).continuousAt.eventually_ne hn,
      (hd.continuousOn.continuousAt (ho.mem_nhds hz)).eventually (lt_mem_nhds h)]
      with x hx hx' hx''
    change (s x)⁻¹ • b x = y x
    rw [← (he x hx).2.2 hx'', inv_smul_smul₀ hx']
  refine ⟨⟨hk, ho, hu, ((hd.of_le (by simp)).mul hr).of_le (by decide),
    hr.continuousOn.div hM.continuousOn hm, hs, hb, ?_⟩,
    hL.sub ((hM.log hm).of_le (by simp)), ?_, ?_,
    derivative_on_core hk hu hd.continuousOn hy⟩
  · intro z hz
    unfold q w
    rw [(he z hz).2.1]
    unfold nativeDiscProjectionMass
    ring
  · intro z hz
    unfold w H
    rw [hR z hz, Real.exp_sub, Real.exp_log (he z hz).1]
    ring
  · intro z hz hp
    apply (he z hz).2.2
    have hn : 0 ≤ R z := (hR z hz).symm ▸ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    exact pos_of_mul_pos_left hp hn

end DifferentialGeometry.PDE.RicciFlow
end
