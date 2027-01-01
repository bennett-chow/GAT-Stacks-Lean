/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.RecoveryLimit

/-!
# Ordered source and density-floor recovery limits

Separate eventual lower mass and upper cost budgets suffice; convergence
of the three budget sequences is not assumed. The source filter is
nontrivial, and its distance quotient has an actual finite limit.
Explicit epsilon-eventual bounds avoid totalized real-limsup ambiguity.
The density floor is removed at each fixed longitudinal/transverse pair,
then the existing large-parameter estimate gives coefficient one.
None of these analytic statements constructs a geometric calibration.
-/

noncomputable section
namespace AnalyticMMP.TerminalMetric
open Filter
open scoped Topology
/-- Pass to a source limit using separate eventual mass and cost budgets. -/
theorem le_recoveryBound_of_eventual_budgets
    {J : Type*} {f : Filter J} [f.NeBot]
    {u M E A : J → ℝ} {v m e a k : ℝ}
    (hu : Tendsto u f (nhds v)) (hm : 0 < m)
    (he : 0 ≤ e) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hM : ∀ η > 0, ∀ᶠ i in f, m - η ≤ M i)
    (hE : ∀ η > 0, ∀ᶠ i in f, E i ≤ e + η)
    (hA : ∀ η > 0, ∀ᶠ i in f, A i ≤ a + η)
    (hbound : ∀ᶠ i in f, u i ≤ E i / M i + Real.sqrt (k * A i / M i)) :
    v ≤ e / m + Real.sqrt (k * a / m) := by
  have hc : ContinuousAt (fun η : ℝ =>
      (e + η) / (m - η) + Real.sqrt (k * (a + η) / (m - η))) 0 := by
    apply ContinuousAt.add
    · exact (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by simpa using ne_of_gt hm)
    · exact ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.sub continuousAt_id) (by simpa using ne_of_gt hm)).sqrt
  have ht : Tendsto (fun η : ℝ =>
      (e + η) / (m - η) + Real.sqrt (k * (a + η) / (m - η)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (e / m + Real.sqrt (k * a / m))) := by
    simpa only [add_zero, sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hm).filter_mono nhdsWithin_le_nhds] with η hη hηm
  have hηpos : 0 < η := hη
  have hden : 0 < m - η := sub_pos.mpr hηm
  apply le_of_tendsto hu
  filter_upwards [hM η hηpos, hE η hηpos, hA η hηpos, hbound] with i hMi hEi hAi hbi
  have hMip : 0 < M i := hden.trans_le hMi
  apply hbi.trans
  apply add_le_add
  · exact (div_le_div_of_nonneg_right hEi hMip.le).trans
      (div_le_div_of_nonneg_left (add_nonneg he hηpos.le) hden hMi)
  · apply Real.sqrt_le_sqrt
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAi hk) hMip.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hk (add_nonneg ha hηpos.le)) hden hMi)
/-- The source-limit estimate normalized by a fixed positive trajectory interval. -/
theorem le_normalizedRecoveryBound_of_eventual_budgets
    {J : Type*} {f : Filter J} [f.NeBot]
    {u M E A : J → ℝ} {v m e a L : ℝ}
    (hu : Tendsto u f (nhds v)) (hm : 0 < m) (hL : 0 < L)
    (he : 0 ≤ e) (ha : 0 ≤ a)
    (hM : ∀ η > 0, ∀ᶠ i in f, m - η ≤ M i)
    (hE : ∀ η > 0, ∀ᶠ i in f, E i ≤ e + η)
    (hA : ∀ η > 0, ∀ᶠ i in f, A i ≤ a + η)
    (hbound : ∀ᶠ i in f,
      u i ≤ E i / (L * M i) + Real.sqrt (A i / (L * M i))) :
    v ≤ e / (L * m) + Real.sqrt (a / (L * m)) := by
  have hM' : ∀ η > 0, ∀ᶠ i in f, L * m - η ≤ L * M i := by
    intro η hη
    filter_upwards [hM (η / L) (div_pos hη hL)] with i hi
    have hx := mul_le_mul_of_nonneg_left hi hL.le
    have heq : L * (m - η / L) = L * m - η := by field_simp
    rwa [heq] at hx
  have hx := le_recoveryBound_of_eventual_budgets
    (M := fun i => L * M i) (k := 1) hu (mul_pos hL hm) he ha zero_le_one
    hM' hE hA (by simpa only [one_mul] using hbound)
  simpa only [one_mul] using hx
/-- The explicit post-source bound retaining the positive density-floor terms. -/
def densityFloorRecoveryBound (C c₀ c₁ c₂ A K L R ε : ℝ) : ℝ :=
  c₂ * (1 + A + R + ε * (L + 1 + A)) / (L * (1 - C * ε * L)) +
    Real.sqrt ((L + c₀ + c₁ * L / R ^ 2 + ε * K * L) /
      ((1 + ε) * L * (1 - C * ε * L)))

/-- Remove the density floor at fixed longitudinal and transverse parameters. -/
theorem densityFloorRecoveryBound_tendsto (C c₀ c₁ c₂ A K : ℝ)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    Tendsto (densityFloorRecoveryBound C c₀ c₁ c₂ A K L R) (nhds 0)
      (nhds (Real.sqrt (1 + c₀ / L + c₁ / R ^ 2) + c₂ * (1 + A + R) / L)) := by
  have hc : ContinuousAt (densityFloorRecoveryBound C c₀ c₁ c₂ A K L R) 0 := by
    unfold densityFloorRecoveryBound
    fun_prop (disch := simpa using ne_of_gt hL)
  have heq : densityFloorRecoveryBound C c₀ c₁ c₂ A K L R 0 =
      Real.sqrt (1 + c₀ / L + c₁ / R ^ 2) + c₂ * (1 + A + R) / L := by
    have harg : (L + c₀ + c₁ * L / R ^ 2) / L = 1 + c₀ / L + c₁ / R ^ 2 := by
      field_simp
    simp only [densityFloorRecoveryBound, mul_zero, zero_mul, add_zero, sub_zero, one_mul,
      mul_one]
    rw [harg, add_comm]
  simpa only [heq] using hc.tendsto

/-- Eventual floor bounds imply the floor-free two-parameter recovery estimate. -/
theorem le_terminalRecoveryBound_of_densityFloorBounds
    {v C c₀ c₁ c₂ A K L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (h : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      v ≤ densityFloorRecoveryBound C c₀ c₁ c₂ A K L R ε) :
    v ≤ Real.sqrt (1 + c₀ / L + c₁ / R ^ 2) + c₂ * (1 + A + R) / L :=
  ge_of_tendsto ((densityFloorRecoveryBound_tendsto C c₀ c₁ c₂ A K hL hR).mono_left
    nhdsWithin_le_nhds) h

/-- Floor removal for each fixed parameter pair, then the large-parameter limit, gives one. -/
theorem le_one_of_ordered_densityFloorBounds
    {v C c₀ c₁ c₂ A K : ℝ}
    (h : ∀ L : ℝ, 1 ≤ L → ∀ R : ℝ, 1 ≤ R →
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        v ≤ densityFloorRecoveryBound C c₀ c₁ c₂ A K L R ε) :
    v ≤ 1 := by
  apply le_one_of_terminalRecoveryBounds (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (A := A)
  intro L hL R hR
  exact le_terminalRecoveryBound_of_densityFloorBounds
    (lt_of_lt_of_le zero_lt_one hL) (lt_of_lt_of_le zero_lt_one hR) (h L hL R hR)
end AnalyticMMP.TerminalMetric

