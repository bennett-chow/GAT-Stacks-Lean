/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FiniteWindowIsolation

/-! # Sequential isolation among the pointed tangents of a single flow -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x : F.Slice t)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))

/-- Isolation on the space of actual blowdowns, stated without a choice
of a scale, correspondence, representative, or convergence rate. -/
def IsSequentiallyIsolatedTangent : Prop :=
  ∀ V : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)),
    (∀ i, F.IsTangentFlowAtInfinity t x (V i)) →
    (∀ T : ℝ, 0 < T → Tendsto (fun i => modelWindowDistance (V i) Q T) atTop (𝓝 0)) →
    ∃ i, Nonempty ((V i).AEIsometry Q)

/-- A sequentially detectable property of actual tangents holds on an entire finite
window neighborhood. Both the depth and tolerance are uniform over those tangents. -/
theorem exists_detecting_window (G : MetricFlowPair.{u} (Iic (0 : ℝ)) → Prop)
    (hs : ∀ V : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)),
      (∀ i, F.IsTangentFlowAtInfinity t x (V i)) →
      (∀ T : ℝ, 0 < T → Tendsto (fun i => modelWindowDistance (V i) Q T) atTop (𝓝 0)) →
      ∃ i, G (V i)) :
    ∃ T : ℝ, 0 < T ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ V, F.IsTangentFlowAtInfinity t x V →
      modelWindowDistance V Q T ≤ ε → G V := by
  classical
  by_contra! hn
  let δ (i : ℕ) := ENNReal.ofReal (1 / ((i : ℝ) + 1))
  have hd (i : ℕ) : 0 < δ i := ENNReal.ofReal_pos.mpr Nat.one_div_pos_of_nat
  have hdlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose V hV hdist hbad using fun i : ℕ =>
    hn ((i : ℝ)+1) (by positivity) (δ i) (hd i)
  obtain ⟨i,hi⟩ := hs V hV (by
    intro T _
    obtain ⟨n,hn⟩ := exists_nat_ge T
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdlim
      (.of_forall fun _ => bot_le)
    filter_upwards [eventually_ge_atTop n] with i hi
    have hii : (n : ℝ) ≤ i := by exact_mod_cast hi
    exact (modelWindowDistance_mono (V i) Q (show T ≤ (i:ℝ)+1 by linarith)).trans (hdist i))
  exact hbad i hi

/-- Sequential isolation produces a positive isolating radius on one finite window. -/
theorem exists_isolating_window (hs : IsSequentiallyIsolatedTangent F t x Q) :
    ∃ T : ℝ, 0 < T ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ V, F.IsTangentFlowAtInfinity t x V →
      modelWindowDistance V Q T ≤ ε → Nonempty (V.AEIsometry Q) :=
  exists_detecting_window F t x Q (fun V => Nonempty (V.AEIsometry Q)) hs

/-- A single sequentially isolated measured round tangent determines every
pointed tangent at infinity, up to almost-everywhere measured flow isometry. -/
theorem tangentAtInfinity_isometric_of_sequential_isolation
    (hI : Iic (t : ℝ) ⊆ I) {H : ℝ≥0} (hH : F.IsHConcentrated H)
    (hQ : IsRoundShrinkingCylinder Q) (htan : F.IsTangentFlowAtInfinity t x Q)
    (hiso : IsSequentiallyIsolatedTangent F t x Q) :
    ∀ V, F.IsTangentFlowAtInfinity t x V → Nonempty (V.AEIsometry Q) := by
  obtain ⟨T,hT,ε,hε,h⟩ := exists_isolating_window F t x Q hiso
  exact tangentAtInfinity_isometric_of_finiteWindow_isolation F t x Q hI hH hQ htan hT hε h

end BryantBlueprint.SphericalEnd
