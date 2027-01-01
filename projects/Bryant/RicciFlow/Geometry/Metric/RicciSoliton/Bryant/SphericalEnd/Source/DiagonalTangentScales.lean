/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentWindowTriangle
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AncientBlowdownCompactness

/-! # Row-preserving diagonals of prescribed blowdowns at one pole -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u

/-- The second triangle inequality for the pointed cost on the whole original window. -/
theorem tangentDistance_le_via_model {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x : F.Slice t)
    (hI : Iic (t : ℝ) ⊆ I) (P Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (c : ℝ≥0) [NeZero c] (T : ℝ) :
    F.tangentDistance t x Q c T ≤ F.tangentDistance t x P c T + modelWindowDistance P Q T := by
  rw [tangentDistance_eq_commonWindow F t x hI,tangentDistance_eq_commonWindow F t x hI]
  exact fDistance_triangle _ _ _ ∅

/-- If prescribed rows converge to their tangents and those tangents converge to a
fixed model, every sufficiently deep choice in each row converges to that model
on the original steady scales. The choice may retain any cofinal family of marked
stages in each row. -/
theorem exists_tail_diagonal_tangent_scales {I : Set ℝ} (F : MetricFlow.{u} I)
    (t : I) (x : F.Slice t) (hI : Iic (t : ℝ) ⊆ I)
    (V : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))) (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hQ : Q.HasSingletonSlice 0) (l : ℕ → ℕ → ℝ≥0) [hl : ∀ i k, NeZero (l i k)]
    (hz : ∀ i, Tendsto (fun k => (l i k : ℝ)) atTop (𝓝 0))
    (hrow : ∀ i, F.IsTangentFlowAlong t x (V i) (l i))
    (hlim : ∀ T : ℝ, 0 < T → Tendsto (fun i => modelWindowDistance (V i) Q T) atTop (𝓝 0)) :
    ∃ K : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ i, K i ≤ k i) →
      Tendsto (fun i => (l i (k i) : ℝ)) atTop (𝓝 0) ∧
        @IsTangentFlowAlong I F t x Q (fun i => l i (k i)) (fun i => hl i (k i)) := by
  let δ (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun i => ENNReal.ofReal (δ i)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hδ
  have small (i : ℕ) := ((hz i).eventually_lt_const (Nat.one_div_pos_of_nat (n := i))).and
    (((hrow i).2.1 ((i : ℝ) + 1) (by positivity)).eventually_lt_const
      (ENNReal.ofReal_pos.mpr (Nat.one_div_pos_of_nat (n := i))))
  choose K hK using fun i => eventually_atTop.mp (small i)
  refine ⟨K,fun k hk => ?_⟩
  have hx (i : ℕ) := hK i (k i) (hk i)
  refine ⟨squeeze_zero (fun _ => NNReal.coe_nonneg _) (fun i => (hx i).1.le) hδ,
    hQ,fun T hT => ?_,fun T _ => ?_⟩
  · have hsum := he.add (hlim T hT)
    rw [add_zero] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ => bot_le)
    obtain ⟨n,hn⟩ := exists_nat_ge T
    filter_upwards [eventually_ge_atTop n] with i hi
    have hlarge : T ≤ (i:ℝ)+1 := by
      have : (n:ℝ) ≤ i := by exact_mod_cast hi
      linarith
    exact (tangentDistance_le_via_model F t x hI (V i) Q _ T).trans (add_le_add_left
      ((tangentDistance_mono_depth F t x hI (V i) _ hlarge).trans (hx i).2.le) _)
  · have hf (i : ℕ) : tangentWindow I t (l i (k i)) T = Icc (-T) 0 :=
      tangentWindow_eq_Icc (fun _ ht => hI ht.2)
    simpa only [hf,sdiff_self,measure_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

end BryantBlueprint.SphericalEnd
