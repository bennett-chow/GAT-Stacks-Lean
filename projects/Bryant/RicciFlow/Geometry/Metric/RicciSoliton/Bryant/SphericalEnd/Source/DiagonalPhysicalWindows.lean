/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentWindowTriangle
import RicciFlow.Bamler.MetricFlow.PairConvergenceRealizationCompact
import RicciFlow.Bamler.MetricFlow.PairConvergenceUniqueness

/-! # Simultaneous selection in rows of physical measured Ricci flow approximants -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u v

/-- Domains of the original approximating flows and their ancient limit. -/
def windowFamilyDomains (I : ℕ → Set ℝ) : Option ℕ → Set ℝ
  | none => Iic 0
  | some k => I k

/-- Retains the particular source flow in every slot. -/
def windowFamily {I : ℕ → Set ℝ} (X : ∀ k, MetricFlowPair.{u} (I k))
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    ∀ o, MetricFlowPair.{u} (windowFamilyDomains I o)
  | none => Q
  | some k => X k

private abbrev past (T : ℝ) : Icc (-T) (0:ℝ) ⊆ Iic (0:ℝ) := fun _ ht => ht.2

/-- Rowwise convergence in arbitrary correspondences supplies a single threshold in
each row. All deeper diagonal selections converge to the same outer limit in one
complete separable correspondence, and retain the exact selected original flows. -/
theorem exists_tail_diagonal_physical_windows {I : ℕ → ℕ → Set ℝ}
    (X : ∀ i k, MetricFlowPair.{u} (I i k)) (V : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    {A : ℕ → Set ℝ}
    (C : ∀ i, Correspondence.{u, v} (fun o => (windowFamily (X i) (V i) o).flow) (A i))
    (hc : ∀ i, ConvergesWithinOnCompacts (windowFamily (X i) (V i)) (C i) ∅)
    (hlim : ∀ T : ℝ, 0 < T → Tendsto (fun i => modelWindowDistance (V i) Q T) atTop (𝓝 0)) :
    ∃ K : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ i, K i ≤ k i) →
      let P := windowFamily (fun i => X i (k i)) Q
      ∃ D : Correspondence.{u, u} (fun o => (P o).flow) (Iic 0),
        (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (D.Space t)) ∧
          D.times none = Q.times ∧ ConvergesWithinOnCompacts P D ∅ := by
  let δ (i : ℕ) := ENNReal.ofReal (1 / ((i : ℝ) + 1))
  have hd (i : ℕ) : 0 < δ i := ENNReal.ofReal_pos.mpr Nat.one_div_pos_of_nat
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let B (i : ℕ) := (i : ℝ) + 1
  have row (i : ℕ) : ∀ᶠ n in atTop, ∃ hW : Icc (-(B i)) 0 ⊆ I i n,
      fDistance ((X i n).restrict hW) ((V i).restrict (past (B i))) ∅ < δ i := by
    obtain ⟨hn,hdom,hl⟩ := hc i (-(B i)) 0 (past (B i))
    filter_upwards [hdom,hl.eventually_lt_const (hd i)] with n hh hsmall
    obtain ⟨hin,_⟩ := hh
    refine ⟨hin,?_⟩
    have h := (fDistance_restrict_le_fDistanceWithin (J := (∅ : Set ℝ))
      (windowFamily (X i) (V i)) (C i) n hin (past (B i)) hn).trans_lt hsmall
    rw [empty_inter] at h
    exact h
  choose K hK using fun i => eventually_atTop.mp (row i)
  refine ⟨K,fun k hk => ?_⟩
  let P := windowFamily (fun i => X i (k i)) Q
  apply exists_convergesWithinOnCompacts P ordConnected_Iic ∅
  intro a b hab ε hε
  let T := max 1 (-a)
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hsub : Icc a b ⊆ Icc (-T) 0 := fun _ hu =>
    ⟨(show -T ≤ a by simpa only [neg_neg] using neg_le_neg (le_max_right 1 (-a))).trans hu.1,hab hu⟩
  have bound := hδ.add (hlim T hT)
  rw [add_zero] at bound
  obtain ⟨m,hm⟩ := exists_nat_ge T
  filter_upwards [eventually_ge_atTop m,bound.eventually_lt_const hε] with i hi hsmall
  have hBi : T ≤ B i := by
    have : (m:ℝ) ≤ i := by exact_mod_cast hi
    dsimp [B]
    linarith
  have hWB := Icc_subset_Icc_left (neg_le_neg hBi) (b := (0 : ℝ))
  obtain ⟨hW,hrow⟩ := hK i (k i) (hk i)
  have hY := hWB.trans hW
  have eT : fDistance ((X i (k i)).restrict hY) ((V i).restrict (past T)) ∅ ≤ δ i := by
    simpa only [empty_inter] using (fDistance_restrict_le_of_subset (X i (k i)) (V i)
      hW (past (B i)) hWB measurableSet_Icc ∅).trans hrow.le
  refine ⟨hsub.trans hY,?_⟩
  change fDistance ((X i (k i)).restrict _) (Q.restrict _) (∅ ∩ Icc a b) < ε
  apply (fDistance_restrict_le_of_subset (X i (k i)) Q hY (past T) hsub
    measurableSet_Icc ∅).trans_lt
  exact (fDistance_triangle _ ((V i).restrict (past T)) _ ∅).trans_lt
    ((add_le_add_left eT _).trans_lt hsmall)

end BryantBlueprint.SphericalEnd
