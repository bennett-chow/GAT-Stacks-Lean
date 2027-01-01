/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeDensityEllipticity

/-! # Half-Hölder jet estimates under fixed changes of coordinates -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The coordinate change is fixed and smooth at the closure.
No extension of the variable scalar off its controlled open set
is used in the estimates. -/
def nativeJetPrecompositionContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U V : Set E) (T : E → E), IsOpen U → IsCompact (closure U) →
      (∀ z ∈ closure U, ContDiffAt ℝ ∞ T z) → MapsTo T U V →
      ∀ (S : ℝ) (k : ℕ), 0 ≤ S → ∃ L : ℝ, 0 ≤ L ∧ ∀ f : E → ℝ,
        nativeJetBound V S k f → nativeJetBound U L k (f ∘ T)

open private jet_zero jet_mono jet_congr jet_prod
  from RicciFlow.Geometry.Flow.RicciFlow.NativeJetComposition
open private jet_null jet_plus from RicciFlow.Geometry.Flow.RicciFlow.NativePoissonCharts
open private jet_contract from RicciFlow.Geometry.Flow.RicciFlow.NativeCompactJets

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

private theorem jet_sum_bound {ι : Type*} (s : Finset ι) (hu : IsOpen U)
    {D : ℝ} {k : ℕ} (f : ι → E → ℝ) (hf : ∀ i, nativeJetBound U D k (f i)) :
    nativeJetBound U (s.card * D) k (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jet_null hu k
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Finset.sum_insert hi]
    rw [add_comm ((s.card : ℝ) * D)]
    exact jet_plus hu (hf i) ih

private theorem jet_product_bound (hu : IsOpen U) (C D : ℝ) (k : ℕ) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f g : E → ℝ, nativeJetBound U C k f → nativeJetBound U D k g →
      nativeJetBound U B k (fun z => f z * g z) := by
  let R := max C D
  obtain ⟨B, hb, hm⟩ := native_jet_composition E (ℝ × ℝ) k
    (Metric.closedBall 0 R) (fun p => p.1 * p.2) R (isCompact_closedBall _ _)
    (fun _ _ => contDiffAt_fst.mul contDiffAt_snd) (hc.trans (le_max_left _ _))
  refine ⟨B, hb, ?_⟩
  intro f g hf hg
  have h := jet_prod hu (jet_mono hf (le_max_left C D)) (jet_mono hg (le_max_right C D))
  refine hm U hu _ ?_ h
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (jet_zero h).2.1 z hz

end

/-- At order zero use a Lipschitz constant for the fixed
transition. At higher orders expand its derivative in a fixed
orthonormal basis before applying the induction hypothesis. -/
theorem native_jet_precompose : nativeJetPrecompositionContract := by
  intro E _ _ _ U V T hu hk ht hm S k hs
  induction k with
  | zero =>
    have hl : LocallyLipschitzOn (closure U) T := by
      intro z hz
      obtain ⟨a, W, hw, hb⟩ := ((ht z hz).of_le
        (by simp : 1 ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
      exact ⟨a, W, mem_nhdsWithin_of_mem_nhds hw, hb⟩
    obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact hk
    refine ⟨max S (S * Real.sqrt L), hs.trans (le_max_left _ _), ?_⟩
    intro f hf
    refine ⟨fun z hz => (hf.1 _ (hm hz)).comp z (ht z (subset_closure hz)),
      fun z hz => (hf.2.1 _ (hm hz)).trans (le_max_left _ _), ?_⟩
    intro x hx y hy
    have hd := hL.dist_le_mul x (subset_closure hx) y (subset_closure hy)
    rw [dist_eq_norm, dist_eq_norm] at hd
    apply (hf.2.2 _ (hm hx) _ (hm hy)).trans
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) hs).trans
    rw [Real.sqrt_mul L.coe_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  | succ k ih =>
    obtain ⟨C, hc, hC⟩ := ih
    obtain ⟨D, _, hD⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (native_compact_jets (k + 1) (fun _ : Fin 1 => U) (fun _ => T)
        (fun _ => hu) (fun _ => hk) (fun _ => ht))).exists
    obtain ⟨B, _, hB⟩ := jet_product_bound hu C D k hc
    let b := stdOrthonormalBasis ℝ E
    let s := (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    refine ⟨max C (s.card * B), hc.trans (le_max_left _ _), ?_⟩
    intro f hf
    refine ⟨jet_mono (hC f hf.1) (le_max_left _ _), ?_⟩
    intro v hv
    let A := fun i z => fderiv ℝ f (T z) (b i)
    let R := fun i z => inner ℝ (b i) (fderiv ℝ T z v)
    have hj (i) : nativeJetBound U B k (fun z => A i z * R i z) := by
      apply hB (A i) (R i)
      · exact hC _ (hf.2 (b i) (b.orthonormal.1 i).le)
      · refine jet_contract hu (innerSL ℝ (b i)) ?_ ((hD 0).2 v hv)
        intro w
        simpa only [innerSL_apply_apply, b.orthonormal.1 i, one_mul] using
          norm_inner_le_norm (𝕜 := ℝ) (b i) w
    refine jet_mono (jet_congr hu (jet_sum_bound s hu _ hj) ?_) (le_max_right _ _)
    intro z hz
    have df := ((jet_zero hf).1 (T z) (hm hz)).differentiableAt (by simp)
    have dt := (ht z (subset_closure hz)).differentiableAt (by simp)
    dsimp only
    rw [fderiv_comp z df dt, ContinuousLinearMap.comp_apply]
    conv_rhs => rw [← b.sum_repr' (fderiv ℝ T z v)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]

end DifferentialGeometry.PDE.RicciFlow
end
