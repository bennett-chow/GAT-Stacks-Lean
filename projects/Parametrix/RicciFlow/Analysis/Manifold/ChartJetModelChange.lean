/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetSub
import RicciFlow.Geometry.Metric.ModelChange

/-!
# Actual finite chart norms under a linear change of model

Transport the compact coordinate cores by the actual linear equivalence.
The norm comparison retains the original norm and all actual derivative
orders; its explicit constant is independent of the scalar function.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The same compact preferred-chart core in linearly changed coordinates. -/
def CompactPreferredChartCore.modelChange (e : E ≃L[ℝ] F)
    (C : CompactPreferredChartCore I M) :
    CompactPreferredChartCore (I.transContinuousLinearEquiv e) M where
  center := C.center
  carrier := e '' C.carrier
  isCompact := C.isCompact.image e.continuous
  subset_target := by
    rintro _ ⟨x, hx, rfl⟩
    rw [I.extChartAt_transContinuousLinearEquiv_target]
    simpa only [mem_preimage, e.symm_apply_apply] using C.subset_target hx

private local instance [I.Boundaryless] (e : E ≃L[ℝ] F) :
    (I.transContinuousLinearEquiv e).Boundaryless :=
  RicciFlow.Geometry.Metric.boundaryless_modelChange e

/-- Actual chart observations in the original norm are controlled by those
in the changed model, with explicit function-independent constant. -/
theorem finiteChartJetObservation_modelChange_norm_le [I.Boundaryless]
    (e : E ≃L[ℝ] F) {ι : Type*} [Fintype ι]
    (C : ι → CompactPreferredChartCore I M) (m : ℕ) [IsManifold I m M]
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    (hφ' : ContMDiff (I.transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) m φ) :
    ‖finiteChartJetObservation C m φ hφ‖ ≤ (max 1 ‖e.toContinuousLinearMap‖) ^ m *
      ‖finiteChartJetObservation (fun i => (C i).modelChange e) m φ hφ'‖ := by
  let B := ‖finiteChartJetObservation (fun i => (C i).modelChange e) m φ hφ'‖
  have hB : 0 ≤ B := norm_nonneg _
  apply (norm_finiteChartJetObservation_le_iff C m φ hφ (mul_nonneg (by positivity) hB)).mpr
  intro i x hx q hq
  let f := φ ∘ (extChartAt (I.transContinuousLinearEquiv e) (C i).center).symm
  have he : f ∘ e = φ ∘ (extChartAt I (C i).center).symm := by
    funext y
    simp only [f, Function.comp_def, I.coe_extChartAt_transContinuousLinearEquiv_symm,
      e.symm_apply_apply]
  have hd := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (e x)) q
  simp only [preimage_univ, iteratedFDerivWithin_univ, he] at hd
  rw [hd]
  have hn := (iteratedFDeriv ℝ q f (e x)).norm_compContinuousLinearMap_le
    (fun _ : Fin q => e.toContinuousLinearMap)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
  have hb : ‖iteratedFDeriv ℝ q f (e x)‖ ≤ B :=
    norm_iteratedFDeriv_le_finiteChartJetObservation (fun j => (C j).modelChange e) m φ hφ'
      i (e x) ⟨x, hx, rfl⟩ q hq
  have hp : ‖e.toContinuousLinearMap‖ ^ q ≤ (max 1 ‖e.toContinuousLinearMap‖) ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) q).trans
      (pow_le_pow_right₀ (le_max_left _ _) hq)
  exact hn.trans ((mul_le_mul hb hp (by positivity) hB).trans_eq (mul_comm _ _))

end ChartedSpace
