/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.CompleteKernelContradiction
import RicciFlow.Analysis.Heat.Evolving.CompleteConservativeAdjointProducer
import RicciFlow.Analysis.Heat.Evolving.ConservativeAdjointScaling
import RicciFlow.Pseudolocality.Kernel.SharedOutputConsumer
import RicciFlow.Pseudolocality.Kernel.SharedRescalingConsumer
import RicciFlow.Pseudolocality.Theorems.Normalization

/-! # Complete pseudolocality from the constructed conservative adjoint kernel -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Pseudolocality
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Entropy RicciFlow.Geometry.Flow
open RicciFlow.Pseudolocality.Contradiction
universe u

/-- Normalized complete pseudolocality, from the constructed conservative
complete kernel and both actual selected blow-up branches. Constants are
independent of each flow's finite global curvature bound. -/
theorem normalized_complete_pseudolocality
    {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    NormalizedCompletePseudolocalityPlus.{u} (m + 1) a := by
  classical
  have hn : 2 ≤ m + 1 := by omega
  let Γ := max 1 (Analysis.CutoffProfile.derivBound ^ 2)
  have hΓ : 1 ≤ Γ := le_max_left _ _
  have hD : Analysis.CutoffProfile.derivBound ^ 2 ≤ Γ := le_max_right _ _
  let α := internalCoefficient (m + 1) a
  have hα : 0 < α := (internalCoefficient_bounds hn ha).1
  by_contra hfail
  obtain ⟨c, ⟨s⟩⟩ := exists_selected_complete_countersequence hn ha hΓ hfail
  have htime (i : ℕ) : (s i).time ≤ (c i).duration ^ 2 :=
    (s i).time_mem.2.trans (pow_le_pow_left₀ (s i).duration_pos.le (s i).duration_le 2)
  have hg (i : ℕ) : IsRicciFlowOn (c i).g (Icc 0 (s i).time) :=
    (c i).flow.mono (Icc_subset_Icc le_rfl (htime i))
  have hproduce (i : ℕ) : ∃ K : KernelFunction (c i).M,
      IsConservativeAdjointKernel (c i).g 0 (s i).time K ∧
      DiagonalBoundaryLaw (E := EuclideanSpace ℝ (Fin (m + 1))) K 0 (s i).time ∧
      (∀ T ∈ Ioc 0 (s i).time, ∀ p : (c i).M, ∀ r ∈ Ico 0 T, ∀ x,
        slicePerelmanV ((c i).g r) (fun y => K p T y r) (T - r) x ≤ 0) := by
    obtain ⟨B, hB, hRm⟩ := (c i).curvature_bound
    exact exists_complete_conservative_adjoint_kernel (c i).basepoint (c i).g
      (s i).time_mem.1 (by simpa only [finrank_euclideanSpace_fin] using hn) (hg i)
      (fun t ht => (c i).complete t ⟨ht.1, ht.2.trans (htime i)⟩) hB
      (fun t ht x => hRm t ⟨ht.1, ht.2.trans (htime i)⟩ x)
  choose K hK hdiag hV using hproduce
  have hzero (i : ℕ) : Tendsto (fun t => Real.sqrt t *
      terminalPotential (m + 1) (K i) (s i).point (s i).time t (s i).point)
        (𝓝[>] 0) (𝓝 0) := by
    have hh := (hdiag i (s i).time ⟨(s i).time_mem.1, le_rfl⟩ (s i).point).2
    simpa only [finrank_euclideanSpace_fin, sub_zero,
      nhdsWithin_Ioc_eq_nhdsGT (s i).time_mem.1] using hh
  have hscaled1 (i : ℕ) : IsConservativeAdjointKernel
      (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time) (-(α / 4)) 0
      (rescaledKernel (m + 1) (K i) (s i).Q (s i).time) := by
    have hh := (hK i).parabolic_rescale (s i).Q (s i).Q_pos (s i).time
    have hlo : (s i).Q * (0 - (s i).time) ≤ -(α / 4) := by
      have hl := (s i).large
      dsimp only [α]
      simp only [zero_sub, mul_neg]
      nlinarith
    have hhi : 0 ≤ (s i).Q * ((s i).time - (s i).time) := by simp
    simpa only [finrank_euclideanSpace_fin] using hh.restrict hlo hhi
  have hscaled2 (i : ℕ) (r : ℝ) (hr : 0 < r) (_hr1 : r ≤ 1) (hsmall : 4 * r ^ 2 ≤ α) :
      IsConservativeAdjointKernel
        (rescaledMetricFamily
          (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
          (r ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr)) 0) (-1) 0
        (rescaledKernel (m + 1) (rescaledKernel (m + 1) (K i) (s i).Q (s i).time)
          (r ^ 2)⁻¹ 0) := by
    have hlo : (r ^ 2)⁻¹ * (-(α / 4) - 0) ≤ (-1 : ℝ) := by
      rw [sub_zero, mul_comm, ← div_eq_mul_inv]
      apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
      nlinarith
    have hh := (hscaled1 i).parabolic_rescale (r ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr)) 0
    have hhi : (0 : ℝ) ≤ (r ^ 2)⁻¹ * (0 - 0) := by simp
    simpa only [finrank_euclideanSpace_fin] using hh.restrict hlo hhi
  exact Compactness.selected_complete_kernel_contradiction hm ha hΓ hD c s K hK hscaled1
    hscaled2 (fun i => hV i (s i).time ⟨(s i).time_mem.1, le_rfl⟩ (s i).point) hzero

end RicciFlow.Pseudolocality
