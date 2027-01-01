/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedKernelContradiction
import RicciFlow.Pseudolocality.Kernel.SharedOutputConsumer
import RicciFlow.Pseudolocality.Kernel.SharedRescalingConsumer
import RicciFlow.Pseudolocality.Theorems.Normalization

/-! # Closed pseudolocality conditional on the unchanged shared producers -/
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

/-- The normalized closed theorem follows from the exact reviewed closed Ricci
kernel producer and parabolic kernel producer. These remain explicit premises;
this conditional theorem does not construct either shared producer. -/
theorem normalized_closed_pseudolocality_of_shared_producers
    {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a)
    (hkernel : ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M],
      ∀ {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
        (M := M) D) (b c : ℝ), closedRicciKernelForPseudolocalityStatement S b c)
    (hscale : ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M],
      ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) M)
        (K : KernelFunction M) (b c scale : ℝ) (hscale : 0 < scale) (t₀ : ℝ),
        parabolicKernelRescalingStatement g K b c scale hscale t₀) :
    NormalizedClosedPseudolocalityPlus.{u} (m + 1) a := by
  classical
  have hn : 2 ≤ m + 1 := by omega
  let Γ := max 1 (Analysis.CutoffProfile.derivBound ^ 2)
  have hΓ : 1 ≤ Γ := le_max_left _ _
  have hD : Analysis.CutoffProfile.derivBound ^ 2 ≤ Γ := le_max_right _ _
  let α := internalCoefficient (m + 1) a
  have hα : 0 < α := (internalCoefficient_bounds hn ha).1
  by_contra hfail
  obtain ⟨c, ⟨s⟩⟩ := exists_selected_closed_countersequence hn ha hΓ hfail
  have hg (i : ℕ) : IsRicciFlowOn (c i).g (Icc 0 (s i).time) := by
    apply (c i).flow.mono
    apply Icc_subset_Icc le_rfl
    exact (s i).time_mem.2.trans
      (pow_le_pow_left₀ (s i).duration_pos.le (s i).duration_le 2)
  let S : ∀ i, SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
      (M := (c i).M) (RealTimeInterval.closed 0 (s i).time (s i).time_mem.1.le) :=
    fun i => { base.metric := (c i).g }
  have hS (i : ℕ) : IsSolutionOn (S i) :=
    (hg i).isSolutionOn (uniqueDiffOn_Icc (s i).time_mem.1)
  have hproduce (i : ℕ) := hkernel (c i).M (S i) 0 (s i).time (s i).time_mem.1 (hS i)
    (fun _ ht => ht) (fun _ ht => ht) (Kernel.metricFamilyLocallySmoothOn_of_ricciFlow (hg i))
  choose K hK hA hR _hunique using hproduce
  have hVzero (i : ℕ) := Kernel.shared_outputs_harnack_and_terminal_boundary
    (S i) (K i) (s i).time_mem.1 (hA i) (hR i) (s i).point
  have hscaled1 (i : ℕ) : IsEvolvingHeatKernel
      (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time) (-(α / 4)) 0
      (rescaledKernel (m + 1) (K i) (s i).Q (s i).time) := by
    have hh := Kernel.rescaled_kernel_restricted_of_shared (c i).g (K i) (s i).Q_pos
      (s i).time (hscale (c i).M (c i).g (K i) 0 (s i).time (s i).Q (s i).Q_pos (s i).time)
      (s i).time_mem.1 (Kernel.metricFamilyLocallySmoothOn_of_ricciFlow (hg i)) (hK i)
      (c := -(α / 4)) (d := 0)
      (by have hl := (s i).large; simp only [zero_sub, mul_neg]; nlinarith)
      (by linarith) (by simp)
    simpa only [finrank_euclideanSpace_fin] using hh
  have hscaled2 (i : ℕ) (r : ℝ) (hr : 0 < r) (_hr1 : r ≤ 1) (hsmall : 4 * r ^ 2 ≤ α) :
      IsEvolvingHeatKernel
        (rescaledMetricFamily
          (rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time)
          (r ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr)) 0) (-1) 0
        (rescaledKernel (m + 1) (rescaledKernel (m + 1) (K i) (s i).Q (s i).time)
          (r ^ 2)⁻¹ 0) := by
    let g₁ := rescaledMetricFamily (c i).g (s i).Q (s i).Q_pos (s i).time
    let K₁ := rescaledKernel (m + 1) (K i) (s i).Q (s i).time
    have hg₁ : IsRicciFlowOn g₁ (Icc (-(α / 4)) 0) :=
      ((s i).rescaled_cylinder hα).1.mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
    have hlo : (r ^ 2)⁻¹ * (-(α / 4) - 0) ≤ (-1 : ℝ) := by
      rw [sub_zero, mul_comm, ← div_eq_mul_inv]
      apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
      nlinarith
    have hh := Kernel.rescaled_kernel_restricted_of_shared g₁ K₁
      (inv_pos.mpr (sq_pos_of_pos hr)) 0
      (hscale (c i).M g₁ K₁ (-(α / 4)) 0 (r ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr)) 0)
      (by linarith : -(α / 4) < 0)
      (Kernel.metricFamilyLocallySmoothOn_of_ricciFlow hg₁) (hscaled1 i)
      hlo (by norm_num : (-1 : ℝ) < 0) (by simp)
    simpa only [finrank_euclideanSpace_fin] using hh
  exact Compactness.selected_closed_kernel_contradiction hm ha hΓ hD c s K hK hscaled1
    hscaled2 (fun i => (hVzero i).1)
    (fun i => by simpa only [finrank_euclideanSpace_fin] using (hVzero i).2)

end RicciFlow.Pseudolocality
