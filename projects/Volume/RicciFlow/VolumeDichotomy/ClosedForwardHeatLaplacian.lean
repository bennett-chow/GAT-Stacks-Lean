/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedForwardHeatDatum
import RicciFlow.VolumeDichotomy.PengLuKernelCompactness
import RicciFlow.VolumeDichotomy.CompactScalarOperatorConvergence
import RicciFlow.VolumeDichotomy.JointScalarOperators
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth

/-! # Uniform Laplacians of the actual transplanted compact initial data -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M]

/-- Pullback metric convergence supplies one bound for the actual Laplacians
of fixed transplanted data on every late closed row, uniformly over the entire
compact time band and the entire closed spatial source. -/
theorem InnerKernelComparison.eventually_closedForwardDatum_laplacian_bound
    {l H a b : ℝ} (hab : a < b)
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {h : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}
    (cmp : InnerKernelComparison l H g h Φ) (hwin : Icc a b ⊆ Ioo l H)
    (hg : MetricFamilyLocallySmoothOn g a b)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    {C : Set M} (hC : IsCompact C) (hzero : ∀ x ∉ C, φ x = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ y : N,
      |laplacian (LeviCivita (h j t)) (h j t) (closedForwardDatum (Φ j) φ) y| ≤ D := by
  let v : ℝ → M → ℝ := fun _ => φ
  have hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry v)
      (Icc a b ×ˢ univ) := (hφ.comp contMDiff_snd).contMDiffOn
  have hconv : ∀ K : Set M, IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, ∀ j ≥ n, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K m (cmp.extensionMetric j t) (g t) cmp.reference < ε := by
    intro K hK m ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.mp (cmp.jets K hK m ε hε)
    exact ⟨n, fun j hj t ht => hn j hj t (Ioo_subset_Icc_self (hwin ht))⟩
  have hOp := eventually_compact_scalar_operator_error_le cmp.reference cmp.extensionMetric g
    isCompact_Icc (uniqueDiffOn_Icc hab) hconv hg.contMDiffOn v hv hC zero_lt_one
  have hsp := joint_scalar_operators_continuousOn g (uniqueDiffOn_Icc hab) hg.contMDiffOn v hv
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn
    (hsp.fst.mono (Set.prod_mono Subset.rfl (subset_univ C)))
  let B := max 0 A
  have hB : 0 ≤ B := le_max_left _ _
  have hmodel (t : ℝ) (ht : t ∈ Icc a b) (x : M) (hx : x ∈ C) :
      |laplacian (LeviCivita (g t)) (g t) φ x| ≤ B := by
    exact (show |laplacian (LeviCivita (g t)) (g t) φ x| ≤ A by
      simpa only [Real.norm_eq_abs] using hA (t,x) ⟨ht,hx⟩).trans (le_max_right _ _)
  refine ⟨1+B, by positivity, ?_⟩
  filter_upwards [cmp.agrees C hC, hOp] with j hj hop
  obtain ⟨U, hU, hCU, hUs, hm⟩ := hj
  have hCs : C ⊆ (Φ j).source := hCU.trans hUs
  intro t ht y
  rw [closedForwardDatum_eq (Φ j) φ t]
  by_cases hy : y ∈ (Φ j) '' C
  · obtain ⟨x, hx, rfl⟩ := hy
    have hin : ∀ᶠ z in 𝓝 x, ∀ r s : TangentSpace 𝓘(ℝ, E) z,
        (cmp.extensionMetric j t).inner z r s =
          (h j t).inner (Φ j z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) z r)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) z s) := by
      filter_upwards [hU.mem_nhds (hCU hx)] with z hz
      exact hm t (Ioo_subset_Icc_self (hwin ht)) z hz
    rw [transportedScalar_laplacian (Φ j) v (cmp.extensionMetric j t) (h j t)
      (hCs hx) t hφ.contMDiffAt hin]
    calc
      _ = |(laplacian (LeviCivita (cmp.extensionMetric j t)) (cmp.extensionMetric j t) φ x -
          laplacian (LeviCivita (g t)) (g t) φ x) +
          laplacian (LeviCivita (g t)) (g t) φ x| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1+B := add_le_add (hop t ht x hx).1 (hmodel t ht x hx)
  · have hz := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (h j t)) (h j t)
      (transportedScalar_eventuallyEq_zero (Φ j) v hC hCs
        (fun _ _ x hx => hzero x hx) (mem_univ t) hy)
    rw [hz.1, abs_zero]
    positivity

end RicciFlow.VolumeDichotomy
