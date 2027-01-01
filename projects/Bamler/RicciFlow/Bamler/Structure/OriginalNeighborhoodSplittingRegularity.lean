/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScaleNormalizedSplittingRegularity
import RicciFlow.Bamler.Entropy.ParabolicNeighborhoodNashLower
import RicciFlow.Bamler.MetricFlow.RicciFlowOn
import RicciFlow.Bamler.Transport.KernelNeighborhoodBridge
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # Uniform original-neighborhood curvature scales from splitting regularity -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open Bamler.SmoothFlow Bamler.MetricFlow
open scoped Manifold ContDiff NNReal ENNReal
universe u
namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- The original Nash anchor gives one curvature-scale bound throughout the same
full-flow neighborhood and at every smaller positive splitting tolerance. -/
theorem CanonicalSplittingRegularity.exists_original_neighborhood_curvature_scale
    {n Δ : ℕ} [NeZero n] (h : CanonicalSplittingRegularity.{u} n Δ)
    (Y τ₀ η : ℝ) (A Tm : ℝ≥0) (hτ₀ : 0 < τ₀) (hη : 0 < η) :
    ∃ δ : ℝ, δ ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (J : RealTimeInterval)
      (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) J)
      (hi : OrdConnected J.carrier) (_hregular : interior J.carrier ⊆ J.regular)
      (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
      (K : KernelFunction M) (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
      (a T : ℝ) (hT : IsGreatest J.carrier T) (_ha : a ∈ J.carrier) (p : M)
      (_hanchor : a ≤ T - τ₀) (_hpast : a ≤ T - (Tm : ℝ) - η ^ 2),
      -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p →
      let F := metricFlowOfRicciFlowOn hi hf hK
      let o : F.SpaceTime := ⟨⟨T, hT.1⟩, p⟩
      ∀ hbase : T - (Tm : ℝ) ∈ J.carrier,
      ∀ z ∈ F.parabolicNeighborhood o A Tm 0 hbase,
      ∀ (ε r : ℝ), ε ∈ Ioc (0 : ℝ) δ → r ∈ Ioc (0 : ℝ) (η / 2) →
        Icc (splittingStart z.time ε r) z.time ⊆ J.carrier →
        (IsStronglySplit S.base.metric K z.time ε r z.point ((n : ℤ) + 3 - Δ) ∨
          (IsScaleNormalizedAlmostStatic S K z.time ε r z.point ∧
            IsStronglySplit S.base.metric K z.time ε r z.point ((n : ℤ) + 1 - Δ))) →
        ENNReal.ofReal (δ * r) ≤ curvatureRadius S z.point z.time := by
  let Yloc := parabolicNeighborhoodNashLowerBudget n Y τ₀ A Tm 0 η
  obtain ⟨δ, hδ, hreg⟩ := h.exists_scaleNormalized_curvature_scale Yloc
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ J S hi hregular hf K hK a T hT ha p hanchor hpast hN
    F o hbase z hz ε r hε hr hwindow hgood
  have haT : a < T := hanchor.trans_lt (sub_lt_self T hτ₀)
  have hcarrier : Icc a T ⊆ J.carrier := hi.out ha hT.1
  have hS : IsSolutionOn S := hf.isSolutionOn_of_ordConnected hi haT hcarrier
  have hg : MetricFamilyLocallySmoothOn S.base.metric a T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hf.metric_local_extension hcarrier
  have hflow : Ioo a T ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hcarrier)).trans hregular
  let hKs := hK a T haT hcarrier
  have hpast0 : a ≤ T - (Tm : ℝ) := by nlinarith only [hpast, sq_nonneg η]
  have hztime : (z.time : ℝ) ∈ Icc a T :=
    ⟨hpast0.trans hz.choose, hT.2 z.time.2⟩
  let o' : SlabPoint M a T := (p, ⟨T, haT.le, le_rfl⟩)
  let z' : SlabPoint M a T := (z.point, ⟨z.time, hztime⟩)
  have htransport : z' ∈ transportNeighborhood S.base.metric K hKs o' A Tm 0 :=
    (mem_parabolicNeighborhood_evolvingMetricFlowOfSuperRicciFlowOn_iff
      hi _ _ _ haT.le ha hT.1 o' z' A Tm 0 hpast0).mp hz
  have hkernel : (z.point, (z.time : ℝ)) ∈
      kernelParabolicNeighborhood hKs (p, T) A Tm 0 :=
    (Set.ext_iff.mp (preimage_kernelParabolicNeighborhood_slab hKs o' A Tm 0) z').mpr
      htransport
  have hlocal : -Yloc ≤ pointedNashEntropy S.base.metric K (z.time - r ^ 2) z.time z.point := by
    simpa only [finrank_euclideanSpace_fin] using
      pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood S hS hKs hg hflow hcarrier
        (p, T) (z.point, (z.time : ℝ)) A Tm 0 hτ₀ hη hanchor hpast hkernel hr hN
  have hstart : splittingStart z.time ε r ≤ splittingStart z.time δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hε.1 hε.2) (sq_nonneg r)) _
  apply hreg M J S hi hregular hf K hK z.point z.time r hr.1
    ((Icc_subset_Icc hstart le_rfl).trans hwindow) hlocal
  rcases hgood with hs | ⟨hs, hsplit⟩
  · exact Or.inl (hs.mono hε.1 hε.2)
  · exact Or.inr ⟨hs.mono hε.2 hδ.2, hsplit.mono hε.1 hε.2⟩

end RicciFlow.Bamler.Structure
