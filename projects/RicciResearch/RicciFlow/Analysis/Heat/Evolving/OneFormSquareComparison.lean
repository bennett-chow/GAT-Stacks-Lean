/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormUniqueness
import RicciFlow.Analysis.Heat.Evolving.HodgePropagator

/-! Squared-norm comparison for actual one-form heat solutions and the
constructed propagator, with only within-slab metric regularity. -/

noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The squared norm of a classical one-form heat solution is dominated by
the scalar evolution of its initial squared norm, including both endpoints. -/
theorem IsOneFormHeatSolution.normSq_le_kernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {s t : ℝ}
    (hK : IsEvolvingHeatKernel g s t K) (hst : s < t)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc s t ×ˢ univ))
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha)
    (hflow : ∀ r ∈ Ioo s t, ∀ x (v w : TangentSpace I x),
      HasDerivAt (fun q => (g q).inner x v w) (-2 * ricciTensor (g r) x v w) r) :
    ∀ r ∈ Icc s t, ∀ x,
      normSq0S (g r) x 1 (alpha r x) ≤
        kernelEvolution g K s (fun y => normSq0S (g s) y 1 (alpha s y)) r x := by
  let N := fun r x => normSq0S (g r) x 1 (alpha r x)
  have hN : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry N) (Icc s t ×ˢ univ) :=
    normSq_covariant_family_contMDiffOn g (fun r x => alpha r x) hg ha.smooth
  have hNd (r : ℝ) (hr : r ∈ Ioo s t) (x : M) :=
    oneForm_heat_norm_evolution g alpha (hflow r hr x) (ha.equation r hr x)
  apply subsolution_le_kernelEvolution_of_C2 hK le_rfl hst le_rfl N hN.continuousOn
    (fun r _ => (normSq0S_smooth (g r) (alpha r)).of_le (by simp))
    (fun r hr x => (hNd r hr x).differentiableAt) ?_ (N s)
    (normSq0S_smooth (g s) (alpha s)).continuous (fun _ => le_rfl)
  intro r hr x
  rw [(hNd r hr x).deriv,
    ← laplacian_levi_eq (g r) (normSq0S_smooth (g r) (alpha r)) x]
  exact sub_le_self _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (normSq0S_nonneg (g r) x 2 _))

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- Squared-norm comparison for the actual constructed one-form heat map. -/
theorem oneFormHeatMap_normSq_le_kernelEvolution
    (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc s t))
    (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc s t) r)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) (x : M) :
    normSq0S (g t) x 1 (oneFormHeatMap g hst hg hflow η x) ≤
      kernelEvolution g K s (fun y => normSq0S (g s) y 1 (η y)) t x := by
  have h := (oneFormHeatEvolution_isSolution g hst hg hflow η).normSq_le_kernelEvolution
    hK hst (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hz => ⟨hz.2, hz.1⟩))
    (fun r hr x v w => (hflow r ⟨hr.1.le, hr.2.le⟩ x v w).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)) t ⟨hst.le, le_rfl⟩ x
  simpa only [oneFormHeatEvolution_initial, oneFormHeatMap_apply] using h

end RicciFlow.Analysis.Heat.Evolving
