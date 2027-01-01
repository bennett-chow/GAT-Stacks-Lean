/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyPhysicalGauge
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticPositiveEnergy
import RicciFlow.Analysis.Heat.Evolving.VolumeControlledKernel

/-! # Existence of a classical kernel in physical canonical coordinates

Hamilton's identity and nonnegative scalar curvature bound logarithmic volume
variation on the entire flow. The resulting kernel is defined on the original
four-manifold for every prescribed closed time slab. -/

noncomputable section
open Set Bundle Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Metric.Family
open scoped Topology ContDiff Manifold
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (H : SmoothCylindricalModel g f)

section
variable [ConnectedSpace M]
local notation "G" => canonicalMetricFamily g (-f) 0 H.complete H.steady

theorem locallySmoothOn_steady_canonical : LocallySmoothOn G univ := by
  have hF := isRicciFlowOn_steady_canonical_univ g f H.complete H.steady
  intro p _
  have hab : p.1 - 1 < p.1 + 1 := by linarith
  have hT : p.1 ∈ Ioo (p.1 - 1) (p.1 + 1) := ⟨by linarith,by linarith⟩
  obtain ⟨U,hU,l,hl,he⟩ := hF.locallySmooth _ (mem_univ _) _ (mem_univ _) hab.le p
    ⟨Ioo_subset_Icc_self hT,mem_univ _⟩
  let W := U ∩ (Ioo (p.1 - 1) (p.1 + 1) ×ˢ (univ : Set M))
  exact ⟨W,inter_mem hU ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hT,mem_univ _⟩),
    l,hl.mono inter_subset_left,fun z hz _ => he z hz.1 ⟨Ioo_subset_Icc_self hz.2.1,mem_univ _⟩⟩

/-- On every nondegenerate closed slab the physical volume rate is equal to
minus the pulled-back scalar curvature, including both endpoints. -/
theorem canonical_volumeRate {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (x : M) :
    volumeRateWithin G a b t x = -metricScalarAt g
      (canonicalFlowMap g (-f) 0 H.complete H.steady t x) := by
  have htime : t ∈ canonicalTimeDomain 0 := by simp [canonicalTimeDomain]
  rw [volumeRateWithin_eq_half_trace_of_smooth_collar G isOpen_univ
    H.locallySmoothOn_steady_canonical.contMDiffOn hab (subset_univ _) ht,
    (isRicciFlowOn_steady_canonical_univ g f H.complete H.steady).traceTimeDerivMetric_eq
      (t := t) (by simp) x, canonicalMetricFamily_eq g (-f) 0 H.complete H.steady htime,
    canonicalMetric_scalar]
  simp [canonicalFlowParameter_of_zero]

/-- Every compact time slab has a jointly smooth physical heat kernel with
the actual backward conjugate equation and bounded compact-data evolutions. -/
theorem exists_canonical_twoTime_kernel {a b : ℝ} (hab : a < b) :
    ∃ K : KernelFunction M, VolumeControlledKernel G a b K := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨C,hC,henergy⟩ := H.exists_positive_hamiltonEnergy
  apply exists_volumeControlledKernel_of_volumeRateBound p (by simp) hab _
    H.locallySmoothOn_steady_canonical hC.le
  intro t ht x
  rw [H.canonical_volumeRate hab ht x,abs_neg,abs_of_nonneg (H.scalar_nonneg _)]
  rw [← henergy (canonicalFlowMap g (-f) 0 H.complete H.steady t x)]
  exact le_add_of_nonneg_right (metric_inner_self_nonneg g _ _)

end
end BryantBlueprint.SmoothCylindricalModel
