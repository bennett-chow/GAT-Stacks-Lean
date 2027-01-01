/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDE

/-! # Actual time smoothness inherited from classical heat regularity -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Classical joint heat regularity gives actual smoothness on each time line. -/
theorem contDiffOn_time_of_isHeatOn
    {D : RealTimeInterval} {G : MetricConnectionFamily (I := I) (M := M) ℝ}
    {v : ℝ → M → ℝ} (hv : IsHeatOn D G v) (x : M) :
    ContDiffOn ℝ ∞ (fun t => v t x) D.regular := by
  intro t ht
  have hn : D.regular ×ˢ (univ : Set M) ∈ 𝓝 (t,x) :=
    (D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩
  have hj := hv.jointSmooth.contMDiffAt hn
  have hc := hj.comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  have he : ContDiffAt ℝ ∞ (fun r => v r x) t := by
    rw [contMDiffAt_iff_contDiffAt] at hc
    exact hc
  exact he.contDiffWithinAt

/-- Actual heat equations on every compact interior subslab give smoothness
along each time line throughout the open interval. -/
theorem contDiffOn_time_of_classical_heat_subslabs
    (g : ℝ → SmoothRiemannianMetric I M) (v : ℝ → M → ℝ) {l u : ℝ}
    (hv : ∀ c, c ∈ Ioo l u → ∀ d, d ∈ Ioo l u → ∀ hcd : c ≤ d,
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily g) v)
    (x : M) : ContDiffOn ℝ ∞ (fun t => v t x) (Ioo l u) := by
  intro t ht
  let c := (l+t)/2
  let d := (t+u)/2
  have hc : c ∈ Ioo l u := by dsimp [c]; constructor <;> linarith [ht.1,ht.2]
  have hd : d ∈ Ioo l u := by dsimp [d]; constructor <;> linarith [ht.1,ht.2]
  have hcd : c ≤ d := by dsimp [c,d]; linarith [ht.1,ht.2]
  have hreg : t ∈ (RealTimeInterval.closed c d hcd).regular := by
    change c < t ∧ t < d
    dsimp [c,d]
    constructor <;> linarith [ht.1,ht.2]
  have htime := contDiffOn_time_of_isHeatOn (hv c hc d hd hcd) x
  exact (htime.contDiffAt
    ((RealTimeInterval.closed c d hcd).regular_isOpen.mem_nhds hreg)).contDiffWithinAt
end RicciFlow.VolumeDichotomy
