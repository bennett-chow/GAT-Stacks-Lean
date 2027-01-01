/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularityRebasedCharts
import RicciFlow.VolumeDichotomy.ClosedRegularityRowKernels

/-! # Genuine closed Ricci-flow rows on a rebased forward band -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

omit [ConnectedSpace N] in
/-- A band and its rescaling origin lying in the same old regular slab
produce the actual Ricci-flow contract on every assigned source row. -/
theorem CandidateCanonicalLimitWitness.closedForward_rebased_row_isRicciFlowOn
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (n j : ℕ)
    {α c a b : ℝ} (hc : 0 < c) (hα : α ∈ (classicalSlab n).regular)
    (hwin : ∀ s ∈ Icc a b, α + s / c ∈ (classicalSlab n).regular) :
    IsRicciFlowOn (fun s => scaleMetric c hc (W.closedComparisonMetric n j (α + s / c)))
      (Icc a b) := by
  let B := W.source
  let i := (W.tail n).offset+j
  have hold (s : ℝ) (hs : s ∈ (classicalSlab n).regular) :
      B.time i+s/B.scale i ∈ Ioo 0 B.T := by
    have hh := (W.tail n).regular j hs
    change B.time i+s/B.scale i ∈ Ioo 0 B.T at hh
    exact hh
  let pole := B.time i+α/B.scale i
  let scale := c*B.scale i
  have hscale : 0 < scale := mul_pos hc (B.scale_pos i)
  have hpole : pole ∈ (RealTimeInterval.closedOpen 0 B.T B.T_pos).carrier :=
    ⟨(hold α hα).1.le,(hold α hα).2⟩
  let S := parabolicSolution B.flow pole scale hscale hpole
  have hS := parabolicSolution_isSolutionOn B.flow B.isSolution pole scale hscale hpole
  have hreg : Icc a b ⊆ (parabolicInterval
      (RealTimeInterval.closedOpen 0 B.T B.T_pos) pole scale hpole).regular := by
    rw [parabolicInterval_closedOpen_regular B.T_pos hscale hpole]
    intro s hs
    have hh := hold (α + s / c) (hwin s hs)
    have he : pole+s/scale = B.time i+(α + s / c)/B.scale i := by
      dsimp only [pole,scale]
      ring
    have ht : pole+s/scale ∈ Ioo 0 B.T := by rw [he]; exact hh
    constructor
    · have hlo : -pole < s/scale := by linarith [ht.1]
      simpa only [mul_neg,mul_comm] using (lt_div_iff₀ hscale).mp hlo
    · have hhi : s/scale < B.T-pole := by linarith [ht.2]
      simpa only [mul_comm] using (div_lt_iff₀ hscale).mp hhi
  have hflow := nativeRicciFlowOn_of_solutionOn_regular_subset S hS hreg
  have heq : (fun s => scaleMetric c hc (W.closedComparisonMetric n j (α + s / c))) =
      S.family.metric := by
    funext s
    exact W.rebasedRegularity_row_metric_eq n j α c s hc
  rw [heq]
  exact hflow

end RicciFlow.VolumeDichotomy
