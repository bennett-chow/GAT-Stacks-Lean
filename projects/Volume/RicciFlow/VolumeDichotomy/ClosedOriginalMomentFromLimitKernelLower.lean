/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMomentOfPhysicalKernelThreshold

/-! # The true first moments at the two prescribed comparison-chart points -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A lower bound on the actual ordinary limit kernel at the chosen pair yields
a uniform physical Dirac moment on sufficiently late rows at those same points.
The Nash floor is evaluated at the actual moving row pole and the actual age. -/
theorem original_row_moment_of_limit_kernel_lower
    (dim : 2 ≤ Module.finrank ℝ E) {a b : ℝ} (hb : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (pair : HeatKernelPairTendsto A B) (x : A.lim.Carrier) (y : B.lim.Carrier)
    {s t : ℝ} (st : s < t) (ht : t ∈ A.lim.times) (hs : s ∈ interior B.lim.times)
    (C Y : ℝ) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let k := R.flow.regularPartHeatKernel (A.lim.toSpaceTime (x,⟨t,ht⟩))
      (B.lim.toSpaceTime (y,⟨s,interior_subset hs⟩))
    let n := (Module.finrank ℝ E : ℝ)
    let Z := coarsePairGaussianCoefficient (Module.finrank ℝ E) (n/2)
    Real.exp (-C - n/2*Real.log (4*Real.pi*(t-s))) ≤ k →
    ∀ᶠ i in atTop, ∃ ht' : t ∈ (A.chart i).times, ∃ hs' : s ∈ (B.chart i).times,
      let u := ((A.chart i).slice ⟨t,ht'⟩ (A.toCarrier i x)).val
      let v := ((B.chart i).slice ⟨s,hs'⟩ (B.toCarrier i y)).val
      let g := P.metric (σ i)
      let K := P.originalKernel (σ i)
      (-Y ≤ pointedNashEntropy g K s t u) →
      (∫⁻ z, riemannianEDistOf (g s) v z ∂conjugateKernelMeasure g K t u s) ≤
        ENNReal.ofReal (Real.sqrt (64 * max 0
          (Real.log Z + (C+1) + Y + n/2 + n * Real.log (4*Real.pi))) * Real.sqrt (t-s)) := by
  intro R k n Z lower
  let c := n/2 * Real.log (4*Real.pi*(t-s))
  let low := Real.exp (-(C+1)-c)
  have strict : low < k := (Real.exp_lt_exp.mpr (show -(C+1)-c < -C-c by linarith)).trans_le lower
  have close := P.original_window_actual_two_point_kernel_converges hb htimes σ hσ A B pair x y
    st ht hs (k-low) (sub_pos.mpr strict)
  have hull := (htimes none).le (A.lim.times_subset ht)
  have rows := hσ.tendsto_atTop.eventually (P.eventually_physical_moment_of_kernel_threshold dim
    st (hull.2.trans_le hb).le)
  filter_upwards [close,rows] with i close_i cap
  obtain ⟨ht',hs',dist⟩ := close_i
  refine ⟨ht',hs',?_⟩
  intro u v g K floor
  have gt : low < K u t v s := by
    change |K u t v s - k| < k-low at dist
    linarith only [(abs_lt.mp dist).1]
  exact cap u v (C+1) Y gt.le floor

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
