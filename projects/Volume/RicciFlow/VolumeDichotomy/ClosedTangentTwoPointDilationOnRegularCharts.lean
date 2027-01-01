/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalTwoPointKernelDilation
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSynchronizedComparisons
import RicciFlow.VolumeDichotomy.ClosedOriginalLaterPoleRegularity

/-! # Two-pole dilation on arbitrary regular domains of the prescribed tangent charts -/
noncomputable section
open Function Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Geometry RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

open Classical in
/-- The pointwise two-pole equation on arbitrary open regular domains of two charts,
with the ordinary kernel and the distinguished density from the same metric flow. -/
def RegularChartTwoPointDilation {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (dens : F.SpaceTime → ℝ) (A B : F.RegularChart) {s d : ℝ} (hs : s ∈ A.times)
    (hd : d ∈ B.times) (W₀ : Opens A.Carrier) (W₁ : Opens B.Carrier) : Prop :=
  ∀ (y : W₀) (x : W₁),
    let g₀ := (A.metric s).restrictOpen W₀
    let g₁ := (B.metric d).restrictOpen W₁
    let f₀ (y : W₀) := -Real.log (pullFun A id dens (s,y.val)) -
      (n : ℝ)/2 * Real.log (4*Real.pi*(0-s))
    let f₁ (x : W₁) := -Real.log (pullFun B id dens (d,x.val)) -
      (n : ℝ)/2 * Real.log (4*Real.pi*(0-d))
    let Z (p : W₀) := A.toSpaceTime (p.val,⟨s,hs⟩)
    let X := B.toSpaceTime (x.val,⟨d,hd⟩)
    let k := F.regularPartHeatKernel
    let v := pullFun B id (fun z => k z (Z y))
    let u := A.chartValue (k X)
    (0-d) * (deriv (fun t => v (t,x.val)) d -
      g₁.inner x (gradientFun g₁ f₁ x) (gradientFun g₁ (fun z : W₁ => v (d,z.val)) x)) +
      (0-s) * (deriv (fun t => u t y.val) s - g₀.inner y
        (gradientFun g₀ (fun z : W₀ => u s z.val) y) (gradientFun g₀ f₀ y)) =
        (n : ℝ)/2 * k X (Z y)

namespace ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 2000000 in
-- The two-point family uses dependent chart and comparison-domain substitutions.
/-- On the almost-selfsimilar closed-source limit the dilation equation holds on
any two prescribed regular chart domains and at every strictly ordered pair of interior
times. The comparison maps needed to test both operators are constructed on shared rows. -/
theorem tangent_regular_charts_two_point_dilation {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (A B : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) {s d : ℝ} (hs : s ∈ interior A.lim.times) (hd : d ∈ interior B.lim.times)
    (prior : s < d) (W₀ : Opens A.lim.Carrier) (W₁ : Opens B.lim.Carrier) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    RegularChartTwoPointDilation R.flow (Module.finrank ℝ E) (nonterminalDensity hI R.conjugate)
      A.lim B.lim (interior_subset hs) (interior_subset hd) W₀ W₁ := by
  intro R hI y x
  let charts : Fin 2 → _ := ![A,B]
  obtain ⟨j,all⟩ := P.original_window_synchronized_slice_comparisons hb htimes σ hσ charts
  let θ (i : ℕ) := i + j
  have hθ : StrictMono θ := fun _ _ h => Nat.add_lt_add_right h j
  obtain ⟨c,dom,seq,maps⟩ := all 0 id strictMono_id s hs W₀ y
  obtain ⟨c',dom',seq',maps'⟩ := all 1 id strictMono_id d hd W₁ x
  have zero : d < 0 := ((htimes none).le (B.lim.times_subset (interior_subset hd))).2.trans_le hb
  obtain ⟨l₀,r₀,l,r,hl,hr,hlr,hsl,hrh,mid,wide⟩ :=
    closedRegularChart_exists_buffered_pole_window hd prior zero
  have law : RegularChartTwoPointDilation R.flow (Module.finrank ℝ E)
      (nonterminalDensity hI R.conjugate)
      A.lim B.lim (interior_subset hs) (interior_subset hd) c.domain c'.domain :=
    P.original_window_two_point_kernel_dilation_law hε good hb htimes σ hσ A θ hθ s hs y.val
      c seq maps B x.val d hd c' (seq'.trans seq.symm) maps' hl hr hlr
      hsl hrh mid wide
  rw [dom,dom'] at law
  exact law y x

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
