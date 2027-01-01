/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalHeatBarrier
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesCompactExamples

/-!
# Non-vacuity of the chart-Lipschitz bounds of the local heat barrier

On the static flat circle `(ℝ/ℤ, dθ²)` (`Bamler.StdParabolic.StaticCircle.staticCircle`, Ricci
flat by `ricciTensor_flatMetric`), every hypothesis of the chart-Lipschitz theorems of
`LocalHeatBarrier` is discharged:
* `staticCircle_hpde`, `staticCircle_abs_ricci_le`: the Ricci flow equation on every closed slab
  and `|Ric| ≤ K g` for every `K ≥ 0`, everywhere;
* `staticCircle_locallyLipschitzOn_chart_localHeatBarrier`: the consumer form of
  `locallyLipschitzOn_chart_localHeatBarrier_Ioo` (protected domain the whole circle, `K = 0`),
  for every centre, chart, `A r > 0`, `C` and slab;
* `staticCircle_locallyLipschitzOn_chart_localHeatBarrier_of_ball`: the consumer form under the
  hypotheses of `exists_local_heat_cutoff_with_barrier_of_isCompact`
  (`locallyLipschitzOn_chart_localHeatBarrier_of_ball`), with `A = localHeatCutoffScale α K`;
* `staticCircle_continuousOn_localHeatBarrier`: continuity on the closed slab;
* `staticCircle_localHeatBarrier_initial_centre`: the barrier is `1` at `(a, O)`, so it is not
  the zero function.
-/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open Bamler.StdParabolic.StaticCircle (staticCircle ricciTensor_flatMetric)
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Geometry.LocalBarrier.Examples

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- The static flat circle solves the Ricci flow equation on every closed slab, in the form of
the hypothesis `hpde` of the local barrier results. -/
theorem staticCircle_hpde (a b : ℝ) :
    ∀ s ∈ Icc a b, ∀ x : AddCircle (1 : ℝ), ∀ v w : TangentSpace 𝓘(ℝ, ℝ) x,
      HasDerivWithinAt (fun u => (staticCircle u).inner x v w)
        ((-2 : ℝ) * ricciTensor (staticCircle s) x v w) (Icc a b) s := by
  intro s _ x v w
  change HasDerivWithinAt (fun _ => AddCircle.flatMetric.inner x v w)
    ((-2 : ℝ) * ricciTensor AddCircle.flatMetric x v w) (Icc a b) s
  rw [ricciTensor_flatMetric, mul_zero]
  exact hasDerivWithinAt_const s _ _

/-- The static flat circle satisfies `|Ric| ≤ K g` everywhere, for every `K ≥ 0`. -/
theorem staticCircle_abs_ricci_le {K : ℝ} (hK : 0 ≤ K) (s : ℝ) (x : AddCircle (1 : ℝ))
    (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    |ricciTensor (staticCircle s) x v v| ≤ K * (staticCircle s).inner x v v := by
  change |ricciTensor AddCircle.flatMetric x v v| ≤ K * AddCircle.flatMetric.inner x v v
  rw [ricciTensor_flatMetric, abs_zero]
  exact mul_nonneg hK (metric_inner_self_nonneg _ x v)

/-- **Non-vacuity of the consumer form** (`locallyLipschitzOn_chart_localHeatBarrier_Ioo`): on
the static flat circle, for every centre `O`, chart centre `x`, slab `[a, b]`, `A r > 0` and
`C`, the barrier is locally Lipschitz on `Ioo a b ×ˢ interior target`; the protected domain is
the whole circle, with `K = 0` and `R₀ = 8 A r`. -/
theorem staticCircle_locallyLipschitzOn_chart_localHeatBarrier (O x : AddCircle (1 : ℝ))
    {a b r A : ℝ} (C : ℝ) (hAr : 0 < A * r) :
    LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt 𝓘(ℝ, ℝ) x).target)
      (fun z : ℝ × ℝ => localHeatBarrier staticCircle O a r A C z.1
        ((extChartAt 𝓘(ℝ, ℝ) x).symm z.2)) :=
  locallyLipschitzOn_chart_localHeatBarrier_Ioo staticCircle (C := C) (R₀ := 8 * A * r) le_rfl
    O (staticCircle_hpde a b) (Ω := univ)
    (fun s _ y _ v => staticCircle_abs_ricci_le le_rfl s y v) (fun _ _ => subset_univ _) hAr
    (by linarith) x

/-- **Non-vacuity of the form under the hypotheses of the barrier construction**
(`locallyLipschitzOn_chart_localHeatBarrier_of_ball`): on the static flat circle, for every
`r, α > 0`, `K ≥ 0`, slab `[a, b]` of duration `≤ r²`, centre `O` and `C`, the barrier with
`A = localHeatCutoffScale α K` is locally Lipschitz on `Ioo a b ×ˢ interior target` in every
chart. -/
theorem staticCircle_locallyLipschitzOn_chart_localHeatBarrier_of_ball (O : AddCircle (1 : ℝ))
    {a b r α K : ℝ} (C : ℝ) (hr : 0 < r) (hα : 0 < α) (hK : 0 ≤ K) (hab : a ≤ b)
    (hdur : b - a ≤ r ^ 2) :
    ∀ x : AddCircle (1 : ℝ), LocallyLipschitzOn (Ioo a b ×ˢ interior (extChartAt 𝓘(ℝ, ℝ) x).target)
      (fun z : ℝ × ℝ => localHeatBarrier staticCircle O a r (localHeatCutoffScale α K) C z.1
        ((extChartAt 𝓘(ℝ, ℝ) x).symm z.2)) :=
  locallyLipschitzOn_chart_localHeatBarrier_of_ball staticCircle C hr hα hK hab hdur
    (staticCircle_hpde a b) O
    (fun s _ y _ v => staticCircle_abs_ricci_le (div_nonneg hK (sq_nonneg r)) s y v)

/-- Continuity of the barrier on the closed slab, on the static flat circle. -/
theorem staticCircle_continuousOn_localHeatBarrier (O : AddCircle (1 : ℝ)) {a b r A : ℝ}
    (C : ℝ) :
    ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) => localHeatBarrier staticCircle O a r A C p.1 p.2)
      (Icc a b ×ˢ univ) :=
  continuousOn_localHeatBarrier staticCircle (C := C) (R₀ := 4 * A * r) le_rfl O
    (staticCircle_hpde a b) (Ω := univ)
    (fun s _ y _ v => staticCircle_abs_ricci_le le_rfl s y v) (fun _ _ => subset_univ _) le_rfl

/-- The barrier on the static flat circle is `1` at its centre at the initial time, so the
Lipschitz statements above are about a non-zero function. -/
theorem staticCircle_localHeatBarrier_initial_centre (O : AddCircle (1 : ℝ)) {a r A : ℝ}
    (C : ℝ) (hAr : 0 < A * r) : localHeatBarrier staticCircle O a r A C a O = 1 :=
  localHeatBarrier_initial_centre staticCircle O C hAr

/-- A concrete instance: `[a, b] = [0, 1]`, `r = α = 1`, `K = 0`, centre `0`, and the decay
constant of the barrier construction in dimension one. -/
example : ∀ x : AddCircle (1 : ℝ),
    LocallyLipschitzOn (Ioo (0 : ℝ) 1 ×ˢ interior (extChartAt 𝓘(ℝ, ℝ) x).target)
      (fun z : ℝ × ℝ => localHeatBarrier staticCircle 0 0 1 (localHeatCutoffScale 1 0)
        (localHeatCutoffDecay 1 1 0) z.1 ((extChartAt 𝓘(ℝ, ℝ) x).symm z.2)) :=
  staticCircle_locallyLipschitzOn_chart_localHeatBarrier_of_ball 0 _ one_pos one_pos le_rfl
    zero_le_one (by norm_num)

end RicciFlow.Geometry.LocalBarrier.Examples
