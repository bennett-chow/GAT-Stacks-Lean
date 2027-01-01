/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartSmoothOverlap
import DifferentialGeometry.Geometry.Metric.Pullback.CoefficientConvergence

/-! # Convergence of the actual metrics in moving inverse branches of a marked sheet -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology ContDiff NNReal
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}

/-- If a single global sheet is expressed in a chart by inverse coordinates
converging to the identity, all jets of its physical pullback metric converge
to the metric of the actual limiting slice in the given marking. -/
theorem mapCInf_sheet_metric_in_coordinates
    (K : ConvergenceChart (B.subsequencePairs ρ) C J) {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (hK : t ∈ interior K.lim.times)
    {s : ℕ → Euc 4 → S.Space}
    (d : PartialDiffeomorph (𝓡 4) (𝓡 K.lim.dim) (Euc 4) K.lim.Carrier ∞)
    {V : Set (Euc 4)} (hV : IsOpen V) (hVU : V ⊆ d.source)
    {b : ℕ → Euc 4 → Euc 4} (hb : MapCInfConvergenceOnCompacts V b id)
    (hbc : ∀ n, ContDiffOn ℝ ∞ (b n) V)
    (he : ∀ᶠ n in atTop, MapsTo (b n) V d.source ∧
      ∀ x ∈ V, B.chartPointAt K n (r n) (d (b n x)) = s n x) :
    MapCInfConvergenceOnCompacts V
      (fun n => pullbackMetricCoefficients (R.physicalMetricFamily (B.index (ρ n)) (r n)) (s n))
      (pullbackMetricCoefficients (K.lim.metric t) d) := by
  let G n := R.physicalMetricFamily (B.index (ρ n)) (r n)
  let g n := K.pulledMetricAt n (r n)
  let p n := B.chartPointAt K n (r n)
  have hH := (K.metricCInf_at_tendsto_time hK hr).pullback_coefficients d.open_source
    d.contMDiffOn_toFun
  have hconv := hb.pullbackForm_comp_fderiv_locally d.open_source hH (fun L _ hLV =>
    ⟨V, hV, hLV, Subset.rfl, he.mono fun n hn => ⟨hbc n, hn.1⟩⟩) contDiffOn_id
    (fun n => contDiffOn_pullback_metric_coefficients (g n) d.open_source d.contMDiffOn_toFun)
    (contDiffOn_pullback_metric_coefficients (K.lim.metric t) d.open_source d.contMDiffOn_toFun) hVU
  apply hconv.congr_eventually hV
  · filter_upwards [he, B.eventually_chartPointAt_pullMetric K hK hr (d 0)] with n hn hg
    intro x hx
    have hd := d.contMDiffOn_toFun.contMDiffAt (d.open_source.mem_nhds (hn.1 hx))
    have hm := (hbc n).contDiffAt (hV.mem_nhds hx)
    obtain ⟨hp, hpg⟩ := hg.2
    change localPullMetric (G n) (p n) hp = g n at hpg
    have heq : s n =ᶠ[𝓝 x] p n ∘ d ∘ b n := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact (hn.2 y hy).symm
    rw [pullbackMetricCoefficients_eq_of_eventuallyEq (G n) heq]
    change pullbackMetricCoefficients (G n) (p n ∘ d ∘ b n) x = _
    ext v w
    rw [pullbackMetricCoefficients_apply, pullbackForm_apply, pullbackMetricCoefficients_apply]
    rw [mfderiv_comp x (hp.contMDiff.mdifferentiableAt (by simp))
      ((hd.comp x hm.contMDiffAt).mdifferentiableAt (by simp)),
      mfderiv_comp x (hd.mdifferentiableAt (by simp)) (hm.contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    change _ = (g n).inner _ _ _
    rw [← hpg]
    rfl
  · intro x _
    ext v w
    simp

end BryantBlueprint.PhysicalSourceSlabs
