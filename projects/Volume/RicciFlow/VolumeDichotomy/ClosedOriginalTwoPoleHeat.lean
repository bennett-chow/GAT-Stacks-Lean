/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatTwoPoleOscillation
import RicciFlow.VolumeDichotomy.ClosedOriginalPoleBallKernelCap

/-! # Two-point comparison for the actual original closed kernels on terminal windows -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Fix the terminal window, spatial buffer and minimum heat radius. Every
late original row compares the heat integrals at two physical poles, for all
smooth earlier seeds. The error uses the ordinary earlier gradient excess. -/
theorem eventually_original_two_pole_heat_difference (hdim : Module.finrank ℝ E = 4)
    (A R : ℝ≥0) (hA : 1 ≤ A) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      ∀ (x : (P.poleRows (some k)).flow.SpaceTime) (_ : (x.time : ℝ) < h)
        (hp : h - (A^2 : ℝ≥0) ∈ (P.poleRows (some k)).times),
        x ∈ (P.poleRows (some k)).flow.parabolicBall (P.terminalRow k) A hp →
        ∀ (r : ℝ≥0), r < R → ∀ y : N, riemannianEDistOf (P.metric k x.time) x.point.val y ≤ r →
        ∀ ρ ∈ Icc α (((R+A : ℝ≥0) : ℝ)/2), ∀ φ : N → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ φ →
          let s := (x.time : ℝ) - ρ^2
          let μ (p : N) := conjugateKernelMeasure (P.metric k) (P.originalKernel k) x.time p s
          let D := ∫ w, max (Real.sqrt (normGradSqFun (P.metric k s) φ w) - 1) 0
            ∂sliceVolume (P.metric k) s
          |(∫ z, φ z ∂μ x.point.val) - ∫ z, φ z ∂μ y| ≤ (1 + C * D) * r := by
  obtain ⟨C,hC,cap⟩ := P.eventually_original_spatial_ball_kernel_cap hdim A R hA hα
  have depth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  refine ⟨C,hC,?_⟩
  let first := (A : ℝ)^2 + ((R+A : ℝ≥0) : ℝ)^2 - h
  filter_upwards [cap, depth.eventually (eventually_ge_atTop first)]
    with k density deep
  intro x past hp inside r buffer y near ρ lag φ smooth s μ D
  let a := -((P.depth k : ℝ) + 1)
  have start : a ≤ s := by
    have low : h - (A^2 : ℝ≥0) ≤ (x.time : ℝ) := inside.1
    have pos := hα.trans_le lag.1
    have le := pow_le_pow_left₀ pos.le lag.2 2
    rw [NNReal.coe_pow] at low
    dsimp only [a,s]
    dsimp only [first] at deep
    nlinarith [sq_nonneg (((R+A : ℝ≥0) : ℝ))]
  have lagPos : s < x.time := sub_lt_self _ (sq_pos_of_pos (hα.trans_le lag.1))
  have closed := start.trans (lagPos.le.trans past.le)
  have hg := (P.ricciFlow k).locallySmooth a (left_mem_Icc.mpr closed) h
    (right_mem_Icc.mpr closed) closed
  have super (u : ℝ) (hu : u ∈ Ioo s (x.time : ℝ)) (p : N) (v : TangentSpace 𝓘(ℝ,E) p) :
      -2 * ricciTensor (P.metric k u) p v v ≤ deriv (fun t => (P.metric k t).inner p v v) u := by
    have inner : u ∈ Ioo a h := ⟨start.trans_lt hu.1,hu.2.trans past⟩
    exact (((P.ricciFlow k).equation u (Ioo_subset_Icc_self inner) p v v).hasDerivAt
      (Icc_mem_nhds inner.1 inner.2)).deriv.ge
  apply closedHeat_two_pole_difference_of_ball_kernel_cap (P.originalKernel_on_slab k) hg
    start lagPos past.le φ smooth super x.point.val y r.coe_nonneg buffer
    (by simpa only [ENNReal.ofReal_coe_nnreal] using near) hC.le
  intro z hz w
  change riemannianEDistOf (P.metric k x.time) x.point.val z < ENNReal.ofReal (R : ℝ) at hz
  rw [ENNReal.ofReal_coe_nnreal] at hz
  exact density x past hp inside z hz ρ lag w

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
