/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ShearRotation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.WeakSource

/-! # Intrinsic exponential shear decay from the six canonical rotation strains -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "E" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Exponentially small jets of the six rotation strains in fixed chart test slots imply
exponential smallness of the true trace-free tangential Ricci in the actual metric norm. -/
theorem tangentialRicciSmall_of_sixRotationStrains (hsol : PositiveSolitonChart g f)
    (hw : C.WeakSphericalGeometry)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) ∞₄ (𝓝 0))
    (hr : SixRotationStrainJets C.gram) : C.TangentialRicciSmall := by
  have hN : Tendsto (norm : E → ℝ) ∞₄ atTop := tendsto_comap
  have hsrc : ∀ᶠ x in ∞₄, x ∈ C.chart.source := by
    rw [C.source_eq]
    exact hN.eventually (eventually_gt_atTop _)
  have hG := hsrc.mono (fun x hx => C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx))
  obtain ⟨D, hD, b, hb, hrot⟩ := hr.uniform_first hG
  obtain ⟨k, hk⟩ := hw.inverse_bound
  obtain ⟨m, hm⟩ := C.levelRicciMean_polynomial hsol hw.scalar_jets hR
  have hbase : ExpSmall (fun s : ℝ => D * Real.exp (-b * s)) :=
    ⟨D, hD, b, hb, .of_forall (fun s => (abs_of_pos (mul_pos hD (Real.exp_pos _))).le)⟩
  obtain ⟨K, hK, a, ha, hK'⟩ := hbase.pow_mul (k + m)
  have hhalf := hR.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 / 2 by norm_num))
  let F := fun x : E => ∀ v w : TangentSpace I₄ (C.chart x),
    g.inner _ (gradFun g f (C.chart x)) v = 0 → g.inner _ (gradFun g f (C.chart x)) w = 0 →
    |C.tangentialShear x v w| ≤ (8 * K) * Real.exp (-a * ‖x‖) *
      √(g.inner _ v v) * √(g.inner _ w w)
  have htail : ∀ᶠ x in ∞₄, F x := by
    filter_upwards [hsrc, hN.eventually (eventually_ge_atTop (1 : ℝ)), hrot, hk, hm, hhalf,
      hN.eventually hK'] with x hx hx₁ hrot hco hμ hR' hKx
    let s := ‖x‖
    let δ := D * Real.exp (-b * s)
    have hδ : 0 ≤ δ := mul_nonneg hD.le (Real.exp_pos _).le
    have hm₁ : 1 ≤ s ^ m := one_le_pow₀ hx₁
    have hs₀ : 0 ≤ s := norm_nonneg x
    let d := (3 + |C.levelRicciMean x|) * δ
    have hd : 0 ≤ d := mul_nonneg (by positivity) hδ
    have hdiag (u v : E) (hu : ⟪x, u⟫_ℝ = 0) (hv : ⟪x, v⟫_ℝ = 0)
        (hn : ‖u‖ = 1) (hm' : ‖v‖ = 1) (ho : ⟪u, v⟫_ℝ = 0) :
        |C.shearForm x v v - C.shearForm x u u| ≤ d := by
      have h := hrot u v u v hn hm' hn hm'
      exact C.diagonal_shear_of_rotation hsol hx hx₁ hR'.le u v hu hv hn hm' ho h.1 h.2
    have hchart := C.shearForm_bound_of_orthogonal_diagonal hsol hx
      (lt_of_le_of_lt ((abs_le.mp hR'.le).2) (by norm_num)) hdiag
    have hmδ : s ^ k * (2 * d) ≤ (8 * K) * Real.exp (-a * s) := by
      have hsum : 3 + |C.levelRicciMean x| ≤ 4 * s ^ m := by
        change |C.levelRicciMean x| ≤ s ^ m at hμ
        linarith
      have hbounded : s ^ (k + m) * δ ≤ K * Real.exp (-a * s) :=
        (le_abs_self _).trans hKx
      calc
        _ ≤ s ^ k * (2 * ((4 * s ^ m) * δ)) := by dsimp [d]; gcongr
        _ = 8 * (s ^ (k + m) * δ) := by rw [pow_add]; ring
        _ ≤ _ := by linarith only [hbounded]
    intro v w hv hw'
    apply (C.intrinsic_shear_of_chart_bound hx (pow_nonneg hs₀ k) (by positivity : 0 ≤ 2 * d)
      hco hchart v w hv hw').trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmδ (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_comap.mp htail)
  exact ⟨8 * K, by positivity, a, ha, S, fun x hx => hS ‖x‖ hx.le x rfl⟩

end BryantBlueprint.NormalEndChart
