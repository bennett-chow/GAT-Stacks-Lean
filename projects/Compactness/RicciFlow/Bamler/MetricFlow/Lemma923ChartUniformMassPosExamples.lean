/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformMassPos
import RicciFlow.Bamler.MetricFlow.Lemma923ChartHeatLift

/-!
# Examples for UC4, the uniform chart realization with `MassPos`

Consumers of `Witness.exists_uniform_chartRealization_massPos` (module
`Lemma923ChartUniformMassPos`, UC4 of the L7-W plan the project notes), with every
exported conjunct used, as the assembly of `lemma923_chart_uniform` (UC-G) will use them.

- `exists_parabolicBall_subset_range_heatField`: in the setting of Section 9.4, for a witness of
  smooth convergence at `x_∞` with `t(x_∞) < sup I^∞`, ONE two-sided parabolic ball
  `P^*(x_∞; ρ_W)`, a neighbourhood of `x_∞` with `ρ_W` chosen before the subsequence, lies, along
  EVERY subsequence `σ`, in the image of `φ_∞` of a kernel extension `X` of a limit map of UC4's
  realization, and `X` has the heat field of Claim 9.23.8(b). It uses `MassPos` (limit maps,
  `Realization.exists_limitMap`), `UniformShape` (UC7,
  `KernelExtension.parabolicBall_subset_range_of_uniformShape`), and the chart realization with
  the bounds `hb` and chart windows `hwk`, in that order (L6b,
  `KernelExtension.heatField_of_isChartRealization`, with the named arguments of risk R9 on the
  `σ`-reindexed realization). The chart-point equations `happ` are the remaining conjunct; UC-G
  uses them for `x_∞ ∈ R^∞`.

Labels: P for the consumer of UC4; the UC7 step is C through CP-B's corrected domain. No K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.ChartUniformMassPosExamples

open ChartFlow

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **UC4 feeds UC7 and L6b along every subsequence.** In the setting of Section 9.4, for a
witness of smooth convergence at `x_∞` with `t(x_∞) < sup I^∞`, there is `ρ_W > 0`, chosen before
the subsequence, such that `P^*(x_∞; ρ_W)` is a neighbourhood of `x_∞` and, along every
subsequence `σ`, UC4's realization `D` has a limit map `Φ` and a kernel extension `X` of `Φ` with
the heat field of Claim 9.23.8(b) and `P^*(x_∞; ρ_W) ⊆ φ_∞(M' × I')`. The radius is
`ρ_W = min (centreRadius H δu ρu A') √(t(x_∞) - s₀)` for UC4's shape `(δu, ρu, A')` and a time
`s₀ < t(x_∞)` of `I^∞`. -/
theorem exists_parabolicBall_subset_range_heatField (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (ρW : ℝ≥0) (hb : (xInf.time : ℝ) - ((ρW ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times),
      (P none).flow.parabolicBall xInf ρW hb ∈ 𝓝 xInf ∧
      ∀ σ : ℕ → ℕ, StrictMono σ →
        ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
          (L : ChartFlowLimit c hr (terminalRadius n r / 8) (4 * (Real.sqrt (distortion n) * r)))
          (D : Realization (fun o => P (o.map σ)) (C.reindex (Option.map σ)) J H L τ xInf
            (fun k => w.point (σ k)))
          (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs),
          X.HeatField ∧ (P none).flow.parabolicBall xInf ρW hb ⊆ range X.toSpaceTime := by
  obtain ⟨r, hr, α, δu, ρu, A', -, hδu, hρu, -, hU⟩ :=
    w.exists_uniform_chartRealization_massPos hS hlt
  -- the radius `ρ_W`, fixed before `σ`
  obtain ⟨s₀, hs₀, hs₀T⟩ := hS.leftOpen none xInf.time ((P none).subset xInf.time.2)
  have hgap : 0 < (xInf.time : ℝ) - s₀ := sub_pos.2 hs₀T
  have hρW0 : (0 : ℝ) < min (centreRadius.{u} H δu ρu A') (Real.sqrt ((xInf.time : ℝ) - s₀)) :=
    lt_min (centreRadius_pos hδu hρu) (Real.sqrt_pos.2 hgap)
  set ρW : ℝ≥0 := Real.toNNReal (min (centreRadius.{u} H δu ρu A')
    (Real.sqrt ((xInf.time : ℝ) - s₀))) with hρWdef
  have hρW : 0 < ρW := Real.toNNReal_pos.2 hρW0
  have hρWc : (ρW : ℝ) = min (centreRadius.{u} H δu ρu A') (Real.sqrt ((xInf.time : ℝ) - s₀)) :=
    Real.coe_toNNReal _ hρW0.le
  have hb : (xInf.time : ℝ) - ((ρW ^ 2 : ℝ≥0) : ℝ) ∈ (P none).times := by
    have hsq : ((ρW ^ 2 : ℝ≥0) : ℝ) ≤ (xInf.time : ℝ) - s₀ := by
      rw [NNReal.coe_pow, hρWc]
      calc (min (centreRadius.{u} H δu ρu A') (Real.sqrt ((xInf.time : ℝ) - s₀))) ^ 2
          ≤ (Real.sqrt ((xInf.time : ℝ) - s₀)) ^ 2 :=
            pow_le_pow_left₀ hρW0.le (min_le_right _ _) 2
        _ = (xInf.time : ℝ) - s₀ := Real.sq_sqrt hgap.le
    have hnn : (0 : ℝ) ≤ ((ρW ^ 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    exact hS.fullyDefined none ((hS.ordConnected none).out hs₀ ((P none).subset xInf.time.2)
      ⟨by linarith, by linarith⟩)
  refine ⟨ρW, hb, (P none).flow.parabolicBall_mem_nhds xInf ρW hρW hb, fun σ hσ => ?_⟩
  -- along `σ`: UC4, the limit map (`MassPos`), the kernel extension, L6b and UC7
  obtain ⟨n, φ₀, hφ₀, ψ, hn, yk, hbd, hwk, -, L, D, hC, hmp, hsh⟩ := hU σ hσ
  obtain ⟨Φ⟩ := D.exists_limitMap hmp
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  exact ⟨n, r, hr, _, _, L, D, Φ, Cs, X,
    KernelExtension.heatField_of_isChartRealization (P := fun o => P (o.map σ))
      (C := C.reindex (Option.map σ)) (xs := fun k => w.point (σ k)) (φ₀ := φ₀) (ψ := ψ)
      (L := L) (D := D) X hC hbd hwk,
    X.parabolicBall_subset_range_of_uniformShape hsh hρW (by rw [hρWc]; exact min_le_left _ _)
      hb⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.ChartUniformMassPosExamples

end
