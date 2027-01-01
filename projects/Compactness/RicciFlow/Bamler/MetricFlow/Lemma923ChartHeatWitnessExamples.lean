/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapMass
import RicciFlow.Bamler.MetricFlow.Lemma923MapExtension
import RicciFlow.Bamler.MetricFlow.Lemma923ChartHeatLift

/-!
# Examples: Definition 9.11(4) for `φ_∞` from the witness alone

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, Claim 9.23.8(b) (l.5918, proof l.5923). Composition of the mass input
(CP-M-c, `Witness.exists_chartRealization_massPos`) with lane L6b
(`KernelExtension.heatField_of_isChartRealization`).

In the setting of Section 9.4, for a witness of smooth convergence at `x_∞` with
`t(x_∞) < sup I^∞`, the realization exported by `Witness.exists_chartRealization_massPos` has limit
maps (`Realization.exists_limitMap`, Claim 9.23.3, whose hypothesis `MassPos` is exported), every
limit map has kernel extensions (`LimitMap.exists_kernelExtension`, Claim 9.23.5(a)), and every
kernel extension of every limit map satisfies the frozen `KernelExtension.HeatField`, with the
exported chart bounds `hb` and chart windows `hwk`, in that order. No hypothesis beyond the
setting is used.
-/

open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.ChartHeatWitnessExamples

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : NNReal}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **Claim 9.23.8(b) with no hypothesis beyond the setting**: the realization of
`Witness.exists_chartRealization_massPos` has a limit map with a kernel extension, and every
kernel extension of every limit map of it satisfies `KernelExtension.HeatField`. -/
example (hS : Setting P C J H) (w : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf w.point),
      Nonempty (LimitMap D) ∧
        ∀ (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs), X.HeatField := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    w.exists_chartRealization_massPos hS hlt
  exact ⟨n, r, hr, _, _, L, D, D.exists_limitMap hmp,
    fun _ _ X => X.heatField_of_isChartRealization hC hb hwk⟩

/-- **The same, with an explicit kernel extension**: some limit map of the exported realization
has a kernel extension (Claim 9.23.5(a)) satisfying `KernelExtension.HeatField`. -/
example (hS : Setting P C J H) (w : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf w.point) (Φ : LimitMap D) (Cs : ℝ)
      (X : KernelExtension Φ Cs), 0 < Cs ∧ X.HeatField := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    w.exists_chartRealization_massPos hS hlt
  obtain ⟨Φ⟩ := D.exists_limitMap hmp
  obtain ⟨Cs, hCs, ⟨X⟩⟩ := Φ.exists_kernelExtension
  exact ⟨n, r, hr, _, _, L, D, Φ, Cs, X, hCs, X.heatField_of_isChartRealization hC hb hwk⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.ChartHeatWitnessExamples

end
