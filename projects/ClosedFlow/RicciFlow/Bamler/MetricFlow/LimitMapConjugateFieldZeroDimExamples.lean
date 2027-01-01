/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LimitMapConjugateFieldZeroDim
import RicciFlow.Bamler.MetricFlow.Lemma923MapMass

/-!
# Examples: Claim 9.23.8(a) in dimension `0` and in every dimension

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, Claim 9.23.8(a) (Definition 9.11(5) for `φ_∞`). Non-vacuity of
`LimitMapConjugateFieldZeroDim` (lane S7, part (a)).

* `pointRealization_conjugateField_of_heatField`, `pointRealization_subsingleton_spaceOpens`: the
  general dimension-`0` results applied to the `0`-dimensional `pointRealization` (which is not a
  chart realization), from `HeatField` (`pointRealization_heatField`) alone: every kernel
  extension of every limit map satisfies `ConjugateField`, and `M'` is a point.
* For a witness of smooth convergence at `x_∞` with `t(x_∞) < sup I^∞`, the realization exported
  by `Witness.exists_chartRealization_massPos` has limit maps, and every kernel extension of every
  limit map satisfies `ConjugateField` **in every chart dimension** (`_all`); in dimension `0`
  this is `_zero`. No hypothesis beyond the setting is used.
* Air's call: in a section where the chart dimension `n` is a variable, `ConjugateField` follows
  by `rcases Nat.eq_zero_or_pos n with h0 | hn` (passing `h0` to `_zero`, with no `subst`) and by
  `obtain rfl | hn := Nat.eq_zero_or_pos n` (passing `rfl`).
-/

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

section Point

variable {Φ : LimitMap pointRealization} {Cs : ℝ}

/-- **`ConjugateField` for `pointRealization` from `HeatField` alone** (Claim 9.23.8(a) in
dimension `0`, the general route of lane S7): `conjugateField_of_heatField_zero` with Air's
`pointRealization_heatField`, independently of Air's direct proof
`pointRealization_conjugateField`. -/
theorem pointRealization_conjugateField_of_heatField (X : KernelExtension Φ Cs) :
    X.ConjugateField :=
  X.conjugateField_of_heatField_zero rfl (pointRealization_heatField X)

/-- **`M'` is a point for `pointRealization`**, by `subsingleton_spaceOpens_of_heatField` (the
mass argument of Claim 9.23.8(a) in dimension `0`) with `pointRealization_heatField`. -/
theorem pointRealization_subsingleton_spaceOpens (X : KernelExtension Φ Cs) :
    Subsingleton pointRealization.spaceOpens :=
  X.subsingleton_spaceOpens_of_heatField rfl (pointRealization_heatField X)

/-- **The point masses of the limit kernels for `pointRealization`**: an extension exists, and for
window times `w₁ < w₂` every conjugate heat kernel `ν_{x;w₁}` from `X^∞_{w₂}` is the point mass at
`φ_{∞,w₁}(x')` (`kernel_singleton_eq_one_of_heatField`, every hypothesis discharged). -/
example : ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
    ∃ (h₁ : (-1 / 4 : ℝ) ∈ Ioo pointRealization.lo pointRealization.hi)
      (h₂ : (1 / 4 : ℝ) ∈ Ioo pointRealization.lo pointRealization.hi),
      ∀ x : pointPair.flow.Slice ⟨1 / 4, pointRealization.times_none h₂⟩,
        pointPair.flow.kernel ⟨-1 / 4, pointRealization.times_none h₁⟩
            ⟨1 / 4, pointRealization.times_none h₂⟩ (by norm_num) x
          {X.map (-1 / 4) h₁ ⟨⟨pointLimit.center, pointLimit.center_mem⟩,
            pointRealization.center_mem_space⟩} = 1 := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  have h₁ : (-1 / 4 : ℝ) ∈ Ioo pointRealization.lo pointRealization.hi :=
    show (-1 / 4 : ℝ) ∈ Ioo (-1 / 2) (1 / 2) by norm_num
  have h₂ : (1 / 4 : ℝ) ∈ Ioo pointRealization.lo pointRealization.hi :=
    show (1 / 4 : ℝ) ∈ Ioo (-1 / 2) (1 / 2) by norm_num
  exact ⟨Φ, Cs, X, h₁, h₂, fun x => X.kernel_singleton_eq_one_of_heatField rfl
    (pointRealization_heatField X) h₁ h₂ (by norm_num)
    ⟨⟨pointLimit.center, pointLimit.center_mem⟩, pointRealization.center_mem_space⟩ x⟩

end Point

section Witness

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : NNReal}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **Claim 9.23.8(a) for the witness's realization, in every dimension**: the realization of
`Witness.exists_chartRealization_massPos` has a limit map, and every kernel extension of every
limit map satisfies `KernelExtension.ConjugateField`
(`conjugateField_of_isChartRealization_all`), with no hypothesis beyond the setting. -/
example (hS : Setting P C J H) (wt : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf wt.point),
      Nonempty (LimitMap D) ∧
        ∀ (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs), X.ConjugateField := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    wt.exists_chartRealization_massPos hS hlt
  exact ⟨n, r, hr, _, _, L, D, D.exists_limitMap hmp, fun Φ Cs X =>
    X.conjugateField_of_isChartRealization_all hC hb hwk⟩

/-- **Claim 9.23.8(a) for the witness's realization in dimension `0`**
(`conjugateField_of_isChartRealization_zero`, the hypothesis `n = 0` passed as given). -/
example (hS : Setting P C J H) (wt : Witness C J hI hIn hcompat xInf)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (n : ℕ) (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{u} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf wt.point),
      Nonempty (LimitMap D) ∧
        (n = 0 → ∀ (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs), X.ConjugateField) := by
  obtain ⟨n, r, α, hr, hα, φ₀, hφ₀, ψ, hn, yk, hb, hwk, L, D, hC, hmp⟩ :=
    wt.exists_chartRealization_massPos hS hlt
  exact ⟨n, r, hr, _, _, L, D, D.exists_limitMap hmp, fun h0 Φ Cs X =>
    X.conjugateField_of_isChartRealization_zero h0 hC hb hwk⟩

end Witness

section AirCall

attribute [local instance] borelOf LocalFlowLimit.sigmaCompactSpace_opens
attribute [-instance] Subtype.instMeasurableSpace

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {xInf : (P none).flow.SpaceTime} {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}
  {n : ℕ} {rc : ℝ} {φ₀ : ℕ → ℕ}
  {ψ : ∀ k, (P (some (φ₀ k))).flow.RegularChart} {hn : ∀ k, (ψ k).dim = n}
  {yk : ∀ k, (ψ k).Carrier} {hrc : 0 < rc} {r₁ R₁ : ℝ}
  {L : ChartFlowLimit (fun k => ((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k))
    hrc r₁ R₁}
  {D : Realization P C J H L (fun k => ((xs (φ₀ k)).time : ℝ)) xInf xs}

/-- **Air's call with `rcases`**: with the chart dimension `n` a section variable, the case split
`rcases Nat.eq_zero_or_pos n with h0 | hn` reaches `ConjugateField` by passing `h0 : n = 0` to
`conjugateField_of_isChartRealization_zero` (no `subst`) and by S6 for `n > 0`. -/
example {α : ℝ} {Φ : LimitMap D} {Cs : ℝ} (X : KernelExtension Φ Cs)
    (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes) :
    X.ConjugateField := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact X.conjugateField_of_isChartRealization_zero h0 h hb hwk
  · have : NeZero n := ⟨hpos.ne'⟩
    exact X.conjugateField_of_isChartRealization h hb hwk

/-- **Air's call with `obtain rfl`**: after `obtain rfl | hn := Nat.eq_zero_or_pos n` the section
variable `n` is replaced by `0`, and `conjugateField_of_isChartRealization_zero` is called with
`rfl`. -/
example {α : ℝ} {Φ : LimitMap D} {Cs : ℝ} (X : KernelExtension Φ Cs)
    (h : D.IsChartRealization ψ hn yk)
    (hb : ∀ k, (((ψ k).toChartFlow (yk k) (xs (φ₀ k)).time).castDim (hn k)).Bounds rc α)
    (hwk : ∀ k, Icc (((xs (φ₀ k)).time : ℝ) - rc ^ 2) ((xs (φ₀ k)).time + rc ^ 2) ⊆
      (ψ k).openTimes) :
    X.ConjugateField := by
  obtain rfl | hpos := Nat.eq_zero_or_pos n
  · exact X.conjugateField_of_isChartRealization_zero rfl h hb hwk
  · have : NeZero n := ⟨hpos.ne'⟩
    exact X.conjugateField_of_isChartRealization h hb hwk

end AirCall

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
