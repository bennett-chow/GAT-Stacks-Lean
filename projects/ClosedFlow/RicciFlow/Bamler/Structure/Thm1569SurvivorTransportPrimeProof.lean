/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PrimeNoAntecedents

/-! # Theorem 15.69: the dilation flow transports the potential on survivors, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69, paragraph
"Next, suppose that `Δ ≥ 3`" (TeX l.5722–5724: "again as in the proof of Theorem 15.60, we obtain
that for any maximal trajectory `γ` of `τ∂_t - τ∇f_∞` and `a > 0` we have
`d/ds 𝒩_{γ(s)}(a 𝔱(γ(s))) = 0`"), i.e. the Fubini step of Claim 15.65 (TeX l.5530–5541) with the
field `∂_𝔱` replaced by `∂_𝔱 - ∇f`.

The frozen leaf `Thm1569SurvivorTransportStatement'` (`Thm1569PrimeNoAntecedents.lean`) is closed
in `thm1569SurvivorTransport'_of_children` over three children.

## Why this is not an adapter of `thm1560SurvivorTransport`

`Thm1560SurvivorTransportStatement` (proved, `Thm1560SurvivorTransportProof.lean`) moves points
along `∂_𝔱`-worldlines of `thm1560Spacetime` at a **fixed** scale `τ`, under `Ric = 0` and
`∂_𝔱 K = 0` (`Thm1560RicciFlatOn`, `Thm1560KernelIdentity`), so the survival map preserves both
`dg` and `K`. In 15.69 the points move along flow lines of `∂_𝔱 - ∇f` (`Thm1569IsFlowLine`,
survivors `thm1569Survivors`), the scales are `τᵢ = a·(-σᵢ)`, `Ric ≠ 0`, and with
`λ = σ₂/σ₁` the map multiplies `dg` by `λ^{n/2}` (trace of (15.70)) and `K` by `λ^{-n/2}`
((15.71)); none of the hypotheses of the 15.60 statement holds on the limit here. Only the
abstract transport `integral_subtype_eq_of_chart_cover` and the chart-cover/openness pattern of
its proof carry over.

## Children (all with the binders of the frozen leaf)

* `Thm1569SurvivorFlowMapStatement'`: `S₁`, `S₂` are measurable and the time-`s₂` map of the
  flow lines of `∂_𝔱 - ∇f` is a bijection `S₁ ≃ S₂`.
* `Thm1569DilationPotentialStatement'`: along a flow line `β` of `∂_𝔱 - ∇f` defined between the
  base times, `f_{γ σ}(β((1+a)σ))` takes the same value at `σ₁` and at `σ₂` ((15.71)).
* `Thm1569SurvivorMeasureTransportStatement'`: any such bijection transports
  `ν_{γ σ₁; s₁}|_{S₁}` to `ν_{γ σ₂; s₂}|_{S₂}` (trace of (15.70), `ν = K dg`).

## Conventions

`f = thm1569Potential R.flow n x₀`, `sᵢ = 𝔱(γ σᵢ) - a·(-σᵢ) = (1 + a) σᵢ`, `S₁` the survivors at
`s₁` until `s₂`, `S₂` those at `s₂` until `s₁`, `νᵢ = thm1560NashMeasure R.flow (γ σᵢ) hτᵢ hsᵢ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The three children -/

variable (E) in
/-- **Child 1: the flow map of `∂_𝔱 - ∇f` between the base slices.** In the setting of
`Thm1569SurvivorTransportStatement'`, the survivors `S₁ ⊆ 𝒳_{s₁}` (until `s₂`) and
`S₂ ⊆ 𝒳_{s₂}` (until `s₁`) are measurable, and there is a bijection `e : S₁ ≃ S₂` such that every
flow line `β` of `∂_𝔱 - ∇f` on an open `J' ⊇ [s₁, s₂]` (negative times) through `y ∈ S₁` at
time `s₁` passes through `e y` at time `s₂`.

*Why true.* In a regular chart the flow lines are the integral curves of the smooth
time-dependent field `-∇_{g_σ} f(·, σ)` (`f` is smooth on `ℛ` since `K > 0` is smooth there,
Bamler II Thm 9.12), so two flow lines through `y` at time `s₁` agree near `s₁` (ODE
uniqueness, Picard–Lindelöf on the chart lifts) and, by connectedness of `[s₁, s₂]`, on all
of it. Hence `e y := β(s₂)` is well defined; `β` itself witnesses `β(s₂) ∈ S₂`, and the
reversed curve gives the inverse. `S₁` is open in `𝒳_{s₁}` (continuous dependence of the
chart flows on initial data along a finite chain of charts covering the compact `β([s₁, s₂])`,
and `ℛ` open), hence Borel; likewise `S₂`. This is step 1 and the openness part of step 5 of
`Thm1560SurvivorTransportProof.lean`, with worldlines replaced by flow lines. -/
def Thm1569SurvivorFlowMapStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J,
            ∀ (hs₁ : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times)
              (hs₂ : ((γ σ₂).time : ℝ) - a * -σ₂ ∈ R.times),
            MeasurableSet (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                (((γ σ₂).time : ℝ) - a * -σ₂)) ∧
            MeasurableSet (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                (((γ σ₁).time : ℝ) - a * -σ₁)) ∧
            ∃ e : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂) ≃
                thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                  (((γ σ₁).time : ℝ) - a * -σ₁),
              ∀ (y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂)) (J' : Set ℝ) (β : ℝ → R.flow.SpaceTime),
                IsOpen J' →
                uIcc (((γ σ₁).time : ℝ) - a * -σ₁) (((γ σ₂).time : ℝ) - a * -σ₂) ⊆ J' →
                J' ⊆ Iio 0 → β (((γ σ₁).time : ℝ) - a * -σ₁) = ⟨⟨_, hs₁⟩, y⟩ →
                Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
                β (((γ σ₂).time : ℝ) - a * -σ₂) = ⟨⟨_, hs₂⟩, e y⟩

variable (E) in
/-- **Child 2: the potential is invariant along the dilation flow** ((15.71), TeX l.5589). In the
setting of `Thm1569SurvivorTransportStatement'`, let `β` be a flow line of `∂_𝔱 - ∇f` on an open
`J' ⊇ [s₁, s₂]` of negative times, `sᵢ = 𝔱(γ σᵢ) - a·(-σᵢ)`. Then
`-log K(γ σ₂; β s₂) - (n/2) log(4π a(-σ₂)) = -log K(γ σ₁; β s₁) - (n/2) log(4π a(-σ₁))`,
i.e. `τ^{n/2} K(γ σ; β((1+a)σ))`, `τ = a·(-σ)`, takes the same value at `σ₁` and `σ₂`.

*Why true.* `𝔱(γ σ) = σ`, so the pair `(γ σ, β((1+a)σ))` is defined for `σ ∈ [σ₁, σ₂] ⊆ J`
(`J` order-connected), with `(1+a)σ < σ < 0 = 𝔱(x₀)`. Set `k(σ) = K(γ σ; β((1+a)σ))`. In
regular charts around the two points, `γ` and `β` are integral curves of `∂_𝔱 - ∇f`, so by the
chain rule (joint smoothness of `K` on `ℛ × ℛ`, Bamler II Thm 9.12)
`k'(σ) = [(∂_𝔱 - ∇f)_{x} K] + (1+a) [(∂_𝔱 - ∇f)_{y} K]`. With `τ_x = -σ`,
`τ_y = -(1+a)σ`, (15.71) (`Thm1569KernelIdentity`, applied with `s₀ = (1+a)σ < s₁ = σ`) gives
`-σ k'(σ) = (n/2) k(σ)`, so `(-σ)^{n/2} k(σ)` is constant on `[σ₁, σ₂]`; as `k > 0`
(`regularPartHeatKernel_pos`), taking `-log` and adding `-(n/2) log(4π a)` gives the claim.
This replaces step 2 (`thm1560_kernel_survivalPoint_eq`, `∂_𝔱 K = 0`) of the 15.60 proof. -/
def Thm1569DilationPotentialStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J,
            ∀ (J' : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J' →
              uIcc (((γ σ₁).time : ℝ) - a * -σ₁) (((γ σ₂).time : ℝ) - a * -σ₂) ⊆ J' →
              J' ⊆ Iio 0 → Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
              -Real.log (R.flow.regularPartHeatKernel (γ σ₂)
                  (β (((γ σ₂).time : ℝ) - a * -σ₂))) -
                  (n : ℝ) / 2 * Real.log (4 * Real.pi * (a * -σ₂)) =
                -Real.log (R.flow.regularPartHeatKernel (γ σ₁)
                  (β (((γ σ₁).time : ℝ) - a * -σ₁))) -
                  (n : ℝ) / 2 * Real.log (4 * Real.pi * (a * -σ₁))

variable (E) in
/-- **Child 3: the flow map transports the kernel measure on survivors.** In the setting of
`Thm1569SurvivorTransportStatement'`, with `S₁`, `S₂` measurable, every bijection `e : S₁ ≃ S₂`
that is the time-`s₂` map of the flow lines of `∂_𝔱 - ∇f` (as in child 1) carries
`ν_{γ σ₁; s₁}` restricted to `S₁` to `ν_{γ σ₂; s₂}` restricted to `S₂`: for every `H : S₂ → ℝ`,
`∫_{S₁} H ∘ e dν₁ = ∫_{S₂} H dν₂` (subtype integrals, junk Bochner values included).

*Why true.* Let `λ = σ₂/σ₁ = s₂/s₁`. Near each `y ∈ S₁`, cover the compact flow line
`β([s₁, s₂])` by finitely many regular charts and compose the chart flows of `∂_𝔱 - ∇f`: this
gives a measurable embedding `c₁ : U → 𝒳_{s₁}` and `c₂ = e ∘ c₁ : U → 𝒳_{s₂}` of the same open
`U ⊆ ℝⁿ`. By the trace of (15.70) (`Thm1569SolitonEq`: `R + Δf = n/(2τ)`, chart dimension `n`)
and `∂_𝔱 g = -2 Ric` in regular charts, the Liouville formula gives
`c₂^* dg_{s₂} = λ^{n/2} c₁^* dg_{s₁}`; by child 2, `K(γ σ₂; e ·) = λ^{-n/2} K(γ σ₁; ·)` on `S₁`.
Since `ν_{x;s} = K(x;·) dg_s` on `ℛ_s` (Bamler II Thm 9.12(f),
`comap_kernel_eq_withDensity_regularPartHeatKernel`), `c₁^* ν₁ = c₂^* ν₂`. Countably many such
charts cover `S₁` (Lindelöf), and `integral_subtype_eq_of_chart_cover`
(`Thm1560SurvivorTransportProof.lean`) gives the claim. Steps 3–5 of the 15.60 proof, with the
flow-box chart replaced by the composed chart flow and the static metric by the scaled one. -/
def Thm1569SurvivorMeasureTransportStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, ∀ (hτ₁ : 0 < a * -σ₁)
            (hs₁ : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times) (hτ₂ : 0 < a * -σ₂)
            (hs₂ : ((γ σ₂).time : ℝ) - a * -σ₂ ∈ R.times),
            MeasurableSet (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                (((γ σ₂).time : ℝ) - a * -σ₂)) →
            MeasurableSet (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                (((γ σ₁).time : ℝ) - a * -σ₁)) →
            ∀ e : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂) ≃
                thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                  (((γ σ₁).time : ℝ) - a * -σ₁),
              (∀ (y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂)) (J' : Set ℝ) (β : ℝ → R.flow.SpaceTime),
                IsOpen J' →
                uIcc (((γ σ₁).time : ℝ) - a * -σ₁) (((γ σ₂).time : ℝ) - a * -σ₂) ⊆ J' →
                J' ⊆ Iio 0 → β (((γ σ₁).time : ℝ) - a * -σ₁) = ⟨⟨_, hs₁⟩, y⟩ →
                Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
                β (((γ σ₂).time : ℝ) - a * -σ₂) = ⟨⟨_, hs₂⟩, e y⟩) →
              ∀ H : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                  (((γ σ₁).time : ℝ) - a * -σ₁) → ℝ,
                ∫ y, H (e y) ∂(thm1560NashMeasure R.flow (γ σ₁) hτ₁ hs₁).comap Subtype.val =
                  ∫ z, H z ∂(thm1560NashMeasure R.flow (γ σ₂) hτ₂ hs₂).comap Subtype.val

/-! ## The glue -/

/-- **`Thm1569SurvivorTransportStatement'` over its three children.** With `e : S₁ ≃ S₂` the
flow map (child 1), the potential is carried along (child 2, applied to the flow line through
each survivor), and the restricted kernel measures correspond (child 3); the set integrals are
the subtype integrals since `S₁`, `S₂` are measurable. -/
theorem thm1569SurvivorTransport'_of_children {n Δ : ℕ}
    (hMap : Thm1569SurvivorFlowMapStatement'.{u} E n Δ)
    (hPot : Thm1569DilationPotentialStatement'.{u} E n Δ)
    (hMeas : Thm1569SurvivorMeasureTransportStatement'.{u} E n Δ) :
    Thm1569SurvivorTransportStatement'.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc hJneg hγ a ha
    σ₁ hσ₁ σ₂ hσ₂ G hτ₁ hs₁ hτ₂ hs₂
  obtain ⟨hX, hY, e, he⟩ :=
    hMap hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc hJneg hγ a ha
      σ₁ hσ₁ σ₂ hσ₂ hs₁ hs₂
  have key := hMeas hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc hJneg hγ
    a ha σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁ hτ₂ hs₂ hX hY e he
    (fun z => G (-Real.log (R.flow.regularPartHeatKernel (γ σ₂) ⟨⟨_, hs₂⟩, z.1⟩) -
      (n : ℝ) / 2 * Real.log (4 * Real.pi * (a * -σ₂))))
  rw [← integral_subtype_comap hX, ← integral_subtype_comap hY]
  refine Eq.trans ?_ key
  congr 1
  funext y
  congr 1
  obtain ⟨J', β, hJ'o, hJ'sub, hJ'neg, hβ, hfl⟩ := y.2
  have h2 := he y J' β hJ'o hJ'sub hJ'neg hβ hfl
  have hP := hPot hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc hJneg hγ
    a ha σ₁ hσ₁ σ₂ hσ₂ J' β hJ'o hJ'sub hJ'neg hfl
  rw [h2, hβ] at hP
  exact hP.symm

end RicciFlow.Bamler.Structure
