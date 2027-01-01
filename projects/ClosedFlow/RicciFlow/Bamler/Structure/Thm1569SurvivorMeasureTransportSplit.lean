/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SurvivorTransportPrimeProof
import RicciFlow.Bamler.Structure.LimitRowStarDim
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting

/-! # Theorem 15.69: the survivor measure transport, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724,
"again as in the proof of Theorem 15.60"), i.e. the Fubini step of Claim 15.65 (TeX l.5530–5541)
for the field `τ∂_𝔱 - τ∇f`, with the scalings (15.70) (TeX l.5585) and (15.71) (TeX l.5589).

The child `Thm1569SurvivorMeasureTransportStatement'` of
`Thm1569SurvivorTransportPrimeProof.lean` is closed in
`thm1569SurvivorMeasureTransport'_of_children` over three children, along the route of the
adversarial check J81 (true as stated):

* `Thm1569SurvivorFlowMeasurableStatement'`: the flow map `e : S₁ ≃ S₂` and its inverse are
  measurable;
* `Thm1569SurvivorKernelScalingStatement'`: along a flow line `β` of `∂_𝔱 - ∇f`,
  `(a(-σ))^{n/2} K(γ σ; β((1+a)σ))` is the same at `σ₁` and `σ₂` (linear form of (15.71));
* `Thm1569SurvivorVolumeTransportStatement'`: given that kernel factor for `e`, the Liouville
  factor `λ^{n/2}` of `dg` (trace of (15.70)) and `ν = K dg` give `e_*(ν₁|S₁) = ν₂|S₂`.

The glue packages `e` as a measurable equivalence and applies `integral_map_equiv`.

## Conventions

`f = thm1569Potential R.flow n x₀`, `sᵢ = 𝔱(γ σᵢ) - a·(-σᵢ) = (1 + a) σᵢ`, `S₁` the survivors at
`s₁` until `s₂`, `S₂` those at `s₂` until `s₁`, `νᵢ = thm1560NashMeasure R.flow (γ σᵢ) hτᵢ hsᵢ`,
`λ = σ₂/σ₁`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (ii): the flow map of `∂_𝔱 - ∇f` is bimeasurable.** In the setting of
`Thm1569SurvivorMeasureTransportStatement'`, every bijection `e : S₁ ≃ S₂` that is the time-`s₂`
map of the flow lines of `∂_𝔱 - ∇f` (pinning property) is measurable, and so is `e.symm`, for the
subtype σ-algebras of the slices.

*Why true.* The pinning property forces `e y = β(s₂)` for any flow line `β` through `y` at `s₁`.
Near each `y ∈ S₁`, cover the compact `β([s₁, s₂])` by finitely many regular charts; composing the
chart flows of the smooth time-dependent field `-∇_{g_σ} f(·, σ)` (Picard–Lindelöf, continuous
dependence on initial data) gives an open neighbourhood `U` of `y` in `S₁` on which `e` is the
continuous chart flow, so `e` is continuous on an open cover of `S₁`, hence continuous and Borel.
The reversed flow lines give the same for `e.symm`. (Step 1 and the openness part of step 5 of
`Thm1560SurvivorTransportProof.lean`, worldlines replaced by flow lines.) -/
def Thm1569SurvivorFlowMeasurableStatement' (n Δ : ℕ) : Prop :=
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
              Measurable e ∧ Measurable e.symm

variable (E) in
/-- **Child (iv): the kernel factor `λ^{-n/2}`, linear form of (15.71)** (TeX l.5589). In the
setting of `Thm1569SurvivorMeasureTransportStatement'`, let `β` be a flow line of `∂_𝔱 - ∇f` on an
open `J' ⊇ [s₁, s₂]` of negative times, `sᵢ = 𝔱(γ σᵢ) - a·(-σᵢ)`. Then
`(a(-σ₂))^{n/2} K(γ σ₂; β s₂) = (a(-σ₁))^{n/2} K(γ σ₁; β s₁)`.

*Why true.* `𝔱(γ σ) = σ` on `J`, so `sᵢ = (1+a)σᵢ`, and for `σ` between `σ₁`, `σ₂` (in `J`,
order-connected) the pair `(γ σ, β((1+a)σ))` is defined with `(1+a)σ < σ < 0 = 𝔱(x₀)`. Put
`k(σ) = K(γ σ; β((1+a)σ))`. In regular charts around both points, `γ` and `β` are integral curves
of `∂_𝔱 - ∇f`, so by the chain rule (joint smoothness of `K` on `ℛ × ℛ`, Bamler II Thm 9.12)
`k'(σ) = [(∂_𝔱 - ∇f)_x K] + (1+a)[(∂_𝔱 - ∇f)_y K]`; with `τ_x = -σ`, `τ_y = -(1+a)σ` the binder
`Thm1569KernelIdentity` (at `s₀ = (1+a)σ < s₁ = σ`) gives `-σ k'(σ) = (n/2) k(σ)`, so
`(-σ)^{n/2} k(σ)` has derivative `0` on the interval, hence is constant; multiply by `a^{n/2}`.
This is linear in `K`, so it needs neither `K > 0` nor the `-log` form of
`Thm1569DilationPotentialStatement'`. -/
def Thm1569SurvivorKernelScalingStatement' (n Δ : ℕ) : Prop :=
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
              (a * -σ₂) ^ ((n : ℝ) / 2) * R.flow.regularPartHeatKernel (γ σ₂)
                  (β (((γ σ₂).time : ℝ) - a * -σ₂)) =
                (a * -σ₁) ^ ((n : ℝ) / 2) * R.flow.regularPartHeatKernel (γ σ₁)
                  (β (((γ σ₁).time : ℝ) - a * -σ₁))

variable (E) in
/-- **Child (iii): the Liouville volume factor and `ν = K dg` give the push-forward.** In the
setting of `Thm1569SurvivorMeasureTransportStatement'`, let `e : S₁ ≃ S₂` be the flow map (pinning
property) and suppose the kernel factor of child (iv) holds along `e`:
`(a(-σ₂))^{n/2} K(γ σ₂; e y) = (a(-σ₁))^{n/2} K(γ σ₁; y)` for `y ∈ S₁`. Then
`e_*(ν_{γ σ₁; s₁}|_{S₁}) = ν_{γ σ₂; s₂}|_{S₂}` (as measures on the subtypes).

*Why true.* (1) Chart dimension `n`: `Thm1569WindowSetting` gives `Setting` on every window, hence
`Setting.ordConnected_times`, `nontrivial_times`, `regularPartsCompatible'`
(`SmoothConvergence.lean:236–265`), so `regularPart_subset_limitRowStar_of_regularStar` with
`limitRowRegularStar` and `limitRowStarDim` (`LimitRowStarDim.lean:122`) give `c.dim = dim E = n`
for the regular charts met by survivors. (2) Liouville: tracing the binder `Thm1569SolitonEq`
gives `R + Δf = n/(2τ)`, `τ = -s`; with `∂_s g = -2 Ric` in regular charts, the field
`τ∂_𝔱 - τ∇f` has spatial divergence `-τ(R + Δf) = -n/2` relative to `dg`, so along the chart flow
from `s₁` to `s₂` (log-time `log(s₂/s₁) = log λ`) `c₂^* dg_{s₂} = λ^{n/2} c₁^* dg_{s₁}`, where
`c₂ = e ∘ c₁` on a chart neighbourhood `U` (chains of charts along the compact `β([s₁, s₂])`).
(3) `ν_{x;s} = K(x;·) dg_s` chartwise (`comap_kernel_eq_withDensity_regularPartHeatKernel`,
`RegularPartHeatKernel.lean:370`), and the hypothesis gives `K(γ σ₂; e ·) = λ^{-n/2} K(γ σ₁; ·)`,
so `c₁^* ν₁ = c₂^* ν₂`. (4) Countably many such `U` cover `S₁` (second countable), and the
argument of `integral_subtype_eq_of_chart_cover` (`Thm1560SurvivorTransportProof.lean:69`) turns
this into `map e (ν₁|S₁) = ν₂|S₂`. -/
def Thm1569SurvivorVolumeTransportStatement' (n Δ : ℕ) : Prop :=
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
              (∀ y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                  (((γ σ₂).time : ℝ) - a * -σ₂),
                (a * -σ₂) ^ ((n : ℝ) / 2) *
                    R.flow.regularPartHeatKernel (γ σ₂) ⟨⟨_, hs₂⟩, (e y).1⟩ =
                  (a * -σ₁) ^ ((n : ℝ) / 2) *
                    R.flow.regularPartHeatKernel (γ σ₁) ⟨⟨_, hs₁⟩, y.1⟩) →
              Measure.map e ((thm1560NashMeasure R.flow (γ σ₁) hτ₁ hs₁).comap Subtype.val) =
                (thm1560NashMeasure R.flow (γ σ₂) hτ₂ hs₂).comap Subtype.val

/-! ## Step (1) of child (iii), proved: regular charts at negative times have dimension `n` -/

/-- **Chart dimension `dim E` at negative times** (step (1) of
`Thm1569SurvivorVolumeTransportStatement'`). Under `Thm1569WindowSetting`, every regular chart of
the limit through a regular point at a negative time has dimension `dim E`: choose the window
`(𝔱 - 1, 0)`, so the point lies in `ℛ ⊆ ℛ*` of the window (`limitRowRegularStar`), and
`limitRowStarDim` applies. With `Module.finrank ℝ E = n` this is `c.dim = n`; it applies to the
charts met by survivors and flow lines (`J' ⊆ Iio 0`, `γ σ ∈ ℛ`). -/
theorem thm1569_regularChart_dim_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (hW : Thm1569WindowSetting Z φ R C)
    (c : R.flow.RegularChart) (p : c.Carrier × c.times)
    (hx : c.toSpaceTime p ∈ R.flow.regularPart) (hneg : ((c.toSpaceTime p).time : ℝ) < 0) :
    c.dim = Module.finrank ℝ E := by
  set w : ℝ := ((c.toSpaceTime p).time : ℝ) - 1 with hw
  obtain ⟨M, hM, hS⟩ := hW w (by linarith)
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (show w < 0 by linarith) hM hS
  have hcompat := hS.regularPartsCompatible'
  have hstar : ∀ x : R.flow.SpaceTime, x ∈ R.flow.regularPart → (x.time : ℝ) ∈ Ioo w 0 →
      x ∈ limitRowStar Z φ R C M w hI hIn hcompat := fun x hx hxw =>
    ⟨hxw, limitRowRegularStar E Y Z hlim φ R C hZ w M hS hI hIn hcompat
      (limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 M w _ hxw _ hx)⟩
  exact limitRowStarDim Y Z hlim φ R C hZ w M hM hS hI hIn hcompat c p
    (hstar _ hx ⟨by linarith, hneg⟩)

/-! ## The glue -/

/-- **`Thm1569SurvivorMeasureTransportStatement'` over its three children.** The kernel factor
(child (iv)) holds along `e` by the pinning property applied to the flow line through each
survivor; child (iii) then gives `e_*(ν₁|S₁) = ν₂|S₂`, and with `e` bimeasurable (child (ii)) the
subtype integrals agree by `integral_map_equiv`. -/
theorem thm1569SurvivorMeasureTransport'_of_children {n Δ : ℕ}
    (hMeas : Thm1569SurvivorFlowMeasurableStatement'.{u} E n Δ)
    (hKer : Thm1569SurvivorKernelScalingStatement'.{u} E n Δ)
    (hVol : Thm1569SurvivorVolumeTransportStatement'.{u} E n Δ) :
    Thm1569SurvivorMeasureTransportStatement'.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc hJneg hγ a ha
    σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁ hτ₂ hs₂ hX hY e he H
  obtain ⟨hme, hmes⟩ := hMeas hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc
    hJneg hγ a ha σ₁ hσ₁ σ₂ hσ₂ hs₁ hs₂ hX hY e he
  have hk : ∀ y, (a * -σ₂) ^ ((n : ℝ) / 2) *
        R.flow.regularPartHeatKernel (γ σ₂) ⟨⟨_, hs₂⟩, (e y).1⟩ =
      (a * -σ₁) ^ ((n : ℝ) / 2) * R.flow.regularPartHeatKernel (γ σ₁) ⟨⟨_, hs₁⟩, y.1⟩ := by
    intro y
    obtain ⟨J', β, hJ'o, hJ'sub, hJ'neg, hβ, hfl⟩ := y.2
    have h2 := he y J' β hJ'o hJ'sub hJ'neg hβ hfl
    have hP := hKer hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc hJneg hγ
      a ha σ₁ hσ₁ σ₂ hσ₂ J' β hJ'o hJ'sub hJ'neg hfl
    rw [h2, hβ] at hP
    exact hP
  have hmap := hVol hn hΔ h3 Y Z hZ φ R C hR hW x₀ hx₀ W hB hSol hSc hK J γ hJo hJc hJneg hγ
    a ha σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁ hτ₂ hs₂ hX hY e he hk
  let e' : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
        (((γ σ₂).time : ℝ) - a * -σ₂) ≃ᵐ
      thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
        (((γ σ₁).time : ℝ) - a * -σ₁) :=
    { toEquiv := e
      measurable_toFun := hme
      measurable_invFun := hmes }
  have hcoe : (e' : _ → _) = e := rfl
  rw [← hmap, ← hcoe, integral_map_equiv]

end RicciFlow.Bamler.Structure
