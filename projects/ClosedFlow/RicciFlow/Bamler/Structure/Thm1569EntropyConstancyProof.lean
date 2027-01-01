/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569CompletenessProof
import RicciFlow.Bamler.Structure.Thm1560NashConstancyProof
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof

/-! # Theorem 15.69: entropy constancy along flow lines of `∂_𝔱 - ∇f`, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (`Thm_limit_from_selfsimilar`,
TeX l.5581), proof paragraph "Next, suppose that `Δ ≥ 3`" (TeX l.5722–5724): "again as in the
proof of Theorem 15.60, we obtain that for any maximal trajectory `γ` of `τ∂_𝔱 - τ∇f` and
`a > 0` we have `d/ds 𝒩_{γ(s)}(a 𝔱(γ(s))) = 0`", i.e. the argument of Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, TeX l.5520–5571) with the survival map of `∂_𝔱` replaced by the
flow of `∂_𝔱 - ∇f`.

The frozen child `Thm1569EntropyConstancyStatement` (`Thm1569CompletenessProof.lean`) is closed in
`thm1569EntropyConstancy_of_children` over two children:

* `Thm1569NonSurvivorNullStatement` — the regular points of the base slice that do not reach
  the other base slice along a flow line of `∂_𝔱 - ∇f` carry no `ν`-mass (TeX l.5537–5571,
  `Δ ≥ 3`, Lemma 15.27);
* `Thm1569SurvivorTransportStatement` — the flow of `∂_𝔱 - ∇f` between the base slices is a
  measure-preserving bijection of the survivors carrying the potential `f_{γ σ₁}` to
  `f_{γ σ₂}` ((15.70), (15.71)).

## Conventions

For a flow line `γ` and `σ ∈ J`, `τ_σ = a·(-σ) > 0` and the base time of `𝒩_{γ σ}(τ_σ)` is
`𝔱(γ σ) - τ_σ = (1 + a) σ < 0`. The flow of `τ∂_𝔱 - τ∇f` multiplies all times by the same
factor, so it carries `γ σ₁` to `γ σ₂` and the base slice `(1 + a) σ₁` to `(1 + a) σ₂`; its
trajectories, parametrised by time, are the flow lines of `∂_𝔱 - ∇f` (`Thm1569IsFlowLine`).

## The glue (proved here)

Both scales `a * -σᵢ` are positive and both base times lie in `R.times = (-∞, 0]`, so
`limitPointedNash` takes its defining branch on both sides. With the survivors
`S₁ ⊆ ℛ_{(1+a)σ₁}` (until `(1+a)σ₂`) and `S₂ ⊆ ℛ_{(1+a)σ₂}` (until `(1+a)σ₁`), the null child
applied in both directions and the transport child with `G = id` give the claim through Lane A's
`setIntegral_eq_of_null_diff` (no measurability of `S₁`, `S₂` is needed).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Survivors of `∂_𝔱 - ∇f` -/

section Survivors

variable {I : Set ℝ}

/-- **The survivors of `∂_𝔱 - ∇f`** from the slice at time `s` until time `s'`: the points `y`
of `𝒳_s` through which a flow line `β` of `∂_𝔱 - ∇f` (`Thm1569IsFlowLine`) passes at time `s`,
defined on an open set of negative times containing the closed interval between `s` and `s'`
(Bamler III, l.5538, "the set of points that survive until time `t₂`"). Either order of `s`
and `s'` is allowed. -/
def thm1569Survivors (F : MetricFlow.{u} I) (f : F.SpaceTime → ℝ) {s : ℝ} (hs : s ∈ I)
    (s' : ℝ) : Set (F.Slice ⟨s, hs⟩) :=
  {y | ∃ (J' : Set ℝ) (β : ℝ → F.SpaceTime), IsOpen J' ∧ uIcc s s' ⊆ J' ∧ J' ⊆ Iio 0 ∧
    β s = ⟨⟨s, hs⟩, y⟩ ∧ Thm1569IsFlowLine F f β J'}

/-- The survivors lie in the regular slice. -/
theorem thm1569Survivors_subset (F : MetricFlow.{u} I) (f : F.SpaceTime → ℝ) {s : ℝ}
    (hs : s ∈ I) (s' : ℝ) : thm1569Survivors F f hs s' ⊆ regularSlice F ⟨s, hs⟩ := by
  rintro y ⟨J', β, -, hJ', -, hβ, hfl⟩
  have h := (hfl s (hJ' left_mem_uIcc)).2.1
  rw [hβ] at h
  exact h

end Survivors

/-! ## The children -/

variable (E) in
/-- **Child: non-survivors of `∂_𝔱 - ∇f` carry no `ν`-mass** (Bamler III, proof of Claim 15.65,
TeX l.5537–5571, used for Theorem 15.69 at TeX l.5723). In the setting of
`Thm1569EntropyConstancyStatement`, for a flow line `γ` on `J`, `a > 0` and `σ₁, σ₂ ∈ J`: the
points of `ℛ_{(1+a)σ₁}` that do not survive along `∂_𝔱 - ∇f` until `(1+a)σ₂` are
`ν_{γ σ₁; (1+a)σ₁}`-null. Either order of `σ₁`, `σ₂` is allowed.

*Why true.* This is the source's "`ℛ_{t₁} ∖ S₁` and `ℛ_{t₂} ∖ S₂` have measure zero" with
the field `∂_𝔱` replaced by `∂_𝔱 - ∇f`, now with `K(γ(σ); ·) dg` in place of `e^{-f} dg`. By
the trace of (15.70), `R + Δf = n/(2τ)`, so the volume form changes along `∂_𝔱 - ∇f` by
`(τ'/τ)^{n/2}`, and by (15.71) the kernel `K(γ σ; y)` changes by the inverse factor as both
points move along their flow lines; hence `∂_s(K dg) = 0` along the dilation flow, the analogue
of `eq_partial_tf_f_0` with `∂_𝔱 dg = 0`. Backward non-survivors: every backward trajectory from
`ℛ_{t₂} ∖ S₂` leaves `{η_r > 0}` (Lemma 15.27(b)), and on sub-level sets of `f` (Lemma 15.12-type
kernel bounds) `∫∫ |(∂_𝔱 - ∇f) η_r| ≤ C r^{.5}` (Lemma 15.27(a), `Δ ≥ 3`; the gradient term is
bounded by `|∇η_r| |∇f|` with `|∇f|` controlled by (15.70)), so the mass is
`lim_r ∫∫ K (∂_𝔱 - ∇f) η_r dg = 0`. Forward non-survivors: by `eq_int_t1_int_t2`, with
`ν(ℛ_s) = 1` on both slices (Theorem 15.28(b), `Δ ≥ 3`). -/
def Thm1569NonSurvivorNullStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  NashTransferCoreStatement.{u} E → (∀ [NeZero n], Lem1527Statement.{u, u} n Δ) →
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
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, ∀ (hτ : 0 < a * -σ₁)
            (hs : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times),
            thm1560NashMeasure R.flow (γ σ₁) hτ hs
              (regularSlice R.flow ⟨_, hs⟩ \
                thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs
                  (((γ σ₂).time : ℝ) - a * -σ₂)) = 0

variable (E) in
/-- **Child: the flow of `∂_𝔱 - ∇f` transports the potential on survivors** (Bamler III, (15.70),
(15.71) and the Fubini step of Claim 15.65, TeX l.5530–5541, used at TeX l.5723). In the setting
of `Thm1569EntropyConstancyStatement`, with `τᵢ = a·(-σᵢ)`, `xᵢ = γ σᵢ`, base times
`sᵢ = 𝔱(xᵢ) - τᵢ`, `S₁` the survivors at `s₁` until `s₂`, `S₂` those at `s₂` until `s₁`, and
`f_{xᵢ} = -log K(xᵢ; ·) - (n/2) log(4πτᵢ)`: for every `G : ℝ → ℝ`,
`∫_{S₁} G ∘ f_{x₁} dν_{x₁;s₁} = ∫_{S₂} G ∘ f_{x₂} dν_{x₂;s₂}`.

*Why true.* Let `λ = σ₂/σ₁ = τ₂/τ₁ = s₂/s₁`. The time-`s₂` map `Φ : y ↦ β(s₂)` of the flow lines
`β` of `∂_𝔱 - ∇f` (unique, by ODE uniqueness in the compatible regular charts) is a bijection
`S₁ → S₂` (reverse the flow line), a homeomorphism of relatively open sets. By the trace of
(15.70), `R + Δf = n/(2τ)`, and `∂_𝔱 g = -2 Ric` in regular charts,
`Φ^* dg_{s₂} = λ^{n/2} dg_{s₁}`. By (15.71) (`Thm1569KernelIdentity`), along the dilation flow
`(d/dς) K(x(ς); y(ς)) = (n/2) K`, so `K(x₂; Φ y) = λ^{-n/2} K(x₁; y)` (`γ` is itself a
trajectory, carrying `x₁` to `x₂`). Since `ν_{x;s} = K(x;·) dg_s` on `ℛ_s` (Bamler II,
Theorem 9.12(f)), `Φ` is a measure-preserving equivalence `ν_{x₁;s₁}|_{S₁} → ν_{x₂;s₂}|_{S₂}`, and
since `K > 0` on `ℛ` (`MetricFlowPair.regularPartHeatKernel_pos`),
`f_{x₂} ∘ Φ = f_{x₁} + (n/2) log λ - (n/2) log λ = f_{x₁}`. So the integrals of `G ∘ f` agree,
junk Bochner values included. -/
def Thm1569SurvivorTransportStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  NashTransferCoreStatement.{u} E → (∀ [NeZero n], Lem1527Statement.{u, u} n Δ) →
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
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, ∀ (G : ℝ → ℝ) (hτ₁ : 0 < a * -σ₁)
            (hs₁ : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times) (hτ₂ : 0 < a * -σ₂)
            (hs₂ : ((γ σ₂).time : ℝ) - a * -σ₂ ∈ R.times),
            ∫ y in thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₁
                (((γ σ₂).time : ℝ) - a * -σ₂),
                G (-Real.log (R.flow.regularPartHeatKernel (γ σ₁) ⟨⟨_, hs₁⟩, y⟩) -
                  (n : ℝ) / 2 * Real.log (4 * Real.pi * (a * -σ₁)))
              ∂thm1560NashMeasure R.flow (γ σ₁) hτ₁ hs₁ =
            ∫ y in thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs₂
                (((γ σ₁).time : ℝ) - a * -σ₁),
                G (-Real.log (R.flow.regularPartHeatKernel (γ σ₂) ⟨⟨_, hs₂⟩, y⟩) -
                  (n : ℝ) / 2 * Real.log (4 * Real.pi * (a * -σ₂)))
              ∂thm1560NashMeasure R.flow (γ σ₂) hτ₂ hs₂

/-- The scale `a·(-σ)` is positive at a negative time `σ`. -/
theorem thm1569_scale_pos {a σ : ℝ} (ha : 0 < a) (hσ : σ < 0) : 0 < a * -σ :=
  mul_pos ha (neg_pos.2 hσ)

/-! ## Splitting the null child: backward cutoff, openness, forward mass count -/

variable (E) in
/-- **Child: backward non-survivors of `∂_𝔱 - ∇f` carry no `ν`-mass** (Bamler III, proof of
Claim 15.65, TeX l.5549–5570, transplanted to `∂_𝔱 - ∇f` at TeX l.5723).
`Thm1569NonSurvivorNullStatement` restricted to `σ₂ ≤ σ₁`, i.e. survival back to the
earlier base time `(1+a)σ₂ ≤ (1+a)σ₁`.

*Why true.* The source's cutoff argument on the later slice `t₂ = (1+a)σ₁`: along the dilation
flow `K(γ(·); ·) dg` is invariant (trace of (15.70) and (15.71), see
`Thm1569SurvivorTransportStatement`); every backward flow line of `∂_𝔱 - ∇f` from
`ℛ_{t₂} ∖ S₂` leaves `{η_r > 0}` before it ceases to exist (Lemma 15.27(b)), and on sublevel
sets of the potential `∫∫ |(∂_𝔱 - ∇f) η_r| dg dt ≤ C r^{.5}` (Lemma 15.27(a), `Δ ≥ 3`, with
`|∇f|` locally bounded there by (15.70)), so the mass is `lim_r ∫∫ K (∂_𝔱 - ∇f) η_r = 0`.
The case `σ₂ = σ₁` is local existence of flow lines.

*Relation to Theorem 15.60.* The cutoff estimate is the same Lemma 15.27 input as Lane A's
`Thm1560BackwardNonSurvivorNullStatement`, but that statement concerns `∂_𝔱`-worldlines under
`Ric = 0` (`Thm1560RicciFlatOn`), which fails here, so it cannot be applied directly. -/
def Thm1569BackwardNonSurvivorNullStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  NashTransferCoreStatement.{u} E → (∀ [NeZero n], Lem1527Statement.{u, u} n Δ) →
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
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, σ₂ ≤ σ₁ → ∀ (hτ : 0 < a * -σ₁)
            (hs : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times),
            thm1560NashMeasure R.flow (γ σ₁) hτ hs
              (regularSlice R.flow ⟨_, hs⟩ \
                thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs
                  (((γ σ₂).time : ℝ) - a * -σ₂)) = 0

variable (E) in
/-- **Child: the survivors of `∂_𝔱 - ∇f` are open in their slice.** In the setting of
`Thm1569EntropyConstancyStatement`, for negative times `s`, `s'`, the points of `𝒳_s` surviving
along `∂_𝔱 - ∇f` until `s'` form an open subset of `𝒳_s` (the analogue of Lane A's
`thm1560_isOpen_surv`, needed for the source's mass count `eq_int_t1_int_t2`).

*Why true.* Around a survivor `y` take regular charts covering the compact trajectory
`β([s, s'])`. In each, `∂_𝔱 - ∇f` is a smooth time-dependent vector field (the potential is
jointly smooth there, `thm1569_chartValue_potential_contMDiffOn`), so by continuous dependence on
initial data the solutions from nearby chart points exist on a neighbourhood of `[s, s']` and
stay in the chart images; they are flow lines in every regular chart by the isometry naturality
of the gradient (`mfderiv_gradientFun_eq_of_isometry`). Chart slice images are open at
left-accumulation times (`R.times = (-∞, 0]`), so a slice neighbourhood of `y` consists of
survivors. -/
def Thm1569SurvivorsOpenStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  NashTransferCoreStatement.{u} E → (∀ [NeZero n], Lem1527Statement.{u, u} n Δ) →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (s s' : ℝ) (hs : s ∈ R.times), s < 0 → s' < 0 →
          IsOpen (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs s')

/-- **`Thm1569NonSurvivorNullStatement`, over the backward child, openness of survivors,
the transport child and Theorem 15.28(a),(b).** Backward case `σ₂ ≤ σ₁`: the backward child.
Forward case `σ₁ < σ₂`: the survivors `S₂` at `(1+a)σ₂` back until `(1+a)σ₁` have full
`ν_{γ σ₂}`-mass (backward child at `σ₂` and `ν(𝒮) = 0`, `thm1528SingularSlice_isMeasureZero`),
the transport child with `G = 1` gives `ν_{γ σ₁}(S₁) = ν_{γ σ₂}(S₂) = 1`, and `S₁` is open, so
its complement is null (the source's `eq_int_t1_int_t2`). -/
theorem thm1569NonSurvivorNull_of_children {n Δ : ℕ}
    (hcov : Thm1528CoverStatement.{u} E n Δ) (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (hback : Thm1569BackwardNonSurvivorNullStatement.{u} E n Δ)
    (hopen : Thm1569SurvivorsOpenStatement.{u} E n Δ)
    (hT : Thm1569SurvivorTransportStatement.{u} E n Δ) :
    Thm1569NonSurvivorNullStatement.{u} E n Δ := by
  intro _ hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs hfl
    a ha σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁
  rcases le_or_gt σ₂ σ₁ with hle | hgt
  · exact hback hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
      hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ₁ hs₁
  have hσ₁0 : σ₁ < 0 := hJs hσ₁
  have hσ₂0 : σ₂ < 0 := hJs hσ₂
  have ht₁ : ((γ σ₁).time : ℝ) = σ₁ := (hfl σ₁ hσ₁).1
  have ht₂ : ((γ σ₂).time : ℝ) = σ₂ := (hfl σ₂ hσ₂).1
  have hτ₂ := thm1569_scale_pos ha hσ₂0
  have hs₂ : ((γ σ₂).time : ℝ) - a * -σ₂ ∈ R.times :=
    (Set.ext_iff.1 hZ.2.1 _).2 (mem_Iic.2 (by rw [ht₂]; nlinarith))
  set f := thm1569Potential R.flow n x₀ with hf
  set ν₁ := thm1560NashMeasure R.flow (γ σ₁) hτ₁ hs₁ with hν₁
  set ν₂ := thm1560NashMeasure R.flow (γ σ₂) hτ₂ hs₂ with hν₂
  set S₁ := thm1569Survivors R.flow f hs₁ (((γ σ₂).time : ℝ) - a * -σ₂) with hS₁
  set S₂ := thm1569Survivors R.flow f hs₂ (((γ σ₁).time : ℝ) - a * -σ₁) with hS₂
  have hP₁ : IsProbabilityMeasure ν₁ := by
    rw [hν₁, thm1560NashMeasure]; infer_instance
  have hP₂ : IsProbabilityMeasure ν₂ := by
    rw [hν₂, thm1560NashMeasure]; infer_instance
  -- backward non-survivors from `γ σ₂`
  have hN₂ : ν₂ (regularSlice R.flow ⟨_, hs₂⟩ \ S₂) = 0 :=
    hback hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
      hfl a ha σ₂ hσ₂ σ₁ hσ₁ hgt.le hτ₂ hs₂
  -- the singular slice is null
  have hsing : ν₂ {y | (⟨⟨_, hs₂⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} = 0 := by
    have hts : (⟨((γ σ₂).time : ℝ) - a * -σ₂, hs₂⟩ : R.times) < (γ σ₂).time := by
      change ((γ σ₂).time : ℝ) - a * -σ₂ < (γ σ₂).time
      linarith
    exact thm1528SingularSlice_isMeasureZero hcov hsel hn hΔ h3 hlim hZ
      ⟨_, hs₂⟩ (by change ((γ σ₂).time : ℝ) - a * -σ₂ < 0; rw [ht₂]; nlinarith) _ hts
      (γ σ₂).point
  -- full mass of `S₂`
  have hS₂one : ν₂ S₂ = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = ν₂ univ := measure_univ.symm
      _ ≤ ν₂ ((regularSlice R.flow ⟨_, hs₂⟩ \ S₂ ∪
            {y | (⟨⟨_, hs₂⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}) ∪ S₂) := by
          refine measure_mono fun y _ => ?_
          by_cases hy : y ∈ S₂
          · exact Or.inr hy
          · by_cases hr : (⟨⟨_, hs₂⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart
            · exact Or.inl (Or.inl ⟨hr, hy⟩)
            · exact Or.inl (Or.inr hr)
      _ ≤ ν₂ (regularSlice R.flow ⟨_, hs₂⟩ \ S₂ ∪
            {y | (⟨⟨_, hs₂⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}) + ν₂ S₂ :=
          measure_union_le _ _
      _ ≤ (ν₂ (regularSlice R.flow ⟨_, hs₂⟩ \ S₂) +
            ν₂ {y | (⟨⟨_, hs₂⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}) + ν₂ S₂ := by
          gcongr
          exact measure_union_le _ _
      _ = ν₂ S₂ := by rw [hN₂, hsing, zero_add, zero_add]
  -- transport with `G = 1`
  have hT' := hT hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
    hfl a ha σ₁ hσ₁ σ₂ hσ₂ (fun _ => (1 : ℝ)) hτ₁ hs₁ hτ₂ hs₂
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hT'
  have hS₁one : ν₁ S₁ = 1 := by
    have h : ν₁.real S₁ = 1 := by
      rw [hT', measureReal_def, hS₂one, ENNReal.toReal_one]
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
    exact h
  -- `S₁` is open, hence measurable
  have hX : MeasurableSet S₁ :=
    (hopen hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker _ _ hs₁
      (by rw [ht₁]; nlinarith) (by rw [ht₂]; nlinarith)).measurableSet
  refine measure_mono_null (fun y hy => hy.2) ?_
  exact (prob_compl_eq_zero_iff hX).2 hS₁one

/-! ## The glue -/

/-- **Entropy constancy along flow lines (`Thm1569EntropyConstancyStatement`), over its two
children.** -/
theorem thm1569EntropyConstancy_of_children {n Δ : ℕ}
    (hN : Thm1569NonSurvivorNullStatement.{u} E n Δ)
    (hT : Thm1569SurvivorTransportStatement.{u} E n Δ) :
    Thm1569EntropyConstancyStatement.{u} E n Δ := by
  intro _ hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs hfl
    a ha σ₁ hσ₁ σ₂ hσ₂
  have hσ₁0 : σ₁ < 0 := hJs hσ₁
  have hσ₂0 : σ₂ < 0 := hJs hσ₂
  have ht₁ : ((γ σ₁).time : ℝ) = σ₁ := (hfl σ₁ hσ₁).1
  have ht₂ : ((γ σ₂).time : ℝ) = σ₂ := (hfl σ₂ hσ₂).1
  have hτ₁ := thm1569_scale_pos ha hσ₁0
  have hτ₂ := thm1569_scale_pos ha hσ₂0
  have hs₁ : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times :=
    (Set.ext_iff.1 hZ.2.1 _).2 (mem_Iic.2 (by rw [ht₁]; nlinarith))
  have hs₂ : ((γ σ₂).time : ℝ) - a * -σ₂ ∈ R.times :=
    (Set.ext_iff.1 hZ.2.1 _).2 (mem_Iic.2 (by rw [ht₂]; nlinarith))
  have hN₁ := hN hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
    hfl a ha σ₁ hσ₁ σ₂ hσ₂ hτ₁ hs₁
  have hN₂ := hN hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
    hfl a ha σ₂ hσ₂ σ₁ hσ₁ hτ₂ hs₂
  have hT' := hT hn hΔ h3 hNT hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
    hfl a ha σ₁ hσ₁ σ₂ hσ₂ (fun k => k) hτ₁ hs₁ hτ₂ hs₂
  rw [limitPointedNash, dite_eq_left_of_eq_true (eq_true ⟨hτ₁, hs₁⟩), limitPointedNash,
    dite_eq_left_of_eq_true (eq_true ⟨hτ₂, hs₂⟩)]
  congr 1
  exact setIntegral_eq_of_null_diff (thm1569Survivors_subset _ _ _ _)
    (thm1569Survivors_subset _ _ _ _) hN₁ hN₂ hT'

/-- **Entropy constancy along flow lines (`Thm1569EntropyConstancyStatement`), over the
backward cutoff child, openness of survivors, the transport child and Theorem 15.28(a),(b).** -/
theorem thm1569EntropyConstancy_of_leaves {n Δ : ℕ}
    (hcov : Thm1528CoverStatement.{u} E n Δ) (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (hback : Thm1569BackwardNonSurvivorNullStatement.{u} E n Δ)
    (hopen : Thm1569SurvivorsOpenStatement.{u} E n Δ)
    (hT : Thm1569SurvivorTransportStatement.{u} E n Δ) :
    Thm1569EntropyConstancyStatement.{u} E n Δ :=
  thm1569EntropyConstancy_of_children (thm1569NonSurvivorNull_of_children hcov hsel hback hopen hT)
    hT

end RicciFlow.Bamler.Structure
