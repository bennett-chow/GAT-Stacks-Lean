/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560WorldlineProof

/-! # Nash constancy along `∂_𝔱`-worldlines (Claim 15.65), over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, l.5520–5572), equation `eq_need_show_dt_NN_0` (l.5534), in
the proof of Theorem 15.60 (`Thm_limit_from_static`, l.5453).

The frozen child `Thm1560NashConstancyStatement` (`Thm1560WorldlineProof.lean`) asks for
`𝒩_{x(t)}(τ) = 𝒩_x(τ)` when `x ∈ ℛ` survives until `t` and the base times `𝔱(x) - τ`,
`t - τ` lie in the window `(a, 0)`.

## Proof (glue, proved here)

Write `s₁ = 𝔱(x) - τ`, `x' = x(t)`, `s₂ = 𝔱(x') - τ = t - τ`. Let `S₁ ⊆ ℛ_{s₁}` be the regular
points surviving until `s₂` and `S₂ ⊆ ℛ_{s₂}` those surviving until `s₁`
(`thm1560Survivors`; the source's `S₁`, `S₂ = S₁(t₂)`). Then

1. `ν_{x;s₁}(ℛ_{s₁} ∖ S₁) = 0` and `ν_{x';s₂}(ℛ_{s₂} ∖ S₂) = 0`
   (`Thm1560NonSurvivorNullStatement`, applied to `(x, t)` and to `(x', 𝔱(x))`; `x'` survives
   back until `𝔱(x)` by reversing the worldline);
2. `∫_{S₁} g(K(x;·)) dν_{x;s₁} = ∫_{S₂} g(K(x';·)) dν_{x';s₂}` for every `g`
   (`Thm1560SurvivorTransportStatement`), applied to `g(k) = -log k - (n/2) log(4πτ)`;
3. the abstract glue `setIntegral_eq_of_null_diff`: integrals over sets agreeing up to null
   sets agree (no measurability is needed, `ae_eq_set`).

Unfolding `limitPointedNash` (both conditions `0 < τ`, `sᵢ ∈ (-∞, 0]` hold), this is the
frozen statement, junk Bochner values included.

## Shared with Theorem 15.69

`setIntegral_eq_of_null_diff` is stated for arbitrary measure spaces, so it also serves the
analogous `Thm1569EntropyConstancyStatement` (`Thm1569CompletenessProof.lean`), whose
transport map is the flow of `τ∂_𝔱 - τ∇f` instead of the survival map. The two analytic
children below are specific to `∂_𝔱` (`eq_K_dt_invariant`, `Ric = 0`) and are not shared.

## Faithfulness notes

* The frozen statement needs both base times `𝔱(x) - τ`, `t - τ` in `(a, 0)`; the source
  needs `[t₁, t₂] ⊂ (-T_∞, 0)` and `[t₁ + τ, t₂ + τ] ⊂ (-T_∞, 0)`, i.e. the same.
* `t` may be before or after `𝔱(x)`; the null child is stated for either direction, which is
  what the source proves ("`ℛ_{t₁} ∖ S₁` and `ℛ_{t₂} ∖ S₂` have measure zero").
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The abstract glue -/

/-- **Integrals over sets agreeing up to null sets.** If `Sᵢ ⊆ Aᵢ` with `μᵢ(Aᵢ ∖ Sᵢ) = 0` and the
integrals over `S₁`, `S₂` agree, so do those over `A₁`, `A₂`. No measurability is assumed. This
is the measure-theoretic step of `eq_int_t1_int_t2` / `eq_need_show_dt_NN_0` (Bamler III,
l.5541) and serves Theorem 15.69's entropy constancy as well. -/
theorem setIntegral_eq_of_null_diff {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {μ₁ : Measure X₁} {μ₂ : Measure X₂} {A₁ S₁ : Set X₁} {A₂ S₂ : Set X₂}
    {g₁ : X₁ → ℝ} {g₂ : X₂ → ℝ} (hS₁ : S₁ ⊆ A₁) (hS₂ : S₂ ⊆ A₂)
    (h₁ : μ₁ (A₁ \ S₁) = 0) (h₂ : μ₂ (A₂ \ S₂) = 0)
    (hT : ∫ y in S₁, g₁ y ∂μ₁ = ∫ y in S₂, g₂ y ∂μ₂) :
    ∫ y in A₁, g₁ y ∂μ₁ = ∫ y in A₂, g₂ y ∂μ₂ := by
  have e₁ : A₁ =ᵐ[μ₁] S₁ := ae_eq_set.2 ⟨h₁, by rw [sdiff_eq_empty.2 hS₁, measure_empty]⟩
  have e₂ : A₂ =ᵐ[μ₂] S₂ := ae_eq_set.2 ⟨h₂, by rw [sdiff_eq_empty.2 hS₂, measure_empty]⟩
  rw [setIntegral_congr_set e₁, setIntegral_congr_set e₂, hT]

/-! ## Survivors and the kernel measure -/

section Defs

variable {I : Set ℝ}

/-- **The survivors `S ⊆ ℛ_{𝔱(z) - τ}`** (Bamler III, l.5538): the points `y` of the regular
slice at time `𝔱(z) - τ` which, as points of the Ricci flow spacetime `ℛ`, survive until
time `s' - τ`. -/
def thm1560Survivors (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (z : F.SpaceTime) (τ s' : ℝ) (hs : (z.time : ℝ) - τ ∈ I) : Set (F.Slice ⟨_, hs⟩) :=
  {y | ∃ hy : (⟨⟨_, hs⟩, y⟩ : F.SpaceTime) ∈ F.regularPart,
    s' - τ ∈ (thm1560Spacetime F hI hIn hcompat).survivalTimes ⟨_, hy⟩}

/-- The survivors lie in the regular slice. -/
theorem thm1560Survivors_subset (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (z : F.SpaceTime) (τ s' : ℝ) (hs : (z.time : ℝ) - τ ∈ I) :
    thm1560Survivors F hI hIn hcompat z τ s' hs ⊆ regularSlice F ⟨_, hs⟩ :=
  fun _ ⟨hy, _⟩ => hy

/-- **The conjugate heat kernel `ν_{z; 𝔱(z) - τ}`**, as in `limitPointedNash`. -/
def thm1560NashMeasure (F : MetricFlow.{u} I) (z : F.SpaceTime) {τ : ℝ} (hτ : 0 < τ)
    (hs : (z.time : ℝ) - τ ∈ I) : Measure (F.Slice ⟨_, hs⟩) :=
  F.kernel ⟨_, hs⟩ z.time (show (z.time : ℝ) - τ ≤ z.time from sub_le_self _ hτ.le) z.point

end Defs

/-! ## The children -/

variable (E) in
/-- **Child: non-survivors carry no `ν`-mass** (Bamler III, proof of Claim 15.65,
l.5537–5571). In the setting of `Thm1560NashConstancyStatement`: if `z ∈ ℛ` survives until
`s'` and `𝔱(z) - τ`, `s' - τ` lie in `(a, 0)`, then the points of `ℛ_{𝔱(z) - τ}` not surviving
until `s' - τ` are `ν_{z; 𝔱(z) - τ}`-null. Either order of `𝔱(z)` and `s'` is allowed.

*Why true.* This is the conclusion of the source's proof: "`ℛ_{t₁} ∖ S₁` and `ℛ_{t₂} ∖ S₂` have
measure zero" (l.5570), with `γ` the worldline of `z`, `[t₁, t₂]` spanned by `𝔱(z) - τ` and
`s' - τ`, and `K(γ(𝔱(y) + τ); y) = (4πτ)^{-n/2} e^{-f(y)}`. Backward non-survivors: on
`{f ≤ F} ⊂ P*(x_∞; A, t₂)` (Lemma 15.12-type kernel bounds and Lemma 15.27),
`∫_{t₁}^{t₂} ∫ |∂_𝔱 η_r| ≤ C* r^{.5}` (Lemma 15.27(a), `Δ ≥ 3`), and every backward trajectory
from `ℛ_{t₂} ∖ S₂` leaves `{η_r > 0}`, so with `∂_𝔱 f = 0` (`eq_K_dt_invariant`) and
`∂_𝔱 dg = 0` (`Ric = 0`) the mass of `e^{-f}` there is `lim_r` of `∫∫ e^{-f} ∂_𝔱 η_r = 0`;
let `F → ∞`. Forward non-survivors: by `eq_int_t1_int_t2`, using `ν(ℛ_s) = 1` on both
slices (Theorem 15.28(b), `Δ ≥ 3`). -/
def Thm1560NonSurvivorNullStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  Lem1527Statement.{u, u} n Δ → CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → Thm1560KernelIdentity R.flow a →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (z : R.flow.regularPart) (τ s' : ℝ) (hτ : 0 < τ),
        s' ∈ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes z →
        a < ((z : R.flow.SpaceTime).time : ℝ) - τ → a < s' - τ →
        ((z : R.flow.SpaceTime).time : ℝ) < 0 → s' < 0 →
        ∀ hs : ((z : R.flow.SpaceTime).time : ℝ) - τ ∈ R.times,
          thm1560NashMeasure R.flow z hτ hs
            (regularSlice R.flow ⟨_, hs⟩ \ thm1560Survivors R.flow hI hIn hcompat z τ s' hs) = 0

variable (E) in
/-- **Child: the survival map transports the kernel on survivors** (Bamler III, proof of
Claim 15.65, `eq_partial_tf_f_0` and the Fubini step, l.5530–5541). In the setting of
`Thm1560NashConstancyStatement`, with `x' = x(t)`: for every `g : ℝ → ℝ`,
`∫_{S₁} g(K(x;·)) dν_{x;𝔱(x)-τ} = ∫_{S₂} g(K(x';·)) dν_{x';𝔱(x')-τ}`, where `S₁` are the regular
points at `𝔱(x) - τ` surviving until `t - τ` and `S₂` those at `𝔱(x') - τ` surviving until
`𝔱(x) - τ`.

*Why true.* The survival map `Φ : y ↦ y(t - τ)` is a bijection `S₁ → S₂` (inverse: survival
back to `𝔱(x) - τ`), a homeomorphism of relatively open sets, hence bimeasurable. By
`eq_K_dt_invariant` (`Thm1560KernelIdentity`, all points involved lie in `ℛ_{(a,0)}`),
`h ↦ K(x(𝔱(x) + h); y(𝔱(y) + h))` has zero derivative, so `K(x'; Φ y) = K(x; y)`. By `Ric = 0`
on `ℛ_{(a,0)}` (`Thm1560RicciFlatOn`), `∂_𝔱 dg = -R dg = 0`, so `Φ` preserves `dg`. Since
`ν_{x;s} = K(x;·) dg_s` on `ℛ_s` (Bamler II, Theorem 9.12(f)), `Φ` carries `ν_{x;s₁}|_{S₁}` to
`ν_{x';s₂}|_{S₂}` with `K(x';·) ∘ Φ = K(x;·)`, so the laws of `K` agree and the integrals of
`g ∘ K` agree (junk Bochner values included, since `Φ` is a measure-preserving equivalence). -/
def Thm1560SurvivorTransportStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  Lem1527Statement.{u, u} n Δ → CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → Thm1560KernelIdentity R.flow a →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (x : R.flow.regularPart) (τ t : ℝ) (hτ : 0 < τ),
        t ∈ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes x →
        a < ((x : R.flow.SpaceTime).time : ℝ) - τ → a < t - τ →
        ((x : R.flow.SpaceTime).time : ℝ) < 0 → t < 0 →
        let x' := (thm1560Spacetime R.flow hI hIn hcompat).survivalPoint x t
        ∀ (g : ℝ → ℝ) (hs : ((x : R.flow.SpaceTime).time : ℝ) - τ ∈ R.times)
          (hs' : ((x' : R.flow.SpaceTime).time : ℝ) - τ ∈ R.times),
          ∫ y in thm1560Survivors R.flow hI hIn hcompat x τ t hs,
              g (R.flow.regularPartHeatKernel x ⟨⟨_, hs⟩, y⟩) ∂thm1560NashMeasure R.flow x hτ hs =
            ∫ y in thm1560Survivors R.flow hI hIn hcompat x' τ (x : R.flow.SpaceTime).time hs',
              g (R.flow.regularPartHeatKernel x' ⟨⟨_, hs'⟩, y⟩)
                ∂thm1560NashMeasure R.flow x' hτ hs'

/-! ## The glue -/

/-- **`𝒩_{x(t)}(τ) = 𝒩_x(τ)` (`Thm1560NashConstancyStatement`), over its two children.** -/
theorem thm1560NashConstancy_of_children {n Δ : ℕ}
    (hN : Thm1560NonSurvivorNullStatement.{u} E n Δ)
    (hT : Thm1560SurvivorTransportStatement.{u} E n Δ) :
    Thm1560NashConstancyStatement.{u} E n Δ := by
  intro _ hn _ hL hCS h3 Y Z hlim hB φ R C hZ a M hlt hSet hRic hK hI hIn hcompat x τ t hτ
    ht hxa hta hx0 ht0
  have hsurv := RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_survivalPoint ht
  have hx't : (((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint x t :
      R.flow.SpaceTime).time : ℝ) = t :=
    (thm1560Spacetime R.flow hI hIn hcompat).time_survivalPoint ht
  have hback : ((x : R.flow.SpaceTime).time : ℝ) ∈
      (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes
        ((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint x t) := by
    obtain ⟨γ, hγ, hγx, hγw⟩ := hsurv
    refine ⟨x, γ, ?_, ?_, hγx⟩
    · change (thm1560Spacetime R.flow hI hIn hcompat).IsWorldlineOn γ
        (uIcc (((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint x t :
          R.flow.SpaceTime).time : ℝ) (x : R.flow.SpaceTime).time)
      rw [hx't, uIcc_comm]
      exact hγ
    · change γ (((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint x t :
          R.flow.SpaceTime).time : ℝ) = _
      rw [hx't]
      exact hγw
  have hs : ((x : R.flow.SpaceTime).time : ℝ) - τ ∈ R.times := by
    exact (Set.ext_iff.1 hZ.2.1 _).2 (mem_Iic.2 (by linarith))
  have hs' : ((((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint x t :
      R.flow.SpaceTime).time : ℝ) - τ) ∈ R.times := by
    exact (Set.ext_iff.1 hZ.2.1 _).2 (mem_Iic.2 (by linarith))
  have hN₁ := hN hn hL hCS h3 Y Z hlim hB φ R C hZ a M hlt hSet hRic hK hI hIn hcompat x τ t hτ
    ht hxa hta hx0 ht0 hs
  have hN₂ := hN hn hL hCS h3 Y Z hlim hB φ R C hZ a M hlt hSet hRic hK hI hIn hcompat
    ((thm1560Spacetime R.flow hI hIn hcompat).survivalPoint x t) τ
    ((x : R.flow.SpaceTime).time : ℝ) hτ hback (by rw [hx't]; exact hta) hxa
    (by rw [hx't]; exact ht0) hx0 hs'
  have hT' := hT hn hL hCS h3 Y Z hlim hB φ R C hZ a M hlt hSet hRic hK hI hIn hcompat x τ t hτ
    ht hxa hta hx0 ht0 (fun k => -Real.log k - (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) hs hs'
  rw [limitPointedNash, dite_eq_left_of_eq_true (eq_true ⟨hτ, hs'⟩), limitPointedNash,
    dite_eq_left_of_eq_true (eq_true ⟨hτ, hs⟩)]
  congr 1
  exact (setIntegral_eq_of_null_diff (thm1560Survivors_subset _ _ _ _ _ _ _ _)
    (thm1560Survivors_subset _ _ _ _ _ _ _ _) hN₁ hN₂ hT').symm

end RicciFlow.Bamler.Structure
