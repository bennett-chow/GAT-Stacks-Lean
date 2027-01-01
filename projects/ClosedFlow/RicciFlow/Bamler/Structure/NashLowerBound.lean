/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashLowerBoundPiece

/-! # Theorem 15.45(c)′, lower half, over the local Gaussian child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (c) (l.5256,
proof l.5306–5323), with the bounds `eq_fxpinfty_bounds` (l.5285–5290) and `eq_f_geq_m_C_star`
(l.5310–5312).

* `NashSupportRow'.eventually_nashBaseBounds_uniform`: along row points `x_k → x_∞`, one
  `B ≥ 0` and `τ₁ > 0` with `NashBaseBounds` at `x_k` for large `k`, for every `τ ∈ (0, τ₁)`
  (the uniform small-scale floor `nashSupportRowUniformNashFloor` and the potential bounds
  `kernelPotential_bounds_of_nashFloor` with room `c = τ`, so that the constants do not depend
  on `τ`).
* `limit_nashBaseBounds_uniform`: the same `NashBaseBounds` at `x_∞` at every good `τ < τ₁`
  (`nashBaseBounds_of_rows`).
* `NashLocalGaussianStatement' E` (**child**): at a regular limit point, at arbitrarily small
  good scales a measurable `S` carries all but `η` of `ν_{z;s}|_{ℛ_s}` and `∫_S f_z ≥ n/2 - η`.
* `nashTransferSmallScale'_of_localGaussian`: `NashTransferSmallScaleStatement' E` over it
  (the tail `ℛ_s ∖ S` costs at most `B η` by the floor).
* `nashSmallScaleLowerBound'`: the frozen `NashSmallScaleLowerBoundStatement' E` over the child,
  through `nashSmallScaleLowerBound'_of_smallScale`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Topology Manifold ContDiff
universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

section Floor

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}

/-- **The uniform bounds at the row points at all small scales** (Bamler III, l.5283–5291,
l.5310–5312). Along row points converging within the correspondence there are `τ₁ > 0` and one
`B ≥ 0` with `NashBaseBounds` at `x_k`, for large `k` depending on `τ`, for every
`τ ∈ (0, τ₁)`. -/
theorem NashSupportRow'.eventually_nashBaseBounds_uniform
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀)
    (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k))) (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T)
    (X : ∀ o, (P o).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ → ∀ᶠ k in atTop,
      ∀ hk : 0 < τ ∧ (((X (some k)).time : ℝ) - τ ∈ (P (some k)).times),
        NashBaseBounds (P (some k)).flow (Module.finrank ℝ E) (X (some k)) τ hk B := by
  obtain ⟨δ, hδ, B₀, hB₀⟩ := nashSupportRowUniformNashFloor P C W hS τ₀ Y₀ hτ₀ ρ hTop X hconv
  obtain ⟨a, ha, hat⟩ := hS.leftOpen none _ ((P none).subset (X none).time.2)
  set t : ℝ := ((X none).time : ℝ) with ht
  set nn : ℝ := (Module.finrank ℝ E : ℝ) with hnn
  set B1 : ℝ := Real.log (kernelBound (Module.finrank ℝ E) (nn / 2)) + B₀ +
    nn / 2 * Real.log (4 * Real.pi) with hB1
  set B2 : ℝ := Real.exp ((nn + nn / 2) * (1 / 2)) with hB2
  set B : ℝ := max (max B1 B2) 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB1B : B1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB2B : B2 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨min δ ((t - a) / 3), lt_min hδ (by linarith), B, hB0, fun τ hτ hτ1 => ?_⟩
  have hτδ : τ ≤ δ := (hτ1.trans_le (min_le_left _ _)).le
  have hτa : τ < (t - a) / 3 := hτ1.trans_le (min_le_right _ _)
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hfl := hB₀ (Real.sqrt τ) (Real.sqrt_pos.2 hτ) (by rw [hsq]; exact hτδ)
  have hTt : Tendsto (fun k => (((X (some k)).time : ℝ))) atTop (𝓝 t) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have haa : Icc a a ⊆ I none := by
    intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact ha
  have hev_a : ∀ᶠ k in atTop, a ∈ I (some k) :=
    (hS.converges a a haa).2.1.mono fun k hk => hk.1 (left_mem_Icc.2 le_rfl)
  have hev_room : ∀ᶠ k in atTop, a < ((X (some k)).time : ℝ) - 2 * τ := by
    have hlt : a + 2 * τ < t := by linarith
    filter_upwards [hTt.eventually (lt_mem_nhds hlt)] with k hk
    linarith
  filter_upwards [hfl, hev_a, hev_room] with k hYk hak hroom
  intro hk
  rw [hsq] at hYk
  set tk : ℝ := ((X (some k)).time : ℝ) with htk
  have htkD : tk ∈ (ρ k).D :=
    (ρ k).ambient_subset ((P (some k)).subset (X (some k)).time.2)
  have haD : a ∈ (ρ k).D := (ρ k).ambient_subset hak
  have hwin0 : Icc a tk ⊆ (ρ k).D := (ρ k).ordConnected.out haD htkD
  have hwin : Icc (tk - 2 * τ) tk ⊆ (ρ k).D := fun s hs =>
    hwin0 ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨h1, h2⟩ := kernelPotential_bounds_of_nashFloor (ρ k).isRicciFlowOn (ρ k).isKernel
    hτ (show tk - 2 * τ + τ ≤ tk - τ by linarith) (sub_lt_self _ hτ) hwin
    ((ρ k).point (X (some k))) hYk
  simp only [sub_sub_cancel] at h1 h2
  have hκ1 : (Module.finrank ℝ E : ℝ) / (2 * τ) * τ = nn / 2 := by
    rw [hnn]; field_simp
  have hκ2 : τ * ((Module.finrank ℝ E : ℝ) / (2 * τ)) = nn / 2 := by
    rw [hnn]; field_simp
  rw [hκ1] at h1
  rw [hκ2] at h2
  exact nashBaseBounds_of_restrict_of_kernelPotential (ρ k).ordConnected (ρ k).isRicciFlowOn
    (ρ k).isKernel (ρ k).isGreatest (ρ k).pole (ρ k).ambient_subset (P (some k))
    (ρ k).realize.1 (ρ k).point (ρ k).realize.2 (hS.ordConnected_times (some k)) (X (some k))
    hτ hk.2 ((hS.ordConnected_leftOpen_times (some k)).2 _ hk.2) B
    (fun y => (neg_le_neg hB1B).trans (h1 y)) (h2.trans hB2B)

/-- **The uniform floor at the limit point at good small scales** (Bamler III, l.5285–5291,
l.5310–5312): `NashBaseBounds` at `x_∞` with one `B` at every `τ ∈ (0, τ₁)` satisfying the null
condition. -/
theorem limit_nashBaseBounds_uniform
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀)
    (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k))) (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T)
    (X : ∀ o, (P o).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℝ, ∀ hτ : 0 < τ, τ < τ₁ →
      ∀ hbase : ((X none).time : ℝ) - τ ∈ (P none).times,
      (P none).flow.kernel ⟨_, hbase⟩ (X none).time (sub_le_self _ hτ.le) (X none).point
          {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      NashBaseBounds (P none).flow (Module.finrank ℝ E) (X none) τ ⟨hτ, hbase⟩ B := by
  obtain ⟨τ₁, hτ₁, B, hB0, hrow⟩ :=
    NashSupportRow'.eventually_nashBaseBounds_uniform hS hτ₀ ρ hTop X hconv
  exact ⟨τ₁, hτ₁, B, hB0, fun τ hτ hτ1 hbase hnull =>
    nashBaseBounds_of_rows hS hIn (Module.finrank ℝ E) X hconv τ hτ hbase hnull B hB0
      (hrow τ hτ hτ1)⟩

end Floor

/-- **`f` is integrable under `NashBaseBounds`**: `-B ≤ f ≤ 2 e^{f/2}`. -/
theorem integrable_nashIntegrand_of_nashBaseBounds {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ)
    (x : F.SpaceTime) (τ : ℝ) (h : 0 < τ ∧ (x.time : ℝ) - τ ∈ I) {B : ℝ} (hB0 : 0 ≤ B)
    (hb : NashBaseBounds F n x τ h B) :
    Integrable (nashIntegrand F n x τ h) (nashBaseMeasure F x τ h) := by
  have := nashBaseMeasure_isFiniteMeasure F x τ h
  obtain ⟨hlow, hexp, -⟩ := hb
  set f := nashIntegrand F n x τ h with hf
  have hfm : AEStronglyMeasurable f (nashBaseMeasure F x τ h) := by
    have hm : AEMeasurable (fun y => 2 * Real.log (Real.exp (f y / 2)))
        (nashBaseMeasure F x τ h) :=
      (Real.measurable_log.comp_aemeasurable hexp.aemeasurable).const_mul 2
    refine (hm.congr (ae_of_all _ fun y => ?_)).aestronglyMeasurable
    simp only [Real.log_exp]
    ring
  refine Integrable.mono' ((hexp.const_mul 2).add (integrable_const B)) hfm ?_
  filter_upwards [hlow] with y hy
  change ‖f y‖ ≤ 2 * Real.exp (f y / 2) + B
  have he : f y / 2 + 1 ≤ Real.exp (f y / 2) := Real.add_one_le_exp _
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [Real.exp_pos (f y / 2)]

variable (E) in
/-- **Child: local Gaussian asymptotics at a regular limit point, primed rows** (Bamler III,
proof of `Thm_NN_in_limit` (c), l.5313–5325, with the local concentration of the conjugate heat
kernel). In the setting of `NashSmallScaleLowerBoundStatement' E`, at a regular limit point `z`
below a later limit time, for every `η > 0` and `δ > 0` there is a scale `r ∈ (0, δ)` with
`t(z) - r²` a limit time and `ν_{z; t(z) - r²}(𝒮*) = 0` (eq. `eq_dnu_SS_0_condition`), and a
measurable `S` of the base slice with `ν_{z;s}|_{ℛ_s}(Sᶜ) ≤ η` and `∫_S f_z dν_{z;s}|_{ℛ_s} ≥
n/2 - η`, where `f_z = -log K(z;·) - (n/2) log(4π r²)`.

*Why true.* Take `S = ℛ_s ∩ B(z(s), L r)`, `z(s)` the backward worldline of `z` in a regular
chart. The `H_n`-concentration gives `ν_{z;s}(B(z(s), L r)ᶜ) ≤ H_n / L²`. Rescaling the smooth
chart by `r⁻¹` gives smooth convergence to flat `ℝⁿ × ℝ_-`, and the rescaled kernels converge to
a backward heat solution with `v ≤ C/|t|`, mass `1` and variance `≤ H_n |t|`, hence the
Gaussian (l.5319–5325), for which `∫_{B_L} f dν → n/2` as `L → ∞`. The good scales have full
measure near `0` (`NashSmallScaleNullAeStatement'`). It also follows from Theorem 15.45(c) itself
with `S = univ`. -/
def NashLocalGaussianStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ z : (P none).flow.SpaceTime, z ∈ (P none).flow.regularPart →
      (∃ s ∈ I none, (z.time : ℝ) < s) →
      ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ →
        ∃ r : ℝ, ∃ hr : 0 < r, r < δ ∧ ∃ hbase : (z.time : ℝ) - r ^ 2 ∈ (P none).times,
          (P none).flow.kernel ⟨_, hbase⟩ z.time
              (show (z.time : ℝ) - r ^ 2 ≤ z.time from sub_le_self _ (sq_nonneg r)) z.point
              {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
                smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 ∧
          ∃ S : Set ((P none).flow.Slice ⟨_, hbase⟩), MeasurableSet S ∧
            (nashBaseMeasure (P none).flow z (r ^ 2) ⟨pow_pos hr 2, hbase⟩).real Sᶜ ≤ η ∧
            (Module.finrank ℝ E : ℝ) / 2 - η ≤
              ∫ y in S, nashIntegrand (P none).flow (Module.finrank ℝ E) z (r ^ 2)
                ⟨pow_pos hr 2, hbase⟩ y ∂nashBaseMeasure (P none).flow z (r ^ 2)
                  ⟨pow_pos hr 2, hbase⟩

/-- **The existential small-scale statement over the local Gaussian child.** Row points
`x_k → z`; the uniform floor `B` at good scales `< τ₁`; the child at `η = ε / (1 + B)` and
`δ = √τ₁`; the tail `Sᶜ` costs at least `-B η`. -/
theorem nashTransferSmallScale'_of_localGaussian (hG : NashLocalGaussianStatement'.{u} E) :
    NashTransferSmallScaleStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hz htop ε hε
  obtain ⟨X, hX, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hIn (some k)).nonempty) hS.hConcentrated z
  subst hX
  obtain ⟨τ₁, hτ₁, B, hB0, hfl⟩ := limit_nashBaseBounds_uniform hS hIn hτ₀ ρ hTop X hconv
  set η : ℝ := ε / (1 + B) with hηdef
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨r, hr, hrδ, hbase, hnull, S, hSm, hmass, hint⟩ :=
    hG P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop (X none) hz htop η hη (Real.sqrt τ₁)
      (Real.sqrt_pos.2 hτ₁)
  refine ⟨r, hr, hbase, hnull, ?_⟩
  have hr2 : r ^ 2 < τ₁ := (Real.lt_sqrt hr.le).1 hrδ
  have hb := hfl (r ^ 2) (pow_pos hr 2) hr2 hbase hnull
  have hfI := integrable_nashIntegrand_of_nashBaseBounds (P none).flow (Module.finrank ℝ E)
    (X none) (r ^ 2) ⟨pow_pos hr 2, hbase⟩ hB0 hb
  obtain ⟨hlow, -, -⟩ := hb
  have := nashBaseMeasure_isFiniteMeasure (P none).flow (X none) (r ^ 2) ⟨pow_pos hr 2, hbase⟩
  set ν := nashBaseMeasure (P none).flow (X none) (r ^ 2) ⟨pow_pos hr 2, hbase⟩ with hν
  set f := nashIntegrand (P none).flow (Module.finrank ℝ E) (X none) (r ^ 2)
    ⟨pow_pos hr 2, hbase⟩ with hf
  rw [limitPointedNash_eq_nashBase (P none).flow (Module.finrank ℝ E) (X none) (r ^ 2)
    ⟨pow_pos hr 2, hbase⟩, ← integral_add_compl hSm hfI]
  have htail : -B * ν.real Sᶜ ≤ ∫ y in Sᶜ, f y ∂ν := by
    calc -B * ν.real Sᶜ = ∫ _ in Sᶜ, -B ∂ν := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ _ := integral_mono_ae (integrable_const _) hfI.integrableOn (ae_restrict_of_ae hlow)
  have hBη : -B * η ≤ -B * ν.real Sᶜ := by nlinarith
  have hηε : η * (1 + B) = ε := div_mul_cancel₀ _ (by linarith)
  linarith

variable (E) in
/-- **Theorem 15.45(c)′, lower half** (Bamler III `Thm_NN_in_limit` (c), l.5256, proof
l.5306–5323): `NashSmallScaleLowerBoundStatement' E`, over the local Gaussian child
`NashLocalGaussianStatement' E`. -/
theorem nashSmallScaleLowerBound' (hG : NashLocalGaussianStatement'.{u} E) :
    NashSmallScaleLowerBoundStatement'.{u} E :=
  nashSmallScaleLowerBound'_of_smallScale (nashTransferSmallScale'_of_localGaussian hG)

end RicciFlow.Bamler.Structure
