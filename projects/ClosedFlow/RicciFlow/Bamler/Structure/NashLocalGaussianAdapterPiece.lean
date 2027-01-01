/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashLowerBound

/-! # Theorem 15.45(c)′, lower half, over a local Gaussian bound at every good scale

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (c) (l.5256,
proof l.5306–5325), with the bounds `eq_fxpinfty_bounds` (l.5285–5290) and `eq_f_geq_m_C_star`
(l.5310–5312).

An add-only sibling of `NashLocalGaussianStatement'` (`NashLowerBoundPiece.lean`). That
statement asks for one good scale below every `δ`, which bundles the existence of scales with the
null condition `eq_dnu_SS_0_condition`. The sibling asks instead for the local Gaussian bound at
**every** small scale that satisfies the null condition, so it carries no null-scale content.

* `NashLocalGaussianEveryStatement' E`: for every `η > 0` there is `δ > 0` such that every good
  scale `r ∈ (0, δ)` has a measurable `S` with `ν_{z;s}|_{ℛ_s}(Sᶜ) ≤ η` and
  `∫_S f_z dν_{z;s}|_{ℛ_s} ≥ n/2 - η`.
* `nashSmallScaleLowerBound'_of_every`: the frozen `NashSmallScaleLowerBoundStatement' E` over
  it, by the uniform floor `limit_nashBaseBounds_uniform` (the tail `ℛ_s ∖ S` costs at least
  `-B η`), with no use of Theorem 15.45(a)′.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff
universe u uE

namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Local Gaussian asymptotics at a regular limit point at every good small scale, primed
rows** (Bamler III, proof of `Thm_NN_in_limit` (c), l.5313–5325). In the setting of
`NashSmallScaleLowerBoundStatement' E`, at a regular limit point `z` below a later limit time, for
every `η > 0` there is `δ > 0` such that for every scale `r ∈ (0, δ)` with `s = t(z) - r²` a
limit time and `ν_{z;s}(𝒮*) = 0` (eq. `eq_dnu_SS_0_condition`), some measurable `S` of the base
slice has `ν_{z;s}|_{ℛ_s}(Sᶜ) ≤ η` and `∫_S f_z dν_{z;s}|_{ℛ_s} ≥ n/2 - η`, where
`f_z = -log K(z;·) - (n/2) log(4π r²)`.

*Why true.* `S` is the image under a regular chart at `z` of the chart ball of radius `R r` at
time `s`: the chart Gaussian asymptotics (`ChartKernelNashLocalStatement`) applied to the chart
density of `K(z;·)`, which concentrates at the worldline at the parabolic rate (Lemma 9.19(a)).
The null condition makes the chart `n`-dimensional, since `S` carries mass and meets `ℛ*`. -/
def NashLocalGaussianEveryStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ z : (P none).flow.SpaceTime, z ∈ (P none).flow.regularPart →
      (∃ s ∈ I none, (z.time : ℝ) < s) →
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, ∀ hr : 0 < r, r < δ →
        ∀ hbase : (z.time : ℝ) - r ^ 2 ∈ (P none).times,
        (P none).flow.kernel ⟨_, hbase⟩ z.time
            (show (z.time : ℝ) - r ^ 2 ≤ z.time from sub_le_self _ (sq_nonneg r)) z.point
            {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
              smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
        ∃ S : Set ((P none).flow.Slice ⟨_, hbase⟩), MeasurableSet S ∧
          (nashBaseMeasure (P none).flow z (r ^ 2) ⟨pow_pos hr 2, hbase⟩).real Sᶜ ≤ η ∧
          (Module.finrank ℝ E : ℝ) / 2 - η ≤
            ∫ y in S, nashIntegrand (P none).flow (Module.finrank ℝ E) z (r ^ 2)
              ⟨pow_pos hr 2, hbase⟩ y ∂nashBaseMeasure (P none).flow z (r ^ 2)
                ⟨pow_pos hr 2, hbase⟩

variable {E}

/-- **Theorem 15.45(c)′, lower half, over the every-scale local Gaussian bound.** Row points
`x_k → z`; the uniform floor `B` at good scales `< τ₁`; the bound at `η = ε / (1 + B)` gives `δ`,
and `min δ √τ₁` works: at a good `r` below it, the tail `Sᶜ` costs at least `-B η`. -/
theorem nashSmallScaleLowerBound'_of_every (hG : NashLocalGaussianEveryStatement'.{u} E) :
    NashSmallScaleLowerBoundStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z hz htop ε hε
  obtain ⟨X, hX, hconv, -⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (hIn (some k)).nonempty) hS.hConcentrated z
  subst hX
  obtain ⟨τ₁, hτ₁, B, hB0, hfl⟩ := limit_nashBaseBounds_uniform hS hIn hτ₀ ρ hTop X hconv
  set η : ℝ := ε / (1 + B) with hηdef
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hloc⟩ := hG P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop (X none) hz htop η hη
  refine ⟨min δ (Real.sqrt τ₁), lt_min hδ (Real.sqrt_pos.2 hτ₁), ?_⟩
  intro r hr hrδ hbase hnull
  obtain ⟨S, hSm, hmass, hint⟩ :=
    hloc r hr (hrδ.trans_le (min_le_left _ _)) hbase hnull
  have hr2 : r ^ 2 < τ₁ := (Real.lt_sqrt hr.le).1 (hrδ.trans_le (min_le_right _ _))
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

end RicciFlow.Bamler.Structure
