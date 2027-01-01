/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashTransferCore

/-! # Convergence of the pointed Nash entropies (`Thm_NN_in_limit` (a)), closed over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (a) (l.5251),
proof l.5276–5302, along the whole given sequence (no subsequence is taken anywhere).

The frozen child `NashTransferEntropyConvergenceStatement E` of `NashTransferCore` is closed by
`nashTransferEntropyConvergence_of_children` over two statement-only children:

* `NashSupportRowLimitPointedNashStatement E` (**child, setting-free**): on a noncollapsed
  support row the intrinsic `limitPointedNash` is the smooth `pointedNashEntropy`, at every
  base time with a time of the row below it.
* `NashTransferIntrinsicConvergenceStatement E` (**child, the analytic content**): the frozen
  statement with `limitPointedNash` of the rows' pairs on the row side.

The glue (proved, `eventually_sub_sq_mem_times`): along a convergent sequence, eventually
`t_k - r²` is a time of the `k`-th pair with a time of that pair below it. Both the glue and the
setting-free child are reusable for Bamler III Theorem 2.10 (`Thm_NN_pass_to_limit`, l.616), whose
mechanism is the same.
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

/-- **Child (rows): the intrinsic entropy of a support row is the smooth one** (Bamler III,
Subsection 15.1, l.4531–4539 with the smooth definition of `subsec_NN_WW`, l.1838–1847; the
rows are the flows `X^i` with full regular part `R^i = M_i × I_i`, l.4479–4481). For a
noncollapsed support row `ρ` of a pair `P` (whole or restricted to `I ⊆ D`), a point `z` of `P`
and `τ > 0` such that `𝔱(z) - τ` is a time of `P` with a time of `P` strictly below it, the
pointed Nash entropy `limitPointedNash` of `P.flow` at `z` and scale `τ` equals the smooth
`𝒩_{z, 𝔱(z)}(τ)` of the row.

*Why true.* For `s = 𝔱(z) - τ < 𝔱(z) ≤ t₀`, the slice `P_s` is the support of `ν_{p,t₀;s}`,
which is all of `M` since the heat kernel is positive. With a time of `P` below `s`, the original
identity chart (model-changed to `𝓡 n`, `n = dim E`; compare
`isRegularPoint_ricciFlowHeatKernelSupport_of_lt` and `isRegularPoint_restrict_iff`) makes every
point of `P_s` regular, `s` is a left-accumulation time, and by uniqueness of continuous
densities (`eq_regularPartHeatKernel_of_comap_eq_withDensity`) `K(z;·) = K(z, 𝔱(z); ·, s)` on
`P_s`. The integral is then the smooth one, exactly as in the proved model test
`limitPointedNash_evolvingMetricFlowOfSuperRicciFlowOn`. It generalises
`RowLimitPointedNashStatement` from the rows of a `NoncollapsedFLimit` to every support row. -/
def NashSupportRowLimitPointedNashStatement : Prop :=
  ∀ (τ₀ Y₀ : ℝ) {I : Set ℝ} (P : MetricFlowPair.{u} I) (ρ : NashSupportRow.{u} E τ₀ Y₀ P)
    (z : P.flow.SpaceTime) (τ : ℝ), 0 < τ → (z.time : ℝ) - τ ∈ P.times →
    (∃ s ∈ P.times, s < (z.time : ℝ) - τ) →
    limitPointedNash P.flow (Module.finrank ℝ E) z τ =
      pointedNashEntropy ρ.metric ρ.kernel ((z.time : ℝ) - τ) z.time (ρ.point z)

/-- **Child (limit): intrinsic convergence of the pointed Nash entropies** (Bamler III
`Thm_NN_in_limit` (a), l.5251, proof l.5276–5302, along the whole given sequence by
`Cor_RRstar_RR`, l.5264). The hypotheses of `NashTransferEntropyConvergenceStatement`, with the
intrinsic entropies `limitPointedNash` of the rows' pairs on the row side:
`𝒩_{x_k}(r²) → 𝒩_{x_∞}(r²)`.

*Why true.* Given the rows child it is equivalent to the frozen statement
(`nashTransferEntropyConvergence_of_children`: eventually `t_k - r²` is a row time with room
below). The source proof (l.5276–5302): `Lem_conv_P_star` and `Prop_NN_variation_bound` give
`𝒩_{x_k,t_k}(r²) ≥ -C`; hence `f_{x_k,t_k} ≥ -C` (`Prop_L_infty_HK_bound`) and
`∫ e^{-f/2} dg ≤ C` (`Prop_int_ealphaf`); these pass to `f_{x_∞}` on `R*` (Bamler II, Theorem
9.21); by Cauchy–Schwarz the integrals of `f e^{-f}` off the good sets are small, by
`ν_{x_∞; t_∞ - r²}(𝒮*) = 0`, and on the good sets the integrands converge smoothly. -/
def NashTransferIntrinsicConvergenceStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ (_ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k))),
    ∀ (X : ∀ o, (P o).flow.SpaceTime) (r : ℝ), 0 < r →
      ∀ hbase : ((X none).time : ℝ) - r ^ 2 ∈ (P none).times,
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      (P none).flow.kernel ⟨_, hbase⟩ (X none).time
          (show ((X none).time : ℝ) - r ^ 2 ≤ (X none).time from sub_le_self _ (sq_nonneg r))
          (X none).point
          {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      Tendsto (fun k => limitPointedNash (P (some k)).flow (Module.finrank ℝ E) (X (some k))
          (r ^ 2)) atTop
        (𝓝 (limitPointedNash (P none).flow (Module.finrank ℝ E) (X none) (r ^ 2)))

variable {E}

/-- **The base times are eventually row times, with room below** (glue). In the standing
assumptions of Bamler II, Section 9.4, if `t_∞ - r²` is a limit time and `t_k → t_∞`, then
eventually `t_k - r²` is a time of the `k`-th pair and some time of that pair lies strictly
below it. No subsequence is taken. -/
theorem eventually_sub_sq_mem_times {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ} {H : NNReal}
    (hS : Setting P C W H) (X : ∀ o, (P o).flow.SpaceTime) {c : ℝ}
    (hbase : ((X none).time : ℝ) - c ∈ (P none).times)
    (hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)))
    (hc : 0 ≤ c) :
    ∀ᶠ k in atTop, ((X (some k)).time : ℝ) - c ∈ (P (some k)).times ∧
      ∃ s ∈ (P (some k)).times, s < ((X (some k)).time : ℝ) - c := by
  obtain ⟨s, hs, hslt⟩ := hS.leftOpen none _ ((P none).subset hbase)
  have hss : Icc s s ⊆ I none := by
    intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact hs
  have hev1 : ∀ᶠ k in atTop, s ∈ I (some k) :=
    (hS.converges s s hss).2.1.mono fun k hk => hk.1 (left_mem_Icc.2 le_rfl)
  have hev2 : ∀ᶠ k in atTop, s < ((X (some k)).time : ℝ) - c :=
    (hTt.sub_const c).eventually (lt_mem_nhds hslt)
  filter_upwards [hev1, hev2] with k hk hk2
  have heq : (P (some k)).times = I (some k) :=
    (P (some k)).subset.antisymm (hS.fullyDefined (some k))
  have hk' : s ∈ (P (some k)).times := heq.ge hk
  exact ⟨(hS.ordConnected_times (some k)).out hk' (X (some k)).time.2
    ⟨hk2.le, sub_le_self _ hc⟩, s, hk', hk2⟩

/-- **`Thm_NN_in_limit` (a), closed over its two children.** The intrinsic convergence child
gives `𝒩_{x_k}(r²) → 𝒩_{x_∞}(r²)` for the rows' pairs; eventually `t_k - r²` is a row time with
room below (`eventually_sub_sq_mem_times`), where the rows child identifies the intrinsic and
smooth entropies. The whole sequence converges; no subsequence is taken. -/
theorem nashTransferEntropyConvergence_of_children
    (hrow : NashSupportRowLimitPointedNashStatement.{u} E)
    (hlim : NashTransferIntrinsicConvergenceStatement.{u} E) :
    NashTransferEntropyConvergenceStatement.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ X r hr hbase hconv hnull
  refine (hlim P C W hS hIn τ₀ Y₀ hτ₀ ρ X r hr hbase hconv hnull).congr' ?_
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  filter_upwards [eventually_sub_sq_mem_times hS X hbase hTt (sq_nonneg r)] with k hk
  exact hrow τ₀ Y₀ (P (some k)) (ρ k) (X (some k)) (r ^ 2) (pow_pos hr 2) hk.1 hk.2

end RicciFlow.Bamler.Structure
