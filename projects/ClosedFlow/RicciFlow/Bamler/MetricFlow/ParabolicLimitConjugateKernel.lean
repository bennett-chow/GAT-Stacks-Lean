/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitConjugateStage

/-!
# Claim 9.24.1(c) for conjugate heat kernels

Bamler, *Compactness theory of the space of super Ricci flows*, Theorem 9.24, Claim 9.24.1(c)
(TeX l.6244–6252), in the case of its proof for conjugate heat kernels (l.6257–6261): the
conjugate heat kernel `ν_{x̃}` based at a point `x̃` of `X^∞` is a limit within the
correspondence of conjugate heat kernels `ν_{x_i}` (Theorem 6.19); writing
`dν_{x_i} = K(x_i, ·) dg_i`, the reads `K(x_i, ·) ∘ ψ′_i` converge to `K(x̃, ·) ∘ χ` (Theorem
9.21(f) and Claim 9.24.1(b)), and a subsequence converges smoothly on the stage before `t(x̃)`.
Lane B4c (kernel path), step B4c.3 of scout S-924C's plan (refining S-924B §2 "B4", step 4). The
B8 core consumes it for the kernel clause of Theorem 9.24(b).

## Main result

- `ParabolicStage.exists_kernel_extension` (B4c.3): for a stage built from a local flow limit,
  base times `t_n → t(x∞)`, `b' ≤ b` and a point `x̃` of `X^∞` with `t(x∞) + b' < t(x̃)`, there is
  a smooth `w ≥ 0` solving the conjugate heat equation of the limit flow on `(a, b') × domain`
  that identifies with `K(x̃, ·)` (`ParabolicStage.IdentifiesWith`).

## Proof

Theorem 6.19 in the form of `Setting.exists_pointConvergesWithin_extend` gives `x_n → x̃` within
the correspondence; `pointConvergesWithin_iff` gives the convergence of the terminal times and of
the kernel flows on compacts; their chart densities are the heat kernels
(`isChartDensityBefore_regularPartHeatKernel`), nonnegative. Eventually
`t_{sub k} + b' ≤ t(x_{sub k})`, so B4c.1 gives the limit `w` and B4c.2s its identification.

## Labels

`ParabolicStage.exists_kernel_extension` is **C given** its hypotheses: Claim 9.24.1(c) for
conjugate heat kernels, in S-924C's `χ`-free form (the identification is `IdentifiesWith`, whose
within-convergence premise B8 supplies from Claim 9.24.1(b) on the stage `St.reindex (ns ∘ κ)`
of Air's (b)), on each window `(a, b')` with `b' ≤ b` and `t(x∞) + b' < t(x̃)`, each with its
own `w` (no single extension is glued); these windows exhaust the stage's part
`(a, min(b, t(x̃) − t(x∞))) × domain` of `P′_{<t*}`, `t* = t(x̃)` (review R-B4C, F1). V-9
(the project notes, Claim 4(e)): `K(x̃, ·)` is used only before
`t(x̃)`. Steps (iv)–(v) of S-924C (mixtures, general flows) are lane B4c-G.
-/

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-- **B4c.3: Claim 9.24.1(c) for conjugate heat kernels** (Theorem 9.24, TeX l.6252, proof
l.6257–6261; S-924C step B4c.3 on S-924B's B4 plan, with the lead's `IdentifiesWith`). For a stage
built from a local flow limit, base times `t_n → t(x∞)`, `b' ≤ b` and a point `x̃` of `X^∞` later
than `t(x∞) + b'`, the heat kernel `K(x̃, ·)` read on the stage extends to a smooth `w ≥ 0` solving
the conjugate heat equation of the limit flow on `(a, b') × domain`: `w (σ, y) = K(x̃, z)` whenever
the images of `(σ, y)` converge within the correspondence to `z ∈ R*`. The kernels at `x̃` are
limits of kernels at points `x_n → x̃` (Theorem 6.19); B4c.1 extracts `w` and B4c.2s identifies
it. Label **C given** its hypotheses (the `χ`-free form; V-9 Claim 4(e)). -/
theorem ParabolicStage.exists_kernel_extension {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (hSt : St.IsOfLocalFlowLimit)
    (xInf : (P none).flow.SpaceTime)
    (hbase : Tendsto (fun n => ((xs n).time : ℝ)) atTop (𝓝 (xInf.time : ℝ)))
    {b' : ℝ} (hb' : b' ≤ b) (xt : (P none).flow.SpaceTime)
    (hxt : (xInf.time : ℝ) + b' < xt.time) :
    ∃ w : ℝ × St.domain → ℝ, St.IsConjugateSolutionOn a b' w ∧
      St.IdentifiesWith C J b' w ((P none).flow.regularPartHeatKernel xt) := by
  obtain ⟨x, hx⟩ := hS.exists_pointConvergesWithin_extend xt xs
  obtain ⟨hT, hμ⟩ := (pointConvergesWithin_iff C _ _ J).1 hx
  have hIl : ∀ o, ∀ t ∈ (P o).times, ∃ s ∈ (P o).times, s < t := fun o => by
    rw [(P o).subset.antisymm (hS.fullyDefined o)]
    exact hS.leftOpen o
  have hv0 : ∀ o z, 0 ≤ (P o).flow.regularPartHeatKernel (extend xt x o) z := fun o z => by
    by_cases h : z ∈ (P o).flow.regularPart ∧ (z.time : ℝ) < (extend xt x o).time
    · exact regularPartHeatKernel_nonneg (hS.ordConnected_times o) (hIl o) h.1 h.2
    · exact (regularPartHeatKernel_of_not_mem h).ge
  have hv := fun o => isChartDensityBefore_regularPartHeatKernel (hS.ordConnected_times o)
    (hIl o) (extend xt x o)
  have hTk : ∀ᶠ k in atTop,
      ((xs (St.sub k)).time : ℝ) + b' ≤ ((extend xt x (some (St.sub k))).time : ℝ) := by
    have h1 := ((hbase.add_const b').sub hT).comp St.strictMono_sub.tendsto_atTop
    filter_upwards [h1.eventually (gt_mem_nhds (sub_neg.2 hxt))] with k hk
    exact (sub_neg.1 hk).le
  obtain ⟨φ, hφ, w, hw, hconv⟩ := St.exists_conjugate_limit_of_isOfLocalFlowLimit hSt hb'
    (fun o => ((extend xt x o).time : ℝ)) hTk _ _ hv0 hv
  exact ⟨w, hw, St.eq_of_cInfLocConvergesOn_of_pointConvergesWithin hS hb' _ hT _ _ hv0 hμ hv hφ
    hconv xInf hbase hxt.le ⟨xt.time, (P none).subset xt.time.2, hxt.le⟩⟩

end Bamler.MetricFlow.SmoothConvergence
