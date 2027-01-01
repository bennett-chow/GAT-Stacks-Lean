/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Order.StrictMonoDiagonal
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-!
# Theorem 9.21 in atlas form: members along one diagonal subsequence (atlas lane A2, A2-A)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Theorem 9.21 (`Thm_smooth_convergence`, arXiv v2 `synthflow31-arxiv-2.tex` l.5430–5455; its proof
l.6018–6186), in the owner's atlas form (F0's `ConvergenceChart`). Checkpoint A2-A of atlas lane A2
(Theorem 9.21 in atlas form, scout S-L9's `thm921_atlas`; plan on the related development, comment project review).

The proof of Theorem 9.21 picks a chart `ψ^x` at every point `x ∈ R*` (l.6019), by Lemma 9.23,
and then a sequence of points `x_j ∈ R*` whose charts form a locally finite cover (l.6036). In the
subsequential atlas form each chart exists only along a further subsequence of any given one
(F0's `UniformChartAt`; the subsequence paragraph of Lemma 9.23, l.5483–5502). Countably many
charts are carried by a single diagonal subsequence; this file supplies that step.

## Main results

- `exists_strictMono_diagonal_of_eventuallyEq`: the library's diagonal argument
  `exists_strictMono_diagonal`, whose conclusion is on the tails `d (· + k)`, with the conclusion
  on the diagonal itself, for properties that pass to further subsequences and are invariant
  under eventual equality. With `d' j = d (2 j)`: for `j ≥ k`, `d' j = d (ρ j + k)` with
  `ρ j = 2 j - k`, and `ρ j = j` below `k` keeps `ρ` strictly monotone. (An index shift
  `d (· + k)` versus `d` is not an eventual equality, so `exists_strictMono_diagonal` alone does
  not suffice.)
- `ConvergenceChart.exists_diagonal`: if each set `W k` lies in the image of a member along a
  further subsequence of every subsequence (the body of F0's `UniformChartAt`, with `W` fixed),
  then along one further subsequence `d` of a given `σ` there is, for every `k`, a member along
  `σ ∘ d` whose image contains `W k`. Members pass to further subsequences by F0/A0a's
  `ConvergenceChart.comp` followed by Air's `ConvergenceChart.ofMapMap` (`Lemma923ChartExport`),
  and to eventually equal index maps by A0a's `ConvergenceChart.ofEventuallyEq`
  (`ConvergenceChartSubseq`); both keep the limit chart.

## Labels

Both results are **P**. No condition (K), no named `Prop` packaging a conclusion and no
definition is introduced.
-/

open Set Filter

universe u v

/-- **Diagonal subsequence with the conclusion on the diagonal itself.** If every strictly
monotone `g` has a further strictly monotone `g ∘ ψ` with property `Q k`, and each `Q k` passes
to further strictly monotone subsequences and is invariant under eventual equality, then one
strictly monotone `d` has every `Q k`. From `exists_strictMono_diagonal` (tails `d (· + k)`)
with `d' j = d (2 j)`. -/
theorem exists_strictMono_diagonal_of_eventuallyEq {Q : ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ k (g : ℕ → ℕ), StrictMono g → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Q k (g ∘ ψ))
    (hsub : ∀ k (f : ℕ → ℕ), StrictMono f → Q k f → ∀ ψ : ℕ → ℕ, StrictMono ψ → Q k (f ∘ ψ))
    (hev : ∀ k (f f' : ℕ → ℕ), (∀ᶠ j in atTop, f j = f' j) → Q k f → Q k f') :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ k, Q k d := by
  obtain ⟨d, hd, hQ⟩ := exists_strictMono_diagonal hstep hsub
  have h2 : StrictMono fun j : ℕ => 2 * j := fun a b (hab : a < b) => show 2 * a < 2 * b by omega
  refine ⟨fun j => d (2 * j), hd.comp h2, fun k => ?_⟩
  have htail : StrictMono fun j => d (j + k) :=
    hd.comp fun a b hab => Nat.add_lt_add_right hab k
  let ρ : ℕ → ℕ := fun j => if j < k then j else 2 * j - k
  have hρ : StrictMono ρ := by
    intro a b hab
    simp only [ρ]
    split_ifs <;> omega
  refine hev k _ _ ?_ (hsub k _ htail (hQ k) ρ hρ)
  filter_upwards [eventually_ge_atTop k] with j hj
  have hjk : ¬ j < k := not_lt.mpr hj
  simp only [Function.comp_apply, ρ, hjk, ↓reduceIte]
  congr 1
  omega

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Atlas members along one diagonal subsequence** (A2-A): if for every `k` the set `W k` lies
in the image of a member along a further subsequence of every subsequence (the body of F0's
`UniformChartAt` with `W` fixed), then along a further subsequence `d` of `σ` there is, for
every `k`, a member along `σ ∘ d` whose image contains `W k`. `ConvergenceChart.comp` with
`ConvergenceChart.ofMapMap` passes members to further subsequences, and
`ConvergenceChart.ofEventuallyEq` to eventually equal index maps. -/
theorem ConvergenceChart.exists_diagonal {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (W : ℕ → Set (P none).flow.SpaceTime)
    (hW : ∀ k (σ' : ℕ → ℕ), StrictMono σ' → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∃ K : ConvergenceChart (fun o => P (o.map (σ' ∘ ns))) (C.reindex (Option.map (σ' ∘ ns))) J,
        W k ⊆ range K.lim.toSpaceTime) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ k, ∃ K : ConvergenceChart (fun o => P (o.map (σ ∘ d)))
      (C.reindex (Option.map (σ ∘ d))) J, W k ⊆ range K.lim.toSpaceTime := by
  refine exists_strictMono_diagonal_of_eventuallyEq (Q := fun k f => ∃ K : ConvergenceChart
    (fun o => P (o.map (σ ∘ f))) (C.reindex (Option.map (σ ∘ f))) J,
      W k ⊆ range K.lim.toSpaceTime) ?_ ?_ ?_
  · intro k g hg
    obtain ⟨ns, hns, K, hK⟩ := hW k (σ ∘ g) (hσ.comp hg)
    exact ⟨ns, hns, K, hK⟩
  · rintro k f - ⟨K, hK⟩ ψ hψ
    exact ⟨(K.comp hψ).ofMapMap, hK⟩
  · rintro k f f' hff' ⟨K, hK⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hff'
    exact ⟨K.ofEventuallyEq (σ' := σ ∘ f') fun j hj => congrArg σ (hN j hj), hK⟩

end Bamler.MetricFlow.SmoothConvergence
