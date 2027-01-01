/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550Full
import RicciFlow.Bamler.Structure.LimitPointedNash

/-! # Theorem 15.50 (v): completeness of the `∇y∞_l` for `Δ ≥ 2`, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, paragraphs 4–6 (TeX lines
5391–5430). The frozen child `Thm1550CompletenessStatement n Δ k` (`Thm1550Full.lean`, line 358)
is proved here, for every `Δ ≥ 2`, over three children. The consumer needs `Δ = 2`; there the only
splitting-regularity input is `CanonicalSplittingRegularity n 2` (proved,
`canonicalSplittingRegularity_two_proved`, `CanonicalSplittingRegularityTwoProved.lean`).

## Reading of "trajectory of `∇y∞_l`"

A `y∞_l`-line on `[α, β]` in `ℛ_t` is a curve `γ` in `ℛ_t`, `1`-Lipschitz for `d_t`, with
`y∞_l(γ σ) = y∞_l(γ α) + (σ - α)`. Since `|∇y∞_l| = 1` and `d_t` is locally the length metric
of `g_t` on `ℛ_t`, these are exactly the integral curves of `∇y∞_l` (equality in
`|y∞_l(γ σ) - y∞_l(γ σ')| ≤ d_t(γ σ, γ σ') ≤ |σ - σ'|`); this is the chart-free form of
`Thm1550Complete`.

## Children

* `Thm1550EntropyLineConstancyStatement n Δ k` (TeX lines 5398–5430; the only place `Δ ≥ 2`
  enters): along a `y∞_l`-line in `ℛ_t`, `t ∈ (a, 0)`, the integrated pointed Nash entropy
  `thm1550IntNash z τ = ∫_{τ/2}^{τ} 𝒩_z(τ'') dτ''` is constant, for `t - τ > a`.
* `Thm1550EntropyLocalLinesStatement k` (TeX lines 5393–5397; Theorem 15.45(b)(c), `Δ ≥ 1`
  only): for `x ∈ ℛ_{(a,0)}` there are `τ` and `δ > 0` such that through every `z ∈ ℛ_{t(x)}`
  with `thm1550IntNash z τ = thm1550IntNash x τ` passes a `y∞_l`-line on `[-δ, δ]`.
* `UnitLineExtensionStatement` (generic metric spaces): uniform local lines through a set of good
  points, whose points are good, extend to global `1`-Lipschitz lines (the maximal trajectory
  cannot stop).

## Refutation pass (Δ bookkeeping)

`Thm1550EntropyLocalLinesStatement` carries no `Δ` and no splitting regularity: Theorem 15.45(b)
needs Lemma 15.16 and the null condition for almost every scale, which hold at `Δ = 1`
(`canonicalSplittingRegularity_one`, proved). `Thm1550EntropyLineConstancyStatement` takes
`CanonicalSplittingRegularity n Δ` and `2 ≤ Δ` (Lemma 15.27(a): the cutoff error is
`≤ C r^{-1} r^{Δ - ε} → 0`, needing `Δ > 1`); instantiated at `Δ = 2` it uses only
`CanonicalSplittingRegularity n 2`. No statement here uses `Δ > 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The integrated pointed Nash entropy `∫_{τ/2}^{τ} 𝒩_z(τ'') dτ''` (the source's
`(2/τ') ∫_{τ'/2}^{τ'} 𝒩`, without the normalisation `2/τ'`). -/
def thm1550IntNash {I : Set ℝ} (F : MetricFlow.{u} I) (n : ℕ) (z : F.SpaceTime) (τ : ℝ) : ℝ :=
  ∫ σ in τ / 2..τ, limitPointedNash F n z σ

/-! ## The generic child -/

/-- **Child (generic metric spaces): uniform local lines extend to global lines.** Let `δ > 0`
and suppose that through every good point `z` passes a curve `c` with `c 0 = z`, good on
`[-δ, δ]`, `1`-Lipschitz there, and `f(c σ) = f z + σ` there. Then through every good point
passes a curve on all of `ℝ`, good, `1`-Lipschitz, with `f(γ σ) = f z + σ`.

*Route.* Step forward: `z₀ = z`, `z_{j+1} = c_{z_j}(δ)` (good by hypothesis), and backward with
`c_{w_j}(-δ)`; set `γ(σ) = c_{z_j}(σ - jδ)` for `σ ∈ [jδ, (j+1)δ)` and symmetrically for
`σ < 0`. On each piece `γ` is `1`-Lipschitz and `f(γ σ) = f z + σ` by induction on `j`; across
pieces the triangle inequality at the grid points gives `d(γ σ, γ σ') ≤ |σ - σ'|`. Size:
150–250 lines.

*Truth check.* True in every pseudometric space (no completeness needed: the curves are given).
Not vacuous: `X = ℝ`, `f = id`, `Good = univ`, `c_z(σ) = z + σ`. -/
def UnitLineExtensionStatement : Prop :=
  ∀ (X : Type u) [PseudoMetricSpace X] (Good : X → Prop) (f : X → ℝ) (δ : ℝ), 0 < δ →
    (∀ z, Good z → ∃ c : ℝ → X, c 0 = z ∧ (∀ σ ∈ Icc (-δ) δ, Good (c σ)) ∧
      LipschitzOnWith 1 c (Icc (-δ) δ) ∧ ∀ σ ∈ Icc (-δ) δ, f (c σ) = f z + σ) →
    ∀ z, Good z → ∃ γ : ℝ → X, γ 0 = z ∧ (∀ σ, Good (γ σ)) ∧ LipschitzWith 1 γ ∧
      ∀ σ, f (γ σ) = f z + σ

/-! ## The limit children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (constancy of the integrated entropy along `y∞_l`-lines; TeX lines 5398–5430).**
With all hypotheses of `Thm1550CompletenessStatement n Δ k` (`Δ ≥ 2`): for `t ∈ (a, 0)`, a
`y∞_l`-line `γ` on `[α, β]` in `ℛ_t` and `τ > 0` with `t - τ > a`,
`thm1550IntNash γ(α) τ = thm1550IntNash γ(β) τ`.

*Why true (the source's proof).* Write `K(γ(s); ·) = (4πτ)^{-n/2} e^{-f_s}` on
`ℛ_{[t-τ, t-τ/2]}`. The line is an integral curve of `∇y∞_l`, so (iv)
(`Thm1550KernelIdentity`, a hypothesis) gives `∂_s f_s = ±∇y∞_l · ∇f_s` with the divergence-free
field `∇y∞_l` (`Δy∞_l = 0` from (ii)). Against the cutoffs `η_r` of Lemma 15.27(b) and
`η̄_δ(e^{-f_s})` (compact support, Lemma 15.16 and 15.27(b5)), integration by parts leaves
`∫∫ f_s η̄_δ(e^{-f_s}) ∇y∞_l · ∇η_r`, bounded by `C r^{-1} · r^{Δ - ε}` (Lemma 15.27(a),
(b3)), which tends to `0` as `r → 0` since `Δ ≥ 2`; then `δ → 0` by dominated convergence
(Lemma 15.16: `-f_s ≤ C`, `∫∫ |f_s e^{-f_s}| ≤ C`, uniformly for `s ∈ [α, β]`). The same
argument with `F(k) = k` keeps `ν(ℛ_{t''})` constant, so the integrand `(-log K - (n/2) log
4πτ'') K` of `limitPointedNash` integrates to a constant in `s`. Size: large (estimate 800–1500
lines over Lemmas 15.16 and 15.27 on limit-row windows); planned split: (a) `∂_s` of the slice
entropy integrand from (iv), (b) the cutoff integration by parts with the `Δ ≥ 2` volume bound,
(c) the `δ → 0` and `r → 0` limits.

*Truth check.* Not vacuous: rows `ℝ^k × N`, where the lines are `ℝ^k`-translations and the
entropy is translation invariant. Junk: `limitPointedNash` integrates over `ℛ_{t-τ''}` only and
`log 0 = 0` occurs only on a `ν`-null set (`K > 0` on the support). `Δ` enters only through
Lemma 15.27(a) at `Δ`; at `Δ = 2` nothing above `Δ = 2` is used. -/
def Thm1550EntropyLineConstancyStatement (n Δ k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 2 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ (l : Fin k) (α β : ℝ), α ≤ β →
      ∀ γ : ℝ → R.flow.Slice t,
        (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) →
        LipschitzOnWith 1 γ (Icc α β) →
        (∀ σ ∈ Icc α β, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, γ α⟩ + (σ - α)) →
        ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ →
          thm1550IntNash R.flow (Module.finrank ℝ E) ⟨t, γ α⟩ τ =
            thm1550IntNash R.flow (Module.finrank ℝ E) ⟨t, γ β⟩ τ

variable (E) in
/-- **Child (uniform local lines at equal entropy; TeX lines 5393–5397, Theorem 15.45(b)(c)).**
With the hypotheses of `Thm1550CompletenessStatement` except `Δ` and the splitting regularity:
for `x ∈ ℛ_{(a,0)}` and `l` there are `τ > 0` with `t(x) - τ > a` and `δ > 0` such that through
every `z ∈ ℛ_{t(x)}` with `thm1550IntNash z τ = thm1550IntNash x τ` passes a `y∞_l`-line on
`[-δ, δ]` in `ℛ_{t(x)}`.

*Why true (the source's proof).* By Theorem 15.45(c) (`x ∈ ℛ`), `𝒩_x(τ'') → 0` along scales with
the null condition, which hold for almost every scale (`Δ ≥ 1`); with `𝒩 ≤ 0` and the lower bound
of `Prop_NN_variation_bound`, choose `τ` with `t(x) - τ > a` and
`thm1550IntNash x τ ≥ -ε₀ τ / 4`. If `z` has the same integral, then on a set of `τ''` of positive
measure in `[τ/2, τ]` both `𝒩_z(τ'') ≥ -ε₀` and the null condition hold, so Theorem 15.45(b)
gives `r̃(z) ≥ ε₀ √(τ/2) =: ρ` (Lane C: `thm1545b'`, `Thm1545bIntrinsicStatement'`): an
unscathed neighbourhood with `|Rm| ≤ ρ^{-2}`, whose slice ball `B(z, ρ)` is relatively compact
in `ℛ_{t(x)}`. The integral curve of the unit field `∇y∞_l` (Gram, a hypothesis) from `z` has
`g`-speed `1`, so it stays in `B(z, ρ)` for `|σ| < ρ` and exists there; take `δ = ρ/2`. It is
`1`-Lipschitz for `d_t` (`d_t ≤` length on `ℛ_t`) with `y∞_l(c σ) = y∞_l(z) + σ`. Size:
400–700 lines (transport of Theorem 15.45(b)′ to the window, the a.e. null condition at `Δ = 1`,
and local ODE existence in the unscathed ball); planned split: (a) the entropy-to-radius floor
`r̃(z) ≥ ρ` at equal integrated entropy, (b) local lines in an unscathed ball.

*Truth check.* Not vacuous (rows `ℝ^k × N`). `δ` depends on `x` only through `τ`, which is
what uniformity needs. Uses nothing above `Δ = 1`. -/
def Thm1550EntropyLocalLinesStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
        (ξ : ℕ → ℕ), StrictMono ξ → ∀ yinf : Fin k → R.flow.SpaceTime → ℝ,
      Thm1550Converges D y ξ yinf → Thm1550Gram R.flow a yinf →
      Thm1550Hessian R.flow a yinf → Thm1550TimeInvariant R.flow a yinf →
      D.Thm1550KernelTie → Thm1550KernelIdentity R.flow a yinf →
      ∀ x ∈ thm1550Reg R.flow a, ∀ l : Fin k, ∃ τ : ℝ, 0 < τ ∧ a < (x.time : ℝ) - τ ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ z : R.flow.Slice x.time,
          (⟨x.time, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
          thm1550IntNash R.flow (Module.finrank ℝ E) ⟨x.time, z⟩ τ =
            thm1550IntNash R.flow (Module.finrank ℝ E) x τ →
          ∃ c : ℝ → R.flow.Slice x.time, c 0 = z ∧
            (∀ σ ∈ Icc (-δ) δ, (⟨x.time, c σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) ∧
            LipschitzOnWith 1 c (Icc (-δ) δ) ∧
            ∀ σ ∈ Icc (-δ) δ, yinf l ⟨x.time, c σ⟩ = yinf l ⟨x.time, z⟩ + σ

/-! ## The glue -/

/-- **Theorem 15.50 (v) over its three children, every `Δ ≥ 2`.** Fix `x ∈ ℛ_{(a,0)}` and `l`;
the local child gives `τ`, `δ`. Call `z ∈ ℛ_{t(x)}` good if its integrated entropy at `τ` equals
that of `x`. Through a good `z` the local child gives a line on `[-δ, δ]`; its points are good
by the constancy child on the sub-lines `[0, σ]` and `[σ, 0]`. The generic child extends to a
global line. -/
theorem thm1550Completeness_of_children {n Δ k : ℕ}
    (hCst : Thm1550EntropyLineConstancyStatement.{u} E n Δ k)
    (hLoc : Thm1550EntropyLocalLinesStatement.{u} E k)
    (hExt : UnitLineExtensionStatement.{u}) :
    Thm1550CompletenessStatement.{u} E n Δ k := by
  intro _ hn hcsr hΔ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram
    hhess htime htie hker x hx l
  obtain ⟨τ, hτ, hτa, δ, hδ, hloc⟩ := hLoc Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D
    ξ hξ yinf hconv hgram hhess htime htie hker x hx l
  let Good : R.flow.Slice x.time → Prop := fun z =>
    (⟨x.time, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart ∧
      thm1550IntNash R.flow (Module.finrank ℝ E) ⟨x.time, z⟩ τ =
        thm1550IntNash R.flow (Module.finrank ℝ E) x τ
  let f : R.flow.Slice x.time → ℝ := fun z => yinf l ⟨x.time, z⟩
  have hcst := hCst hn hcsr hΔ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf
    hconv hgram hhess htime htie hker x.time hx.2.1 hx.2.2 l
  have hstep : ∀ z, Good z → ∃ c : ℝ → R.flow.Slice x.time, c 0 = z ∧
      (∀ σ ∈ Icc (-δ) δ, Good (c σ)) ∧ LipschitzOnWith 1 c (Icc (-δ) δ) ∧
      ∀ σ ∈ Icc (-δ) δ, f (c σ) = f z + σ := by
    rintro z ⟨hzr, hzA⟩
    obtain ⟨c, hc0, hcr, hcL, hcy⟩ := hloc z hzr hzA
    refine ⟨c, hc0, fun σ hσ => ⟨hcr σ hσ, ?_⟩, hcL, hcy⟩
    rw [← hzA]
    rcases le_total 0 σ with h | h
    · have hsub : Icc 0 σ ⊆ Icc (-δ) δ := Icc_subset_Icc (by linarith) hσ.2
      have e := hcst 0 σ h c (fun σ' hσ' => hcr σ' (hsub hσ')) (hcL.mono hsub)
        (fun σ' hσ' => by rw [hcy σ' (hsub hσ'), hc0, sub_zero]) τ hτ hτa
      rw [hc0] at e
      exact e.symm
    · have hsub : Icc σ 0 ⊆ Icc (-δ) δ := Icc_subset_Icc hσ.1 (by linarith)
      have e := hcst σ 0 h c (fun σ' hσ' => hcr σ' (hsub hσ')) (hcL.mono hsub)
        (fun σ' hσ' => by rw [hcy σ' (hsub hσ'), hcy σ hσ]; ring) τ hτ hτa
      rw [hc0] at e
      exact e
  obtain ⟨γ, hγ0, hγG, hγL, hγy⟩ := hExt (R.flow.Slice x.time) Good f δ hδ hstep x.point
    ⟨hx.1, rfl⟩
  exact ⟨γ, hγ0, fun σ => (hγG σ).1, hγL, hγy⟩

end RicciFlow.Bamler.Structure
