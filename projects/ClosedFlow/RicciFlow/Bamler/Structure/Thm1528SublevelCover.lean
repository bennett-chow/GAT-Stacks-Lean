/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528DimensionBound

/-! # Proposition 15.26 on the window, from the full limit and the radius extension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4935) and Lemma 15.16(a) (`Lem_tdrrm`(a), l.4741–4745).

The frozen child `Thm1528SublevelCoverStatement` knows `r̃_Rm` only on the window `(a, 0)`
(`IsThm1528Radius`). Proposition 15.26, and the original-sequence lemma
`exists_continuous_eventual_originalRadius_sublevel_cover` behind it, need `r̃_Rm` on all of
`𝒳_{<0}`: the cells `P*(x'; r)` of centres near `-T` reach the time `-T - r²`, and the lemma's
margin is `-T - η² ∈ I_∞`. For `a ∈ [-T - ε², -T)` this margin lies below the window, so the
window radius alone cannot be fed to the lemma. The proof therefore passes to a subsequence on
which `r̃_Rm` is defined on every window (`Lem_tdrrm`(a)), applies Proposition 15.26 there, and
uses that the two radii agree on the window.

## Refutation findings (the frozen child is not refuted)

* Constants: `r̄, C` depend on `(Y, A, T, ε)` only (`τ₀ = 1`), as in the original lemma's
  continuous `r₀ q, C₀ q`, `q = ((Y, 1), (A, T), ε)`.
* Range `r ∈ (0, r̄]`: the lemma's range `Ioc 0 (r₀ q)`.
* Centres in `{r̃ ≤ r} ∩ P*(x_∞; A, -T)`: the lemma's centre set `Q`; every point of `P*` has
  time `≥ -T > a`, so the centres below the top are at window times.
* `P*` conventions: both use `parabolicNeighborhood x A T 0` for the big set and
  `parabolicNeighborhood q r r² r²` for the cells, at the singleton pole slice.
* The exponent `-n - 2 + Δ - ε` is the lemma's `-k - η`, `k = n + 2 - Δ`, `η = ε`.

## Children

* `Thm1528FullSublevelCoverStatement` (Proposition 15.26 as printed, with `r̃_Rm` on every
  window);
* `Thm1528RadiusExtensionStatement` (`Lem_tdrrm`(a): a subsequence on which `r̃_Rm` is defined
  on every window, agreeing with every window radius of the original sequence).

Proved: `thm1528SublevelCover_of_children` and `thm1528Cover_of_grandchildren`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`r̃_Rm` on all of `𝒳_{<0}`** (`Lem_tdrrm`(a)): `rad` is the radius limit
(`IsThm1528Radius`) on every window `(a, 0)` and every tail `M` whose slabs start below `a`
and which satisfies the window `Setting`. Every time `t < 0` lies in such a window
(`IsLimitRowSlabLimit.exists_setting_restrict`). -/
def Thm1528IsFullRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (rad : R.flow.SpaceTime → ℝ≥0∞) : Prop :=
  ∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ (j + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    IsThm1528Radius Z φ R C M a rad

variable (E) in
/-- **Child: Proposition 15.26 as printed (`Prop_cover_sublevel_tdrrm`, l.4931–4935).** For
a sequence "that allows the definition of `r̃_Rm`" (`Thm1528IsFullRadius`), for `A`, `T` and
`ε > 0` there are `r̄, C` (before the rows) such that for `r ∈ (0, r̄]` at most
`C r^{-n-2+Δ-ε}` points of `{r̃ ≤ r} ∩ P*(x_∞; A, -T)` (below the top) have cells `P*(x'; r)`
covering that set. The margin `-T - ε² ∈ I_∞` is automatic for `I_∞ = (-∞, 0]`.
*Why true:* it is the transport of the proved original-sequence lemma
`CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover`
(`q = ((Y, 1), (A, T), ε)`, `T = 0`, `I_∞ = (-∞, 0]`, `F_∞ = R.flow`, pole the singleton
slice at `0`, whose kernel is `R.conjugate` with full support) to limit rows: the model change
`E → ℝ^{dim E}` (`ModelChangeTransport.lean`), the time shift `Tᵢ ↦ 0` of `slabFlow`, and the
transport of `C` to the source flows (almost-everywhere flow isometries off the null times
`{shiftStart, 0}`, `CorrespondenceAEIsometryTransportStatement`, together with the transport of
point convergence at times `< 0`). The radius hypothesis of the lemma is
`Thm1528IsFullRadius`, since a sequence converging within `C` to a point at time `t < 0`
converges within every window `(a, 0)`, `a < t`, of a far tail. Two inputs of the lemma are not
data of a `LimitRow`: connectedness of `Mᵢ` (only the pole component carries the support pair
at times `< 0`) and `k = n + 2 - Δ ≥ 0` (for `Δ ≥ n + 3` Assumption 15.6 fails, see
`Thm1528SublevelCoverStatement`). -/
def Thm1528FullSublevelCoverStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (A Tm : ℝ≥0) (ε : ℝ), 0 < ε → ∃ rbar Cst : ℝ, 0 < rbar ∧ 0 ≤ Cst ∧
  ∀ (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ rad : R.flow.SpaceTime → ℝ≥0∞, Thm1528IsFullRadius Z φ R C rad →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ hbase : (x₀.time : ℝ) - Tm ∈ R.times,
      ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) rbar →
        ∃ c : Finset R.flow.SpaceTime,
          (c : Set R.flow.SpaceTime) ⊆ {z | (z.time : ℝ) < 0 ∧ rad z ≤ (r : ℝ≥0∞)} ∩
            R.flow.parabolicNeighborhood x₀ A Tm 0 hbase ∧
          (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
          ∀ z ∈ {z : R.flow.SpaceTime | (z.time : ℝ) < 0 ∧ rad z ≤ (r : ℝ≥0∞)} ∩
              R.flow.parabolicNeighborhood x₀ A Tm 0 hbase,
            ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
              z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

variable (E) in
/-- **Child: `Lem_tdrrm`(a) (l.4741–4745), with the window radii.** Every limit-row slab limit
has a subsequence `φ ∘ ψ`, with a correspondence `C'` making it again a limit-row slab limit,
and a radius `rad'` defined on every window of the subsequence, which agrees at window times
with every window radius of the original sequence. *Why true:* `C'` is `C` reindexed along
`Option.map ψ` (the limit pair `R` is unchanged); `rad'` is the selection of `Lem_tdrrm`(a)
(in the repository for original sources: `CanonicalOriginalRadiusSourceCoverAtlas`, the
convergence clause of its radius). For agreement, at a window time `z` take a sequence
converging to `z` within `C'` (`exists_pointConvergesWithin_of_full_times`); restricted to the
window and interleaved with a window-converging sequence of the original sequence at the
indices off `ψ`, it converges within the original window, so `rad z` is the limit of its radii,
and `rad' z` is the limit along the subsequence. -/
def Thm1528RadiusExtensionStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∃ (ψ : ℕ → ℕ) (C' : MetricFlow.Correspondence.{u, u}
          (fun o => (limitRowFamily Z (φ ∘ ψ) R o).flow) (Iic (0 : ℝ))),
        StrictMono ψ ∧ IsLimitRowSlabLimit Z (φ ∘ ψ) R C' ∧
        ∃ rad' : R.flow.SpaceTime → ℝ≥0∞, Thm1528IsFullRadius Z (φ ∘ ψ) R C' rad' ∧
          ∀ (a : ℝ) (M : ℕ), (∀ j, (Z (φ (j + M))).shiftStart < a) →
            Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
              (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
            ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528Radius Z φ R C M a rad →
              ∀ z : R.flow.SpaceTime, (z.time : ℝ) ∈ Ioo a 0 → rad z = rad' z

/-- **Proposition 15.26 on the window over its two children.** The constants are those of the
full proposition; the subsequence of `Lem_tdrrm`(a) does not change `R`, `P*` or the window
values of the radius, and `P*(x_∞; A, -T)` lies at times `≥ -T > a`. -/
theorem thm1528SublevelCover_of_children {n Δ : ℕ}
    (hfull : Thm1528FullSublevelCoverStatement.{u} E n Δ)
    (hext : Thm1528RadiusExtensionStatement.{u} E) :
    Thm1528SublevelCoverStatement.{u} E n Δ := by
  intro _ hn hΔ Y A Tm ε hε
  obtain ⟨rb, Cs, hrb, hCs, h⟩ := hfull hn hΔ Y A Tm ε hε
  refine ⟨rb, Cs, hrb, hCs, ?_⟩
  intro Z hlim φ R C hZ a M hlt hS rad hrad haT x₀ hx₀ hbase r hr
  obtain ⟨ψ, C', -, hZ', rad', hrad', hagree⟩ := hext Y Z hlim φ R C hZ
  obtain ⟨c, hcsub, hcard, hcov⟩ := h Z hlim (φ ∘ ψ) R C' hZ' rad' hrad' x₀ hx₀ hbase r hr
  have hwin : ∀ z ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase, (z.time : ℝ) < 0 →
      (z.time : ℝ) ∈ Ioo a 0 := by
    rintro z ⟨hzl, -, -⟩ hz0
    have hzl' : (x₀.time : ℝ) - Tm ≤ (z.time : ℝ) := hzl
    rw [hx₀] at hzl'
    exact ⟨by linarith, hz0⟩
  refine ⟨c, ?_, hcard, ?_⟩
  · intro q hq
    obtain ⟨⟨hq0, hqr⟩, hqP⟩ := hcsub hq
    have hqw := hwin q hqP hq0
    refine ⟨⟨hqw, ?_⟩, hqP⟩
    rw [hagree a M hlt hS rad hrad q hqw]
    exact hqr
  · rintro z ⟨⟨hzw, hzr⟩, hzP⟩
    refine hcov z ⟨⟨hzw.2, ?_⟩, hzP⟩
    rw [← hagree a M hlt hS rad hrad z hzw]
    exact hzr

/-- **Theorem 15.28(a) over the children of Proposition 15.26** and the radius transfer. -/
theorem thm1528Cover_of_grandchildren {n Δ : ℕ}
    (hfull : Thm1528FullSublevelCoverStatement.{u} E n Δ)
    (hext : Thm1528RadiusExtensionStatement.{u} E)
    (htr : LimitRowWindowRadiusTransferStatement.{u} E) : Thm1528CoverStatement.{u} E n Δ :=
  thm1528Cover_of_children (thm1528SublevelCover_of_children hfull hext) htr

end RicciFlow.Bamler.Structure
