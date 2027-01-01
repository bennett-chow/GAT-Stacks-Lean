/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLineConstancyChildren

/-! # Theorem 15.50 (v): the slice-slope line child, over a derivative bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v),
TeX lines 5398–5430 (eq_fsetaefs and "the right-hand side goes to zero"). This file proves
`Thm1550LineTruncSlopeStatement` (`Thm1550EntropyLineConstancyChildren.lean`) over one named
child, `Thm1550LineTruncSlopeDerivStatement`: along the line, `s ↦ S_r(s)`, the truncated slice
integral at `x_s = (t, γ s)`, is continuous on `[α, β]` and differentiable on `(α, β)` with
`|S_r'(s)| ≤ (L/r) |{0 < Rad ≤ 2r} ∩ P*(x₀; A, -Tm) ∩ ℛ_{<0}|_{g_{t-σ}}`. The mean value
theorem (`exists_hasDerivAt_eq_slope`) integrates this over `[α, β]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Mean value step.** If `f` is continuous on `[α, β]`, differentiable on `(α, β)` with
`|f'| ≤ L₁ v`, then `ofReal |f α - f β| ≤ ofReal ((L₁ (β - α) + 1) / r) * V` whenever
`L₁ ≥ 0`, `r > 0` and `ofReal (L₁ / r)`-bounds hold against `V`. -/
theorem elc1550E_mvt_bound {f : ℝ → ℝ} {α β L r : ℝ} {V : ℝ≥0∞} (hαβ : α ≤ β) (hL : 0 ≤ L)
    (hr : 0 < r) (hc : ContinuousOn f (Icc α β))
    (hd : ∀ s ∈ Ioo α β, ∃ d : ℝ, HasDerivAt f d s ∧
      ENNReal.ofReal |d| ≤ ENNReal.ofReal (L / r) * V) :
    ENNReal.ofReal |f α - f β| ≤ ENNReal.ofReal ((L * (β - α) + 1) / r) * V := by
  have hL' : 0 < (L * (β - α) + 1) / r :=
    div_pos (by nlinarith [mul_nonneg hL (sub_nonneg.2 hαβ)]) hr
  by_cases hV : V = ⊤
  · rw [hV, ENNReal.mul_top (ENNReal.ofReal_pos.2 hL').ne']
    exact le_top
  rcases hαβ.lt_or_eq with hlt | heq
  swap
  · rw [heq, sub_self, abs_zero, ENNReal.ofReal_zero]
    exact bot_le
  have hLr : 0 ≤ L / r := div_nonneg hL hr.le
  set v := V.toReal with hv
  have hV' : V = ENNReal.ofReal v := (ENNReal.ofReal_toReal hV).symm
  have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
  choose! f' hf' hb using hd
  obtain ⟨c, hcm, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hc hf'
  have hbc := hb c hcm
  rw [hV', ← ENNReal.ofReal_mul hLr, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hLr hv0)] at hbc
  have hpos : 0 < β - α := sub_pos.2 hlt
  have heq : f α - f β = -(f' c * (β - α)) := by
    rw [hslope]
    field_simp
    ring
  rw [hV', ← ENNReal.ofReal_mul hL'.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [heq, abs_neg, abs_mul, abs_of_pos hpos]
  calc |f' c| * (β - α) ≤ L / r * v * (β - α) := by gcongr
    _ ≤ (L * (β - α) + 1) / r * v := by
        have he : (L * (β - α) + 1) / r * v = L / r * v * (β - α) + v / r := by
          field_simp
        rw [he]
        linarith [div_nonneg hv0 hr.le]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (the derivative of the slice integral along the line).** With the hypotheses of
`Thm1550LineTruncSlopeStatement`: there are `x₀` at time `0`, `A, Tm` and `L ≥ 0` such that for
every `r > 0` and `σ ∈ [τ/2, τ]`, `S_r(s) = elc1550TruncSlice (η_r) δ (t, γ s) σ` is continuous on
`[α, β]` and has, at each `s ∈ (α, β)`, a derivative `d` with
`|d| ≤ (L/r) |{0 < Rad ≤ 2r} ∩ P*(x₀; A, -Tm) ∩ ℛ_{<0}|_{g_{t-σ}}`.

*Why true.* This is steps (1)–(3) of the docstring of `Thm1550LineTruncSlopeStatement`: with
`u = t - σ`, `H(k) = (-log k - c) ψ_δ(c' k) k`, `S_r(s) = ∫_{ℛ_u} H(K_s) η_r dg_u`
(`comap_kernel_eq_withDensity_regularPartHeatKernel`); the integrands are supported in one
compact subset of `ℛ_u` for all `s ∈ [α, β]` (Gaussian upper bound, `thm1560KernelSuperlevelPStar`,
and (b5) of `Thm1560IsLimitCutoff`), so `S_r` is continuous and may be differentiated under the
integral (`Elc1550KernelLineDeriv`); Green's identity with `Δy∞_l = 0` gives
`S_r'(s) = ∫ H(K_s) ∇y∞_l · ∇η_r dg_u`, supported in the open set `{0 < η_r < 1} ⊆
{r ≤ Rad < 2r}`, with `|H| ≤ C_δ Kmax`, `|∇η_r| ≤ C₀/r`, `|∇y∞_l| = 1`; so `L = C_δ Kmax C₀`. -/
def Thm1550LineTruncSlopeDerivStatement (k : ℕ) : Prop :=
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
      ∀ (hI' : R.times.OrdConnected) (hIn' : R.times.Nontrivial)
        (hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
        Thm1560IsLimitCutoff R hI' hIn' hcompat' 2 C₀ Rad η →
      ∀ (t : R.times), a < (t : ℝ) → (t : ℝ) < 0 → ∀ (l : Fin k) (α β : ℝ), α ≤ β →
      ∀ γ : ℝ → R.flow.Slice t,
        (∀ σ ∈ Icc α β, (⟨t, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) →
        LipschitzOnWith 1 γ (Icc α β) →
        (∀ σ ∈ Icc α β, yinf l ⟨t, γ σ⟩ = yinf l ⟨t, γ α⟩ + (σ - α)) →
        Elc1550KernelLineDeriv R.flow a yinf t l α β γ →
        ∀ τ : ℝ, 0 < τ → a < (t : ℝ) - τ → ∀ δ : ℝ, 0 < δ →
        ∃ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 ∧ ∃ (A Tm : ℝ≥0)
          (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times) (L : ℝ), 0 ≤ L ∧
          ∀ r : ℝ≥0, 0 < r → ∀ σ ∈ Icc (τ / 2) τ,
            ContinuousOn (fun s => elc1550TruncSlice R.flow (Module.finrank ℝ E)
              (elc1550CutWeight R.flow (η (r : ℝ))) δ ⟨t, γ s⟩ σ) (Icc α β) ∧
            ∀ s ∈ Ioo α β, ∃ d : ℝ,
              HasDerivAt (fun s' => elc1550TruncSlice R.flow (Module.finrank ℝ E)
                (elc1550CutWeight R.flow (η (r : ℝ))) δ ⟨t, γ s'⟩ σ) d s ∧
              ENNReal.ofReal |d| ≤ ENNReal.ofReal (L / r) *
                (thm1560Spacetime R.flow hI' hIn' hcompat').sliceVolume ((t : ℝ) - σ)
                  {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧
                    0 < Rad x ∧ Rad x ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) ∧
                    (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase}

/-- **`Thm1550LineTruncSlopeStatement` over the derivative bound along the line.** -/
theorem thm1550LineTruncSlope_of_deriv {k : ℕ}
    (hSD : Thm1550LineTruncSlopeDerivStatement.{u} E k) :
    Thm1550LineTruncSlopeStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa
    δ hδ
  obtain ⟨x₀, hx₀, A, Tm, hbase, L, hL, hb⟩ := hSD Y Z y hlim hy φ R C hZ a M hlt hS hI hIn
    hcompat D ξ hξ yinf hconv hgram hhess htime htie hker hI' hIn' hcompat' C₀ Rad η hcd t hat
    ht0 l α β hαβ γ hreg hLip hlin hder τ hτ hτa δ hδ
  refine ⟨x₀, hx₀, A, Tm, hbase, L * (β - α) + 1,
    by nlinarith [mul_nonneg hL (sub_nonneg.2 hαβ)], fun r hr σ hσ => ?_⟩
  obtain ⟨hc, hd⟩ := hb r hr σ hσ
  exact elc1550E_mvt_bound hαβ hL (by exact_mod_cast hr) hc hd

end RicciFlow.Bamler.Structure
