/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528HeatFlowSplit
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffNoLem1527

/-! # Theorem 15.28(d), the weighted identity (d-wz), split along the source (J786)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.28(d), l.5095–5213.
The node is `Thm1528HeatWeightedZeroStatement` (`Thm1528HeatFlowSplit.lean`, J776):
`∫_{ℛ_s} u² dν_{z;s} = 0` for a regular heat solution `u` from `t'` vanishing on `ℛ_{t'}`.

On `ℛ` the conjugate heat kernel is the density of `ν`, `v dg_t = dν_{z;t}`, so every integral
`∫_{ℛ*_t} u² v ψ dg_t` of the source is `∫_{ℛ_t} u² ψ dν_{z;t}`; the children below are stated in
this kernel form, which needs no volume measure on the limit slices.

## Split (this file)

* (wz-cut) = the existing node `Thm1560LimitCutoffStatement'` (Lemma 15.27 on the limit at the
  statement's own `Δ`, `Lem_eta_r_on_RR`, l.4952): the cutoffs `η_r` and the radius `r̃` used in
  the Claim. Open, with its own split (`thm1560LimitCutoff'_of_children`).
* (wz-kato) `Thm1528HeatWeightedKatoStatement` (l.5101–5210): given the Lemma 15.27 cutoff,
  measurable far cutoffs `φ_L ∈ [0, 1]` with `φ_L → 1` on `ℛ_s` and
  `∫_{ℛ_s} u² φ_L dν_{z;s} ≤ Cf / L` for `L ≥ 1`. Open; next split along the source:
  (wz-bd) the a-priori bounds `eq_v_bounds_as_limit`, `eq_u_bounds_loc_der` (l.5107–5117,
  est. 100–150); (wz-claim) Claim `Cl_int_parts_v_star` (l.5118–5160: `η_r` boundary terms
  `≤ C r⁻² |{r̃ ≤ 2r} ∩ P*| ≤ C r^{Δ - 5/2} → 0` for `Δ ≥ 3` by Lemma 15.27(a) at `ε = 1/2`
  (cf. `thm1569_tube_exponent`), worldline integration with (b6), `□u² ≤ 0`; est. 200–300);
  (wz-far) the far cutoff `φ_L = η ∘ w_L` (l.5162–5210: `|∇w_L| ≤ 10 L⁻¹`,
  `2∫∫|∇²w_L|² v ≤ 100 L⁻²`, support in `P*(x_∞; A(L), t')` by the Gaussian/variance bound of
  `ν`, and the final Cauchy–Schwarz estimate `≤ C L⁻¹`; est. 200–300).
* (wz-limit) **proved**: `integral_eq_zero_of_far_cutoff_bound` (dominated convergence,
  `L → ∞`, l.5211–5213) and the glue `thm1528HeatWeightedZero_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## (wz-limit): the limit `L → ∞`, generically -/

/-- **The far-cutoff limit (l.5211–5213).** For `G ≥ 0` and measurable far cutoffs
`φ_L ∈ [0, 1]` with `φ_L → 1` where `G ≠ 0`: if `∫ G φ_L ≤ Cf / L` for `L ≥ 1`, then `∫ G = 0`
(dominated convergence; if `G` is not integrable the Bochner integral is `0` anyway). -/
theorem integral_eq_zero_of_far_cutoff_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (G : α → ℝ) (hG0 : ∀ x, 0 ≤ G x) (φL : ℕ → α → ℝ) (hm : ∀ L, Measurable (φL L))
    (h01 : ∀ L x, φL L x ∈ Icc (0 : ℝ) 1)
    (h1 : ∀ x, G x ≠ 0 → Tendsto (fun L => φL L x) atTop (𝓝 1))
    (Cf : ℝ) (hb : ∀ L : ℕ, 1 ≤ L → ∫ x, G x * φL L x ∂μ ≤ Cf / L) :
    ∫ x, G x ∂μ = 0 := by
  by_cases hG : Integrable G μ
  · have hlim : Tendsto (fun L => ∫ x, G x * φL L x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |G x|)
        (fun L => hG.aestronglyMeasurable.mul (hm L).aestronglyMeasurable) hG.abs
        (fun L => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h := h01 L x
        calc |G x| * |φL L x| ≤ |G x| * 1 := by
              gcongr
              rw [abs_le]
              exact ⟨by linarith [h.1], h.2⟩
          _ = |G x| := mul_one _
      · by_cases hx : G x = 0
        · simp [hx]
        · simpa using (h1 x hx).const_mul (G x)
    have hle : ∫ x, G x ∂μ ≤ 0 :=
      le_of_tendsto_of_tendsto hlim (tendsto_const_div_atTop_nhds_zero_nat Cf)
        (eventually_atTop.2 ⟨1, hb⟩)
    exact le_antisymm hle (integral_nonneg hG0)
  · exact integral_undef hG

/-! ## (wz-kato) -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (wz-kato): the far-cutoff bound (l.5101–5210).** In the setting of
`Thm1528HeatWeightedZeroStatement` (`Δ ≥ 3`, `u` a regular heat solution from `t'` vanishing on
`ℛ_{t'}`, `z ∈ ℛ_τ`, `t' < s < τ < 0`), given a Lemma 15.27 cutoff `(C₀, r̃, η)` on the limit at
the same `Δ`: there are measurable `φ_L : 𝒳_s → [0, 1]` with `φ_L → 1` on `ℛ_s` and `Cf ≥ 0` with
`∫_{ℛ_s} u² φ_L dν_{z;s} ≤ Cf / L` for all `L ≥ 1`.

*Why true (source).* `φ_L = η ∘ w_L` on `ℛ_s` (`0` off `ℛ_s`), `w_L` the heat flow of a
`10 L⁻¹`-Lipschitz cutoff of `B(z_{t'}, 2L)`; smooth on the open set `ℛ_s`, so Borel. Claim
`Cl_int_parts_v_star` applied to `v* = v φ_L` (admissible by (wz-bd) and the support bound
`eq_supp_phi_L_P_var`) gives `∫ u² v φ_L dg_s ≤ ∫∫ u² (2∇v·∇φ_L + v(∂_𝔱 + Δ)φ_L) ≤ C L⁻¹`
with `C` independent of `L` (l.5196–5208); `v dg_s = dν_{z;s}` on `ℛ_s`; `w_L → 1` pointwise.
The Claim's `r → 0` step is where `Δ ≥ 3` and Lemma 15.27(a) enter. *No stronger than the node:*
the node gives it with `φ_L ≡ 1`, `Cf = 0`. Est. > 400 lines; split next into (wz-bd),
(wz-claim), (wz-far) (module docstring). -/
def Thm1528HeatWeightedKatoStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (t' : R.times) (u : R.flow.SpaceTime → ℝ), Thm1528RegularHeatSolution R.flow t' u →
        (∀ y : R.flow.Slice t', (⟨t', y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
          u ⟨t', y⟩ = 0) →
        ∀ (s τ : R.times) (hsτ : s < τ) (z : R.flow.Slice τ),
          (⟨τ, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → (τ : ℝ) < 0 → t' < s →
          ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
            (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
              c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
            (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
          0 < C₀ → Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η →
          ∃ Cf : ℝ, 0 ≤ Cf ∧ ∃ φL : ℕ → R.flow.Slice s → ℝ,
            (∀ L, Measurable (φL L)) ∧
            (∀ L y, φL L y ∈ Icc (0 : ℝ) 1) ∧
            (∀ y : R.flow.Slice s, (⟨s, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
              Tendsto (fun L => φL L y) atTop (𝓝 1)) ∧
            ∀ L : ℕ, 1 ≤ L →
              ∫ y, Set.indicator
                  {y : R.flow.Slice s | (⟨s, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}
                  (fun y => u ⟨s, y⟩ ^ 2) y * φL L y ∂(R.flow.kernel s τ hsτ.le z) ≤ Cf / L

/-! ## The glue -/

/-- **(d-wz) over (wz-cut) and (wz-kato).** The Lemma 15.27 cutoff is obtained once, from
(wz-cut), and passed to (wz-kato); (wz-limit) is `integral_eq_zero_of_far_cutoff_bound`. -/
theorem thm1528HeatWeightedZero_of_children {n Δ : ℕ}
    (hcut : Thm1560LimitCutoffStatement'.{u} E n Δ)
    (hK : Thm1528HeatWeightedKatoStatement.{u} E n Δ) :
    Thm1528HeatWeightedZeroStatement.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u hu hu0 s τ hsτ z hz hτ0 hts
  have : NeZero n := ⟨hn ▸ NeZero.ne (Module.finrank ℝ E)⟩
  have hI : R.times.OrdConnected := by rw [hZ.2.1]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by rw [hZ.2.1]; exact thm1560_nontrivial_Iic
  have hcompat := thm1560_compat hZ
  obtain ⟨C₀, Rad, η, hC₀, hη⟩ := hcut hn hΔ Y Z hlim φ R C hZ hI hIn hcompat
  obtain ⟨Cf, -, φL, hm, h01, h1, hb⟩ :=
    hK hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u hu hu0 s τ hsτ z hz hτ0 hts hI hIn hcompat C₀
      Rad η hC₀ hη
  refine integral_eq_zero_of_far_cutoff_bound _ _ (fun y => ?_) φL hm h01 (fun y hy => ?_) Cf hb
  · exact Set.indicator_nonneg (fun y _ => sq_nonneg _) y
  · refine h1 y ?_
    by_contra hy'
    exact hy (Set.indicator_of_notMem
      (s := {y : R.flow.Slice s | (⟨s, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}) hy' _)

end RicciFlow.Bamler.Structure
