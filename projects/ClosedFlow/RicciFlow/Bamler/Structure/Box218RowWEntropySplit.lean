/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218LimitPerelmanDefectSplit

/-! # Box 2.18, child (A1-row-W): Perelman's identities on a row, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_NN_basic_properties` (l.1851–1873;
Bamler I, arXiv:2008.07093, `HK08-arxiv-3.tex` l.987), identities (`eq_NN_basic_2`) and
(`eq_ddt_2_NN`), here for the conjugate heat flow `μᵢ` of a compact smooth row instead of a
pointed kernel.

`Box218RowWEntropyStatement` (`Box218LimitPerelmanDefectSplit.lean:116`, frozen) is closed here
(`box218RowWEntropy_of_children`) with the witness `W = 𝒲ᵢ` (`box218RowPerelmanW`, Perelman's
entropy of `μᵢ`) over three children:

* (W-1) `Box218RowNashScaleDerivStatement`: `d/dτ (τ𝒩ᵢ(τ)) = 𝒲ᵢ(τ)` for `τ ∈ (0, T_i)`
  (`eq_NN_basic_2`).
* (W-2a) `Box218RowDefectRateFiniteStatement`: the weighted defect rate
  `2τ ∫ |Ric + ∇²fᵢ - g/(2τ)|² dμ_{i,-τ}` is finite.
* (W-2b) `Box218RowPerelmanWDerivStatement`: `d/dτ 𝒲ᵢ(τ) = -2τ ∫ |Ric + ∇²fᵢ - g/(2τ)|² dμ_{i,-τ}`
  (Perelman's monotonicity; with (W-1) this is (`eq_ddt_2_NN`)).

The real-analysis part (W-3) is proved: a function whose derivative is `-R(-τ)` with `R ≥ 0`
finite is nonincreasing (`box218_antitoneOn_of_hasDerivAt_neg_rate`), and the lintegral of `R`
over `(-c, -b)` is `W(b) - W(c)` (`box218_setLIntegral_rate_eq_sub`, fundamental theorem of
calculus for a nonnegative derivative, which is automatically integrable).

*Model checked.* Static flat torus of volume `V`, `μ` uniform: `fᵢ = log V - (n/2) log(4πτ)`,
`𝒩ᵢ = fᵢ - n/2`, `(τ𝒩ᵢ)' = fᵢ - n = 𝒲ᵢ` (W-1); defect `|g/(2τ)|² = n/(4τ²)`, rate `n/(2τ)`,
finite (W-2a), and `𝒲ᵢ' = -n/(2τ)` (W-2b).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## The row objects -/

section Row

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

open scoped Classical in
/-- **The weighted defect rate of row `i` at time `t`**: `2|t| ∫ |Ric + ∇²fᵢ - g/(2|t|)|² dμ_{i,t}`,
the integrand of `box218RowDefectWindow`. Junk value `0` unless `t ∈ (-T_i, 0)`. -/
def box218RowDefectRate (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) (t : ℝ) : ℝ≥0∞ :=
  if ht : t ∈ limitTimes (L.toSmoothSeq.T i) then
    ∫⁻ p : (L.toSmoothSeq.rowFlow i).Slice ⟨t, ht⟩,
        ENNReal.ofReal (2 * |t|) * box218RowSolitonDefect L i t p
      ∂((L.toSmoothSeq.μ i).probability ⟨t, ht⟩ : Measure _)
  else 0

/-- The row window is the lintegral of the rate over `(-c, -b)`. -/
theorem box218RowDefectWindow_eq_setLIntegral_rate (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (b c : ℝ) :
    box218RowDefectWindow L i b c = ∫⁻ t in Ioo (-c) (-b), box218RowDefectRate L i t :=
  rfl

open scoped Classical in
/-- **Perelman's entropy `𝒲ᵢ(τ) = 𝒲[g_{i,-τ}, fᵢ(·, -τ), τ]` of `μᵢ`**:
`∫ (τ(|∇fᵢ|² + R) + fᵢ - n) dμ_{i,-τ}`, with the potential `fᵢ` of `box218RowPotential`
(`dμ_{i,-τ} = (4πτ)^{-n/2} e^{-fᵢ} dg_{i,-τ}`). Junk value `0` unless `τ ∈ (0, T_i)`. -/
def box218RowPerelmanW (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) (τ : ℝ) : ℝ :=
  if h : 0 < τ ∧ -τ ∈ limitTimes (L.toSmoothSeq.T i) then
    ∫ z : (L.toSmoothSeq.rowFlow i).Slice ⟨-τ, h.2⟩,
      (τ * (normGradSqFun (L.g i (-τ)) (box218RowPotential L i (-τ)) z +
          metricScalarAt (L.g i (-τ)) z) + box218RowPotential L i (-τ) z - (n : ℝ))
      ∂((L.toSmoothSeq.μ i).probability ⟨-τ, h.2⟩ : Measure _)
  else 0

end Row

/-! ## Children -/

/-- **Child (W-1): `(τ𝒩ᵢ)' = 𝒲ᵢ` on a row.** For `0 < τ < T_i`, `σ ↦ σ𝒩ᵢ(σ)` has derivative
`𝒲ᵢ(τ)` at `τ`.
*Source:* Bamler III `Prop_NN_basic_properties` (l.1851–1873), (`eq_NN_basic_2`); Bamler I
Proposition 5.2 (arXiv:2008.07093, `HK08-arxiv-3.tex` l.987). Stated there for the pointed kernel;
the computation uses only that `u = (4πτ)^{-n/2} e^{-fᵢ}` is a smooth positive solution of the
conjugate heat equation on the compact row, which holds for the density
`vᵢ(z, t) = ∫ K_i(y, t/2; z, t) dμ_{i,t/2}(y)` of `μ_{i,t}`.
*Why true:* `d/dτ ∫ fᵢ dμ_{i,-τ} = ∫ (R + |∇fᵢ|²) dμ_{i,-τ} - n/(2τ)` (integrate by parts on the
closed manifold), so `(τ𝒩ᵢ)' = 𝒩ᵢ + τ(∫ (R + |∇fᵢ|²) dμ - n/(2τ)) = 𝒲ᵢ`.
*Existing material:* the pointed version
`RicciFlow.Bamler.Entropy.pointedNashBasicProperties_on_interval` (`first`);
`densityWEntropy` (`DensityFunctionals.lean:46`) is the density form of `𝒲ᵢ`.
*Model:* flat torus, uniform `μ`: `(τ(fᵢ - n/2))' = fᵢ - n = 𝒲ᵢ`. *Size:* 200–300 lines. -/
def Box218RowNashScaleDerivStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (τ : ℝ), 0 < τ → ENNReal.ofReal τ < L.toSmoothSeq.T i →
      HasDerivAt (fun σ => σ * L.toSmoothSeq.rowNash i σ) (box218RowPerelmanW L i τ) τ

/-- **Child (W-2a): the defect rate is finite.** For `0 < τ < T_i`,
`2τ ∫ |Ric + ∇²fᵢ - g/(2τ)|² dμ_{i,-τ} < ∞`.
*Why true:* on the compact row the density `vᵢ(·, -τ)` is smooth and positive, so `fᵢ` is smooth
and the squared defect is a continuous function on a compact manifold; `μ_{i,-τ}` is a
probability measure.
*Model:* flat torus: `n/(2τ)`. *Size:* 60–120 lines. -/
def Box218RowDefectRateFiniteStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (τ : ℝ), 0 < τ → ENNReal.ofReal τ < L.toSmoothSeq.T i →
      box218RowDefectRate L i (-τ) ≠ ⊤

/-- **Child (W-2b): Perelman's monotonicity on a row.** For `0 < τ < T_i`, `𝒲ᵢ` has derivative
`-2τ ∫ |Ric + ∇²fᵢ - g/(2τ)|² dμ_{i,-τ}` at `τ`.
*Source:* Perelman, arXiv:math/0211159, §3.1 (for a positive solution of the conjugate heat
equation on a closed manifold); Bamler III (`eq_ddt_2_NN`) (l.1864–1866) combined with
(`eq_NN_basic_2`).
*Why true:* the standard computation
`d𝒲/dτ = -2τ ∫ |Ric + ∇²f - g/(2τ)|² u dg` for `u = (4πτ)^{-n/2} e^{-f}` solving
`□* u = 0`, with `τ = -t`; the integration by parts is on the closed row.
*Existing material:* the pointed version `pointedNashBasicProperties_on_interval` (`second`);
`RicciFlow.Analysis.Entropy.actual_conjugate_perelman_source_nonpos` (arbitrary positive
conjugate densities).
*Model:* flat torus: `𝒲ᵢ = log V - (n/2) log(4πτ) - n`, `𝒲ᵢ' = -n/(2τ) = -rate`.
*Size:* 250–400 lines (split next: the pointwise evolution identity; the integration by parts;
reading the Hilbert–Schmidt defect as the frame supremum). -/
def Box218RowPerelmanWDerivStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (τ : ℝ), 0 < τ → ENNReal.ofReal τ < L.toSmoothSeq.T i →
      HasDerivAt (box218RowPerelmanW L i) (-(box218RowDefectRate L i (-τ)).toReal) τ

/-! ## (W-3): the real-analysis part -/

/-- A function whose derivative on `[a, d]` is `-R(-τ)`, `R ≥ 0`, is nonincreasing there. -/
theorem box218_antitoneOn_of_hasDerivAt_neg_rate {W : ℝ → ℝ} {R : ℝ → ℝ≥0∞} {a d : ℝ}
    (hW : ∀ τ ∈ Icc a d, HasDerivAt W (-(R (-τ)).toReal) τ) : AntitoneOn W (Icc a d) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a d)
    (fun τ hτ => (hW τ hτ).continuousAt.continuousWithinAt)
    (f' := fun τ => -(R (-τ)).toReal) ?_ ?_
  · intro τ hτ
    rw [interior_Icc] at hτ
    exact (hW τ (Ioo_subset_Icc_self hτ)).hasDerivWithinAt
  · intro τ _
    exact neg_nonpos.mpr ENNReal.toReal_nonneg

/-- **FTC for a nonnegative rate.** If `W' = -R(-τ)` on `[b, c]` with `R(-τ)` finite, then
`∫⁻_{(-c, -b)} R = W(b) - W(c)` (the rate is automatically integrable). -/
theorem box218_setLIntegral_rate_eq_sub {W : ℝ → ℝ} {R : ℝ → ℝ≥0∞} {b c : ℝ} (hbc : b < c)
    (hfin : ∀ τ ∈ Icc b c, R (-τ) ≠ ⊤)
    (hW : ∀ τ ∈ Icc b c, HasDerivAt W (-(R (-τ)).toReal) τ) :
    ∫⁻ t in Ioo (-c) (-b), R t = ENNReal.ofReal (W b - W c) := by
  have hbc' : -c ≤ -b := by linarith
  have hmem : ∀ t ∈ Icc (-c) (-b), -t ∈ Icc b c := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hG : ∀ t ∈ Icc (-c) (-b), HasDerivAt (fun x => W (-x)) (R t).toReal t := by
    intro t ht
    have h := (hW (-t) (hmem t ht)).comp t (hasDerivAt_neg t)
    simpa only [Function.comp_def, neg_neg, mul_neg, mul_one] using h
  have hcont : ContinuousOn (fun x => W (-x)) (Icc (-c) (-b)) := fun t ht =>
    (hG t ht).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun t => (R t).toReal) (Ioc (-c) (-b)) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont
      (fun t ht => hG t (Ioo_subset_Icc_self ht)) fun _ _ => ENNReal.toReal_nonneg
  have hftc : ∫ t in (-c)..(-b), (R t).toReal = W (-(-b)) - W (-(-c)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hG t (by rwa [uIcc_of_le hbc'] at ht))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbc').2 hint)
  rw [intervalIntegral.integral_of_le hbc', neg_neg, neg_neg] at hftc
  calc ∫⁻ t in Ioo (-c) (-b), R t
      = ∫⁻ t in Ioo (-c) (-b), ENNReal.ofReal (R t).toReal := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have h := hfin (-t) (hmem t (Ioo_subset_Icc_self ht))
        rw [neg_neg] at h
        exact (ENNReal.ofReal_toReal h).symm
    _ = ∫⁻ t in Ioc (-c) (-b), ENNReal.ofReal (R t).toReal := setLIntegral_congr Ioo_ae_eq_Ioc
    _ = ENNReal.ofReal (∫ t in Ioc (-c) (-b), (R t).toReal) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun _ => ENNReal.toReal_nonneg)).symm
    _ = ENNReal.ofReal (W b - W c) := by rw [hftc]

/-! ## The glue -/

/-- **(A1-row-W) over (W-1), (W-2a), (W-2b)**, with the witness `W = 𝒲ᵢ`. -/
theorem box218RowWEntropy_of_children (h1 : Box218RowNashScaleDerivStatement)
    (h2a : Box218RowDefectRateFiniteStatement) (h2b : Box218RowPerelmanWDerivStatement) :
    Box218RowWEntropyStatement := by
  intro n _ Y₀ τ₀ Tinf L i a d ha had hd
  have hτ : ∀ τ ∈ Icc a d, 0 < τ ∧ ENNReal.ofReal τ < L.toSmoothSeq.T i := fun τ hτ =>
    ⟨ha.trans_le hτ.1, (ENNReal.ofReal_le_ofReal hτ.2).trans_lt hd⟩
  have hW : ∀ τ ∈ Icc a d, HasDerivAt (box218RowPerelmanW L i)
      (-(box218RowDefectRate L i (-τ)).toReal) τ := fun τ hτ' =>
    h2b L i τ (hτ τ hτ').1 (hτ τ hτ').2
  refine ⟨box218RowPerelmanW L i, fun τ hτ' => h1 L i τ (hτ τ hτ').1 (hτ τ hτ').2,
    box218_antitoneOn_of_hasDerivAt_neg_rate hW, fun b c hab hbc hcd => ?_⟩
  have hsub : ∀ τ ∈ Icc b c, τ ∈ Icc a d := fun τ hτ' => ⟨hab.trans hτ'.1, hτ'.2.trans hcd⟩
  rw [box218RowDefectWindow_eq_setLIntegral_rate]
  exact box218_setLIntegral_rate_eq_sub hbc
    (fun τ hτ' => h2a L i τ (hτ τ (hsub τ hτ')).1 (hτ τ (hsub τ hτ')).2)
    fun τ hτ' => hW τ (hsub τ hτ')

end RicciFlow.Bamler.Structure
