/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PrimeNoAntecedents
import RicciFlow.Bamler.Structure.Thm1560BackwardCutoffMassProof

/-! # The cutoff mass bound for `∂_𝔱 - ∇f` (Theorem 15.69), over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (TeX l.5581), proof
paragraph "Next, suppose that `Δ ≥ 3`" (TeX l.5722–5724, "again as in the proof of
Theorem 15.60"), i.e. the cutoff estimate of Claim 15.65 (TeX l.5549–5566) for the field
`∂_𝔱 - ∇f`. This file closes the frozen leaf `Thm1569BackwardCutoffMassStatement'`
(`Thm1569PrimeNoAntecedents.lean`, the `hmass′` binder of the 2.18 / 2.18(e) boxes) in
`thm1569BackwardCutoffMass'_of_children` over two named children:

* `Thm1569CutoffTransportStatement'`: the flow-line/Fubini step (TeX l.5559–5566 with `∂_𝔱`
  replaced by `∂_𝔱 - ∇f`), giving the mass bound `≤ (C/r²) ∫_{t₁}^{t₂} |support_t| dt`;
* `Thm1569PotentialSublevelPStarStatement`: `{f ≤ L} ∩ ℛ_{[t₁, t₂]} ⊂ P*(x₀; A, -Tm)`
  (TeX l.5555–5557, from `Lem_limit_HK_bound`(a) at the base point `x₀`).

The assembly is the arithmetic of `thm1560BackwardCutoffMass_of_moving`: clause (a) of
`Thm1560IsLimitCutoff` with `ε = 1/2` and `Δ ≥ 3` gives `C r^{Δ - 1/2 - 2} ≤ C √r` for
`2r ≤ r̄`, and `ν ≤ 1` for larger `r`.

## Not an adapter of the Theorem 15.60 leaf

`thm1560BackwardCutoffMass_closed` is about worldlines of `∂_𝔱` on a Ricci-flat limit
(`Thm1560RicciFlatOn`, `K` invariant along worldlines, `dg` static) with the mass set
`{K(z; ·) ≥ e^{-L}}`. Here the field is `∂_𝔱 - ∇f` on a soliton (`Ric + ∇²f = g/2τ`), the mass
set is `{f ≤ L}` (`f` the potential of `ν_{x₀}`, constant along flow lines by (15.70)), and the
flow scales `dg` by `(τ_t/τ_{t₂})^{n/2}`. None of the Theorem 15.60 children applies verbatim.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The support set of the cutoff argument for `∂_𝔱 - ∇f`**: the regular points `x` with
`t₁ ≤ 𝔱(x) ≤ t₂`, `f(x) ≤ L` and `0 < η_r(x) < 1`. -/
def thm1569CutoffSupport {I : Set ℝ} (F : MetricFlow.{u} I) (f : F.SpaceTime → ℝ)
    (t₁ t₂ : ℝ) (η : ℝ → F.regularPart → ℝ) (L : ℕ) (r : ℝ) : Set F.regularPart :=
  {x | t₁ ≤ ((x : F.SpaceTime).time : ℝ) ∧ ((x : F.SpaceTime).time : ℝ) ≤ t₂ ∧
    f (x : F.SpaceTime) ≤ L ∧ 0 < η r x ∧ η r x < 1}

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child 1: the flow-line/Fubini step for `∂_𝔱 - ∇f`** (Bamler III, proof of Claim 15.65,
TeX l.5559–5566, transplanted to `∂_𝔱 - ∇f` at TeX l.5722–5724). In the setting of
`Thm1569BackwardCutoffMassStatement'`, with `t₂ = 𝔱(γσ₁) - a|σ₁|`, `t₁ = 𝔱(γσ₂) - a|σ₂|`, there is
`C ≥ 0` such that for `0 < r < 1` the `ν_{γσ₁; t₂}`-mass of the mass set is at most
`(C / r²) ∫_{t₁}^{t₂} |{t₁ ≤ 𝔱 ≤ t₂, f ≤ L, 0 < η_r < 1} ∩ ℛ_t|_{g_t} dt`.

*Why true.* For `y` in the mass set let `γ_y` be its maximal backward flow line of
`∂_𝔱 - ∇f` (Zorn, `thm1569_exists_flowLine_Iio`); `y` does not survive until `t₁`, so `γ_y`
lives on `W` with `t* = inf W ≥ t₁` and is not continuable, so `η_r ∘ γ_y = 0` near `t*`
(`Thm1569FlowLineCutoff`) and `1 = η_r(y) ≤ ∫_{t*}^{t₂} |(∂_𝔱 - ∇f) η_r|(γ_y t) dt`. By (15.70)
`∂_𝔱 f = |∇f|²`, so `f` is constant along `γ_y` (`f(γ_y t) = f(y) ≤ L`), and
`τ(|∇f|² + R) = f - W` with `R ≥ 0` gives `|∇f|² ≤ (L - W)/|t₂|`; with (b3) the integrand is
`≤ C₀/r² + |∇f| C₀/r ≤ C₀(1 + √((L - W)/|t₂|))/r²` for `r < 1`, and it vanishes unless
`0 < η_r < 1`. On `ℛ_{t₂}`, `ν = K(γσ₁; ·) dg` (Bamler II Thm 9.12(f)) with
`K(γσ₁; ·) ≤ Kmax` there (`Lem_limit_HK_bound`(a), time gap `a|σ₁| > 0`). The maps
`y ↦ γ_y(t)` are injective (`thm1569_flowLine_eqOn`) and, since
`L_{∂_𝔱 - ∇f} dg = -(R + Δf) dg = -(n/2τ) dg`, satisfy
`dg_{t₂} = (τ_{t₂}/τ_t)^{n/2} dg_t ≤ dg_t` under them (`t ≤ t₂`). Tonelli gives the bound with
`C = Kmax C₀ (1 + √((L - W)/|t₂|))`. -/
def Thm1569CutoffTransportStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
          (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
            c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
          (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
          Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η →
          Thm1569FlowLineCutoff R.flow (thm1569Potential R.flow n x₀) η →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J, σ₂ ≤ σ₁ → ∀ (hτ : 0 < a * -σ₁)
            (hs : ((γ σ₁).time : ℝ) - a * -σ₁ ∈ R.times), ∀ L : ℕ, ∃ Cst : ℝ, 0 ≤ Cst ∧
            ∀ r : ℝ, 0 < r → r < 1 →
              thm1560NashMeasure R.flow (γ σ₁) hτ hs
                (thm1569CutoffMassSet R.flow (thm1569Potential R.flow n x₀) (γ σ₁) (a * -σ₁)
                  (((γ σ₂).time : ℝ) - a * -σ₂) hs η L r) ≤
              ENNReal.ofReal (Cst / r ^ 2) *
                ∫⁻ t in Icc (((γ σ₂).time : ℝ) - a * -σ₂) (((γ σ₁).time : ℝ) - a * -σ₁),
                  (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
                    (thm1569CutoffSupport R.flow (thm1569Potential R.flow n x₀)
                      (((γ σ₂).time : ℝ) - a * -σ₂) (((γ σ₁).time : ℝ) - a * -σ₁) η L r)

variable (E) in
/-- **Child 2: sublevel sets of the potential lie in one `P*`** (Bamler III, TeX l.5555–5557,
"By Lemmas 15.13 [`Lem_limit_HK_bound`], 15.27 ... `{f ≤ F} ⊂ P*(x_∞; A, t₂)`"). For an
`𝔽`-limit `R` of limit rows, `x₀` at time `0`, times `t₁` and `t₂ < 0` and `L`, there are
`A, Tm` with `{x ∈ ℛ : t₁ ≤ 𝔱(x) ≤ t₂, f(x) ≤ L} ⊆ P*(x₀; A, -Tm)`, `f` the potential of
`ν_{x₀}`.

*Why true.* Take `-Tm = min t₁ 0`. For such `x`, `τ = -𝔱(x) ∈ [|t₂|, Tm]` and `f(x) ≤ L` says
`K(x₀; x) ≥ (4πτ)^{-n/2} e^{-L} ≥ c > 0`. `Lem_limit_HK_bound`(a) with `x'_∞ = x₀`
(`x₀ ∈ P*(x₀; A, -Tm)` for every `A > 0`; `x ∈ ℛ ⊆ ℛ*`) gives
`K(x₀; x) ≤ C₁ τ^{-n/2} exp(-d_{W₁}(ν_{x₀;𝔱x}, δ_x)² / 10τ)`, so
`d_{W₁}(ν_{x₀;𝔱x}, δ_x) ≤ D(c, C₁, Tm)`; monotonicity of `d_{W₁}` under the backward kernels
moves this to time `-Tm`, so `x ∈ P*(x₀; D + 1, -Tm)` (the argument of
`thm1560KernelSuperlevelPStarMoving`, with the fixed base `x₀`, which need not be regular). -/
def Thm1569PotentialSublevelPStarStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ t₁ t₂ : ℝ, t₂ < 0 → ∀ L : ℝ,
        ∃ (A Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times),
          ∀ x : R.flow.regularPart, t₁ ≤ ((x : R.flow.SpaceTime).time : ℝ) →
            ((x : R.flow.SpaceTime).time : ℝ) ≤ t₂ →
            thm1569Potential R.flow n x₀ x ≤ L →
            (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase

/-! ## The assembly -/

/-- **The cutoff mass bound for `∂_𝔱 - ∇f` (`Thm1569BackwardCutoffMassStatement'`), over the
transport step and the `P*` inclusion of sublevel sets.** For `2r ≤ r̄` the support set lies in
`{Rad ≤ 2r} ∩ P*` ((b2)), whose slab volume is `≤ Cv (2r)^{Δ - 1/2}` ((a), `ε = 1/2`), so the
mass is `≤ Cst Cv 2^Δ √r` (`rpow_two_mul_div_sq_le`, `Δ ≥ 3`); otherwise use `ν ≤ 1`. -/
theorem thm1569BackwardCutoffMass'_of_children {n Δ : ℕ}
    (hT : Thm1569CutoffTransportStatement'.{u} E n Δ)
    (hP : Thm1569PotentialSublevelPStarStatement.{u} E n) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn hcompat C₀ Rad η hcd
    hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs L
  have hI0 : R.times = Iic 0 := hZ.2.1
  set t₁ : ℝ := ((γ σ₂).time : ℝ) - a * -σ₂ with ht₁
  set t₂ : ℝ := ((γ σ₁).time : ℝ) - a * -σ₁ with ht₂
  have ht₂0 : t₂ < 0 := by
    have h1 : ((γ σ₁).time : ℝ) = σ₁ := (hfl σ₁ hσ₁).1
    have h2 : σ₁ < 0 := hJs hσ₁
    rw [ht₂, h1]
    nlinarith
  obtain ⟨Cst, hCst0, hTr⟩ := hT hn hCS h3 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hI hIn
    hcompat C₀ Rad η hcd hfc J γ hJo hJc hJs hfl a ha σ₁ hσ₁ σ₂ hσ₂ hle hτ hs L
  obtain ⟨A, Tm, hbase, hPs⟩ := hP Y Z hlim φ R C hZ x₀ hx₀ t₁ t₂ ht₂0 L
  obtain ⟨rbar, Cv, hrbar, hCv, hvol⟩ := hcd.2.1 x₀ hx₀ A Tm (1 / 2) (by norm_num) hbase
  have hKC : 0 ≤ Cst * Cv := mul_nonneg hCst0 hCv
  refine ⟨max (Cst * Cv * 2 ^ (Δ : ℝ)) (1 / Real.sqrt (rbar / 2)), fun r hr hr1 => ?_⟩
  by_cases hsmall : 2 * r ≤ rbar
  · have hmain := hTr r hr hr1
    have hr'pos : 0 < Real.toNNReal (2 * r) := Real.toNNReal_pos.2 (by linarith)
    have hr'coe : ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ) = 2 * r := Real.coe_toNNReal _ (by linarith)
    obtain ⟨hv1, -⟩ := hvol (Real.toNNReal (2 * r)) hr'pos (by rw [hr'coe]; exact hsmall)
    have hsub : thm1569CutoffSupport R.flow (thm1569Potential R.flow n x₀) t₁ t₂ η L r ⊆
        {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
          Rad x ≤ ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ≥0∞) ∧
          (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} := by
      rintro x ⟨hx1, hx2, hxf, hη0, hη1⟩
      obtain ⟨hxt, hxR⟩ := (hcd.2.2 r hr).2.1 x hη0
      refine ⟨hxt, lt_of_lt_of_le (ENNReal.ofReal_pos.2 hr) hxR, ?_, hPs x hx1 hx2 hxf⟩
      change Rad x ≤ ENNReal.ofReal (2 * r)
      by_contra hc
      exact hη1.ne ((hcd.2.2 r hr).2.2.1 x hxt (not_le.1 hc).le)
    have hIcc : Icc t₁ t₂ ⊆ R.times := fun t ht => by
      rw [hI0]
      exact mem_Iic.2 (ht.2.trans ht₂0.le)
    have hr2 : 0 < r ^ 2 := by positivity
    calc thm1560NashMeasure R.flow (γ σ₁) hτ hs
          (thm1569CutoffMassSet R.flow (thm1569Potential R.flow n x₀) (γ σ₁) (a * -σ₁) t₁ hs η
            L r)
        ≤ ENNReal.ofReal (Cst / r ^ 2) *
            ∫⁻ t in Icc t₁ t₂, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              (thm1569CutoffSupport R.flow (thm1569Potential R.flow n x₀) t₁ t₂ η L r) := hmain
      _ ≤ ENNReal.ofReal (Cst / r ^ 2) *
            ∫⁻ t in R.times, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
                Rad x ≤ ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ≥0∞) ∧
                (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} :=
        mul_le_mul' le_rfl ((lintegral_mono fun t =>
          RicciFlow.Geometry.RicciFlowSpacetime.sliceVolume_mono hsub).trans
            (lintegral_mono_set hIcc))
      _ ≤ ENNReal.ofReal (Cst / r ^ 2) *
            ENNReal.ofReal (Cv * ((Real.toNNReal (2 * r) : ℝ≥0) : ℝ) ^ ((Δ : ℝ) - 1 / 2)) :=
        mul_le_mul' le_rfl hv1
      _ = ENNReal.ofReal (Cst / r ^ 2 * (Cv * (2 * r) ^ ((Δ : ℝ) - 1 / 2))) := by
        rw [hr'coe, ← ENNReal.ofReal_mul (div_nonneg hCst0 hr2.le)]
      _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc Cst / r ^ 2 * (Cv * (2 * r) ^ ((Δ : ℝ) - 1 / 2))
            = Cst * Cv * ((2 * r) ^ ((Δ : ℝ) - 1 / 2) / r ^ 2) := by ring
          _ ≤ Cst * Cv * (2 ^ (Δ : ℝ) * Real.sqrt r) :=
            mul_le_mul_of_nonneg_left (rpow_two_mul_div_sq_le hr hr1 (by exact_mod_cast h3)) hKC
          _ = Cst * Cv * 2 ^ (Δ : ℝ) * Real.sqrt r := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · replace hsmall := not_le.1 hsmall
    have hprob : IsProbabilityMeasure (thm1560NashMeasure R.flow (γ σ₁) hτ hs) :=
      (R.flow.markov _ _ _).isProbabilityMeasure _
    refine (prob_le_one (μ := thm1560NashMeasure R.flow (γ σ₁) hτ hs)).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : 0 < Real.sqrt (rbar / 2) := Real.sqrt_pos.2 (by linarith)
    have hsq : Real.sqrt (rbar / 2) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith)
    calc (1 : ℝ) = 1 / Real.sqrt (rbar / 2) * Real.sqrt (rbar / 2) :=
          (one_div_mul_cancel hq.ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) hsq hq.le
          ((by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (rbar / 2)).trans (le_max_right _ _))

end RicciFlow.Bamler.Structure
