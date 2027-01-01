/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAlmostConeSliceChildren

/-! # The time-averaged almost-radial estimates along limit rows (proved)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`
(lines 4010–4032), as used in the Claim `eq_tdrrm_q_bound` of `Thm_limit_from_almost_cone`
(lines 5803–5836).

`LimitRowAlmostRadialAveragedStatement E k` is the almost-radial input of the Claim in
time-averaged form only (no slicewise clause): along limit rows with tolerances `εᵢ → 0`,
`(k, εᵢ, 1)`-splitting maps and `(δᵢ, 1)`-static and selfsimilar poles, `δᵢ → 0`, for every
`ε > 0`, eventually, on the band `[T - ε⁻¹, T - ε]` (which contains `[T - 2, T - 1]` for
`ε ≤ 1/2`), the radial function `q = 4τ(f - W) - Σ yⱼ²` at `r = 1` satisfies

* (Hq) `∫∫ |∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)|² dν dt ≤ ε`,
* (Pq) `Σⱼ ∫∫ |⟨∇q, ∇yⱼ⟩| dν dt ≤ ε`,
* (Eq) `∫∫ ||∇q|² - 4q| dν dt ≤ ε`,
* (Gram) `∫∫ |⟨∇yⱼ, ∇yⱼ'⟩ - δ_{jj'}| dν dt ≤ ε` for all `j, j'`,

with the time integrands integrable on the band. It is **proved** here
(`limitRowAlmostRadialAveraged`) from `IsStrongSplittingMap.almostRadial_homogeneous_estimates`
at `max εᵢ δᵢ`, weight exponent `α = 0`, and the Gram field of the splitting map at `ε`
(`IsStrongSplittingMap.mono`). So it cannot be refuted: it is a theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

namespace LimitRow

variable {Y : ℝ}

/-- The almost-radial function `q = 4τ(f - W) - Σ yⱼ²` of a limit row at scale one. -/
def arq (Z : LimitRow.{u} E Y) {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ) : ℝ → Z.M → ℝ :=
  almostRadialPotential Z.S.base.metric Z.K Z.T 1 Z.p y

/-- The conjugate Hessian defect `∫ |∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)|² dν_t` (clause `Hq`). -/
def arHq (Z : LimitRow.{u} E Y) {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ) (t : ℝ) : ℝ :=
  ∫ x, normSq0S (Z.S.base.metric t) x 2
    (hessTensorAt (Z.S.base.metric t) (Z.arq y t) x - (2 : ℝ) •
      (metricTensor0S (Z.S.base.metric t) x - ∑ i : Fin k,
        (differential1FormFun (I := 𝓘(ℝ, E)) (y i t) x).product
          (differential1FormFun (I := 𝓘(ℝ, E)) (y i t) x)))
    ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t

/-- The conjugate pairing `∫ |⟨∇q, ∇yⱼ⟩| dν_t` (clause `Pq`). -/
def arPq (Z : LimitRow.{u} E Y) {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ) (j : Fin k) (t : ℝ) : ℝ :=
  ∫ x, |(Z.S.base.metric t).inner x (gradientFun (Z.S.base.metric t) (Z.arq y t) x)
    (gradientFun (Z.S.base.metric t) (y j t) x)|
    ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t

/-- The conjugate gradient defect `∫ ||∇q|² - 4q| dν_t` (clause `Eq`). -/
def arEq (Z : LimitRow.{u} E Y) {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ) (t : ℝ) : ℝ :=
  ∫ x, |normGradSqFun (Z.S.base.metric t) (Z.arq y t) x - 4 * Z.arq y t x|
    ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t

end LimitRow

variable (E) in
/-- **The almost-radial Proposition in time-averaged form along limit rows** (Bamler III,
`Prop_construction_almost_radial`, lines 4010–4032, at `r = 1`; see the module docstring).
Proved: `limitRowAlmostRadialAveraged`. -/
def LimitRowAlmostRadialAveragedStatement (k : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (X : ℕ → LimitRow.{u} E Y)
    (y : ∀ i, Fin k → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      IntegrableOn ((X i).arHq (y i))
          (uIcc (splittingStart (X i).T ε 1) (splittingEnd (X i).T ε 1)) ∧
        (∀ j, IntegrableOn ((X i).arPq (y i) j)
          (uIcc (splittingStart (X i).T ε 1) (splittingEnd (X i).T ε 1))) ∧
        IntegrableOn ((X i).arEq (y i))
          (uIcc (splittingStart (X i).T ε 1) (splittingEnd (X i).T ε 1)) ∧
        (∫ t in (splittingStart (X i).T ε 1)..(splittingEnd (X i).T ε 1),
          (X i).arHq (y i) t) ≤ ε ∧
        (∑ j, ∫ t in (splittingStart (X i).T ε 1)..(splittingEnd (X i).T ε 1),
          (X i).arPq (y i) j t) ≤ ε ∧
        (∫ t in (splittingStart (X i).T ε 1)..(splittingEnd (X i).T ε 1),
          (X i).arEq (y i) t) ≤ ε ∧
        ∀ j j', splittingGramError (X i).S.base.metric (X i).K (X i).T ε 1 (X i).p (y i) j j' ≤
          ENNReal.ofReal ε

/-- **The time-averaged almost-radial estimates along limit rows, proved.** -/
theorem limitRowAlmostRadialAveraged (k : ℕ) :
    LimitRowAlmostRadialAveragedStatement.{u} E k := by
  intro _ Y X y δ hlim hδ hy hstat hself ε hε
  have hthr := (almostRadialThreshold_spec (Module.finrank ℝ E) Y hε).1
  have hmax : Tendsto (fun i => max (X i).tolerance (δ i)) atTop (𝓝 0) := by
    simpa using hlim.max hδ
  filter_upwards [hstat, hself, hmax.eventually (ge_mem_nhds hthr),
    hmax.eventually (gt_mem_nhds one_pos), hlim.eventually (ge_mem_nhds hε)]
    with i hst hss hsm hlt hle
  have htol := (X i).tolerance_mem
  have hy' := (hy i).mono htol.1 (le_max_left (X i).tolerance (δ i))
  have hst' := hst.mono (le_max_right (X i).tolerance (δ i)) hlt
  have hss' := hss.mono (le_max_right (X i).tolerance (δ i)) hlt
  have ha : splittingStart (X i).T (X i).tolerance 1 ≤
      splittingStart (X i).T (max (X i).tolerance (δ i)) 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ htol.1 (le_max_left _ _)) (sq_nonneg 1)) (X i).T
  have hanchor : -Y ≤
      pointedNashEntropy (X i).S.base.metric (X i).K ((X i).T - 1 ^ 2) (X i).T (X i).p := by
    simpa using (X i).entropy
  have hR := hy'.almostRadial_homogeneous_estimates hss' hst' (X i).isSolutionOn
    (X i).heatKernel (X i).locallySmooth ha le_rfl (X i).regularSlab hε hsm (α := 0)
    ⟨le_rfl, by positivity⟩ hanchor
  dsimp only at hR
  obtain ⟨-, hHi, hPi, hEi, -, hHb, hPb, hEb, -, -⟩ := hR
  simp only [zero_mul, Real.exp_zero, mul_one, one_mul, inv_one, one_pow] at hHi hHb hPi hPb hEi hEb
  have hgram := ((hy i).mono htol.1 hle).gram
  exact ⟨hHi, hPi, hEi, hHb, hPb, hEb, hgram⟩

end RicciFlow.Bamler.Structure
