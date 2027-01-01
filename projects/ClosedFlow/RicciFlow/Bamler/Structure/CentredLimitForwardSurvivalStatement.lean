/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitHalfRadiusChartChildren

/-! # Children 7a-5a and 7a-5b at a general radius, base time and upper end

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142;
Bamler II (`synthflow31-arxiv-2.tex`) `SYNConvParabNbhd` = Theorem 9.58 and `SYNChangeBaseConv` =
Theorem 6.40.

The half-radius children of `CentredLimitHalfRadiusChartChildren.lean` are stated at radius `1/2`,
base time `-1/2` and window `J = (-3/4, -1/4)`. Here they are stated for a radius `r > 0`, a base
time `t₀` and an upper end `b` with `t₀ < b ≤ t₀ + r²`, on the window `J = (t₀ - r², b)`.

*Time units.* The `i`-th limit row is the source `X i` translated so that its pole time
`zᵢ + 1/2` is `0` (`CentredPastRows.limitRow`, `LimitRow.slabFlow`): shifted time `t` is row time
`zᵢ + 1/2 + t`. The row points `xᵢ` sit at shifted time `t₀`
(`CentredLimitPointsConverge C σ (fun _ => t₀) xs x`), so the radius bound is read at row time
`zᵢ + 1/2 + t₀`; at `t₀ = -1/2` this is the row time `zᵢ` of the half-radius statements.
`R.times = Iic 0` and `hJ` force `b ≤ 0`; the survival asked is at times `< b`, never at the pole.

1. `CentredLimitForwardSurvivalStatement` (general 7a-5b): every regular point of `R|J` over `x`
   survives in the regular part of `R|J` to every `s ∈ [t₀, b)`.
2. `CentredLimitSmoothNbhdStatement` (general 7a-5a): `x` is a regular point `x'` of `R|J`, and for
   every `r' ∈ (0, r)` some `T' ∈ (0, r'²]` with `t₀ + T' ≤ b` has `P°(x'; r', -r'², T')`
   unscathed in `R|J`, and `x'` dies at `t₀ + T'` if `T' < r'²` and `t₀ + T' < b`.
   (Route: Theorem 9.58 in `R` at radius `r'` gives `T''`; take `T' = min(T'', b - t₀)`.)

Both instance lemmas to the half-radius statements are proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The window `(t₀ - r², b)`, `r > 0`, `t₀ < b`, is nonempty with two points. -/
theorem forwardWindow_lt {r t₀ b : ℝ} (hr : 0 < r) (htb : t₀ < b) : t₀ - r ^ 2 < b :=
  (sub_lt_self t₀ (pow_pos hr 2)).trans htb

/-- **General 7a-5b: forward survival of the limit point on `[t₀, b)`** (Bamler III line 7142;
Bamler II Theorems 6.40, 6.45, 6.49, 9.58). Along every `𝔽`-limit of the centred limit rows,
every subsequence `σ`, and every within-`C` limit `x` at shifted time `t₀` of row points `xᵢ`
with `r_Rm(xᵢ, zᵢ + 1/2 + t₀) ≥ r`: every regular point `x'` of `R|J`, `J = (t₀ - r², b)`,
over `x` survives in the regular part of `R|J` to every time `s ∈ [t₀, b)`.

*Why true (route).* `|Rm| ≤ r⁻²` on the forward box of `xᵢ`, so the worldline points
`xᵢ(t₀ + s')`, `s' < b - t₀ ≤ r²`, have conjugate heat kernels at bounded `W₁`-distance from
those of `xᵢ`; by Theorems 6.45/6.49 they subconverge within `C`, and by Theorem 6.40 and the
smooth convergence on `ℛ` the limits are the worldline of `x` in `ℛ`. The radius bound along the
whole sequence is what excludes the death alternative of Theorem 9.58. -/
def CentredLimitForwardSurvivalStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (r t₀ b : ℝ) (hr : 0 < r) (htb : t₀ < b), b ≤ t₀ + r ^ 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ xs : ∀ n, (X (φ (σ n))).data.M,
    (∀ n, ENNReal.ofReal r ≤
      curvatureRadius (X (φ (σ n))).data.S (xs n) ((z (φ (σ n))).time + 1 / 2 + t₀)) →
    ∀ x : R.flow.SpaceTime, CentredLimitPointsConverge C σ (fun _ => t₀) xs x →
    ∀ (hJ : Ioo (t₀ - r ^ 2) b ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart)
      (x' : (R.flow.restrict hJ).regularPart),
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
      ∀ s : ℝ, t₀ ≤ s → s < b →
        s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
          (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).survivalTimes x'

/-- **General 7a-5a: Theorem 9.58 at every radius `r' < r`, in `R|J`, `J = (t₀ - r², b)`**
(Bamler III line 7142; Bamler II `SYNConvParabNbhd`, Theorem 9.58). Hypotheses as in
`CentredLimitForwardSurvivalStatement`. The limit `x` is a regular point `x'` of `R|J`, and for
every `r' ∈ (0, r)` some `T' ∈ (0, r'²]` with `t₀ + T' ≤ b` has `P°(x'; r', -r'², T')` unscathed
in `R|J`; if `T' < r'²` and `t₀ + T' < b`, then `x'` does not survive to `t(x') + T'`.

*Why true (route).* As `centredLimitHalfRadiusSmoothNbhd`, with the window family of the `xᵢ` on
a window `(t₀ - c, 0)` of the tail, `c > r²`: Theorem 9.58 at radius `r'` gives `T'' ∈ (0, r'²]`
in `R` with death at `t₀ + T''` when `T'' < r'²` (there is a later time since `t₀ + T'' < b ≤ 0`
in the case used); `T' = min(T'', b - t₀)` and the transfers to `R|J`. -/
def CentredLimitSmoothNbhdStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (r t₀ b : ℝ) (hr : 0 < r) (htb : t₀ < b), b ≤ t₀ + r ^ 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ xs : ∀ n, (X (φ (σ n))).data.M,
    (∀ n, ENNReal.ofReal r ≤
      curvatureRadius (X (φ (σ n))).data.S (xs n) ((z (φ (σ n))).time + 1 / 2 + t₀)) →
    ∀ x : R.flow.SpaceTime, CentredLimitPointsConverge C σ (fun _ => t₀) xs x →
    ∀ (hJ : Ioo (t₀ - r ^ 2) b ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart),
    ∃ x' : (R.flow.restrict hJ).regularPart,
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x ∧
      ∀ r' : ℝ, 0 < r' → r' < r → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧ t₀ + T' ≤ b ∧
        ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
          (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).IsOpenUnscathed
            x' r' (r' ^ 2) T' ∧
        (T' < r' ^ 2 → t₀ + T' < b →
          ((((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
            ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
              (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).survivalTimes x')

/-! ## The half-radius instances -/

/-- **The half-radius forward survival (7a-5b) from the general one** (`r = 1/2`, `t₀ = -1/2`,
`b = -1/4`). The lower end `-1/2 - (1/2)²` is moved to `-3/4` by substituting a variable. -/
theorem centredLimitHalfRadiusForwardSurvival_of_general
    (hF : CentredLimitForwardSurvivalStatement.{u} E) :
    CentredLimitHalfRadiusForwardSurvivalStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad x hx
  have hrad' : ∀ n, ENNReal.ofReal (1 / 2) ≤ curvatureRadius (X (φ (σ n))).data.S (xs n)
      ((z (φ (σ n))).time + 1 / 2 + -1 / 2) := by
    intro n
    have e1 : (z (φ (σ n))).time + 1 / 2 + -1 / 2 = (z (φ (σ n))).time := by ring
    rw [e1]
    exact hrad n
  have key : ∀ a : ℝ, ∀ ha : a = -1 / 2 - (1 / 2) ^ 2,
      ∀ (hJ : Ioo a (-1 / 4) ⊆ R.times)
        (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
          c.toRegularPartChart.Compatible d.toRegularPartChart)
        (x' : (R.flow.restrict hJ).regularPart),
        (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
        ∀ s : ℝ, -1 / 2 ≤ s → s < -1 / 4 →
          s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (show a < -1 / 4 by rw [ha]; norm_num)) hcompat).survivalTimes
              x' := by
    intro a ha
    subst ha
    exact hF hdim (1 / 2) (-1 / 2) (-1 / 4) (by norm_num) (by norm_num) (by norm_num) A X e y w
      T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad' x hx
  exact key (-3 / 4) (by norm_num)

/-- **The half-radius smooth neighbourhood (7a-5a) from the general one** (`r = 1/2`,
`t₀ = -1/2`, `b = -1/4`): for `r' < 1/2`, `T' ≤ r'² < 1/4` gives `t₀ + T' < b`. -/
theorem centredLimitHalfRadiusSmoothNbhd_of_general
    (hS : CentredLimitSmoothNbhdStatement.{u} E) :
    CentredLimitHalfRadiusSmoothNbhdStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad x hx
  have hrad' : ∀ n, ENNReal.ofReal (1 / 2) ≤ curvatureRadius (X (φ (σ n))).data.S (xs n)
      ((z (φ (σ n))).time + 1 / 2 + -1 / 2) := by
    intro n
    have e1 : (z (φ (σ n))).time + 1 / 2 + -1 / 2 = (z (φ (σ n))).time := by ring
    rw [e1]
    exact hrad n
  have key : ∀ a : ℝ, ∀ ha : a = -1 / 2 - (1 / 2) ^ 2,
      ∀ (hJ : Ioo a (-1 / 4) ⊆ R.times)
        (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
          c.toRegularPartChart.Compatible d.toRegularPartChart),
      ∃ x' : (R.flow.restrict hJ).regularPart,
        (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x ∧
        ∀ r' : ℝ, 0 < r' → r' < 1 / 2 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧
          ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (show a < -1 / 4 by rw [ha]; norm_num)) hcompat).IsOpenUnscathed
              x' r' (r' ^ 2) T' ∧
          (T' < r' ^ 2 → ((((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
            ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
              (Ioo_nontrivial_of_lt (show a < -1 / 4 by rw [ha]; norm_num)) hcompat).survivalTimes
                x') := by
    intro a ha hJ hcompat
    subst ha
    obtain ⟨x', hx', hT⟩ := hS hdim (1 / 2) (-1 / 2) (-1 / 4) (by norm_num) (by norm_num)
      (by norm_num) A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad' x hx hJ hcompat
    refine ⟨x', hx', fun r' hr' hr'2 => ?_⟩
    obtain ⟨T', hT', hTr, -, hU, hd⟩ := hT r' hr' hr'2
    have hr2 : r' ^ 2 < 1 / 4 := by nlinarith
    exact ⟨T', hT', hTr, hU, fun hlt => hd hlt (by linarith)⟩
  exact key (-3 / 4) (by norm_num)

end RicciFlow.Bamler.Structure
