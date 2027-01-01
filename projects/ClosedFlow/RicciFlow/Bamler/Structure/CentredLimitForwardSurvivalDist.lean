/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitForwardSurvivalStatement

/-! # P1: forward survival under a radius bound and a distance bound to the pole worldline

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7112–7118 (the Claim: `HKCenterConstantRmBound` and `SYNConvParabNbhd`) and 7139–7142 (survival
of `Σ⁰_∞`); Bamler II (`synthflow31-arxiv-2.tex`) `Thm_conv_parab_nbhd` = Theorem 9.58
(l.6202–6215) and its Example (l.6217–6225).

*Why a sibling.* The general 7a-5b `CentredLimitForwardSurvivalStatement`
(`CentredLimitForwardSurvivalStatement.lean`) asks forward survival of every limit of row points
`xᵢ` from the radius bound `r_Rm(xᵢ, zᵢ + 1/2 + t₀) ≥ r` alone. Theorem 9.58 allows death: in the
Example of Bamler II (l.6217–6225), neckpinching flows on `S² × S¹` with long cylindrical
regions converge, pointed beyond the singular time, to one branch of a singular flow; points
`yᵢ ∈ ℛ^i` with a uniform curvature bound on two-sided unscathed `P(yᵢ; r)` converge to
`y∞ ∈ ℛ^∞` whose `P(y∞; r)` is not unscathed (it leaves the branch), and every conjugate heat
kernel based after the pinch tends to `0` there. A radius bound along the sequence therefore does
not exclude death; no route from it alone is known (conditional, not known false).

`CentredLimitForwardSurvivalDistStatement` adds the hypothesis that the row points stay at
bounded distance `K` from the pole worldline `pᵢ` over the forward window: for every row time
`s ∈ [zᵢ + 1/2 + t₀, zᵢ + 1/2 + b]`, `d_s(xᵢ, pᵢ) ≤ K`. Time convention as in the general
sibling: shifted time `t` is row time `zᵢ + 1/2 + t` (shifted time = row time − (zᵢ + 1/2)), so
the window is shifted `[t₀, b]`. In the Example the limiting kernel vanishes on the dying region;
here the pole kernel (the conjugate heat flow of the pair `R`) has a Gaussian lower bound at
bounded distance from its `H`-centre near `pᵢ(t)` (Bamler I `HKCenterConstantRmBound`), so its
limit density stays positive along the worldline of `x`, which excludes clause (b) of
Theorem 9.58 (RF-30 l.7112–7118, 7139–7142).

## Main results

- `CentredLimitForwardSurvivalDistStatement`: the frozen P1 statement.
- `centredLimitForwardSurvivalDist_of_general`: the general sibling implies P1, so P1 asks no
  more than the general 7a-5b (it implies nothing the general sibling does not).
- `CentredLimitForwardSurvivalCentreStatement` and `centredLimitForwardSurvival_centre`: the
  centre corollary, `xᵢ = pᵢ`, `K = 0`.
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

/-- **P1: forward survival on `[t₀, b)` under a radius bound and a distance bound** (Bamler III
lines 7112–7118 and 7139–7142; Bamler II Theorem 9.58). The binders of the general 7a-5b
`CentredLimitForwardSurvivalStatement`, plus, right after the radius hypothesis, a uniform bound
`d_s(xᵢ, pᵢ) ≤ K` at every row time `s ∈ [zᵢ + 1/2 + t₀, zᵢ + 1/2 + b]` (shifted window
`[t₀, b]`). Conclusion: every regular point `x'` of `R|J`, `J = (t₀ - r², b)`, over `x`
survives in the regular part of `R|J` to every time `s ∈ [t₀, b)`.

*Why true (route).* (i) The pole kernel based at `(pᵢ, zᵢ + 1/2)` has an `H`-centre within
bounded distance of `pᵢ(t)` (Bamler I `HKCenterConstantRmBound`, from `r_Rm(pᵢ, zᵢ) ≥ 1`), so
at bounded distance `K + C` and age `≥ -s₁ > 0` it has a Gaussian lower bound; through the
smooth convergence on the unscathed neighbourhood of Theorem 9.58 the limit density `v^∞` stays
`≥ c > 0` along the worldline of `x'`. (ii) Theorem 9.58 (b): if `x'` dies before `b`, `v^∞`
tends to `0` on the slice balls of `x'` at the death time. The two contradict.

*Example (Bamler II l.6217–6225).* Without the distance bound, death is allowed: see the module
docstring. -/
def CentredLimitForwardSurvivalDistStatement (E : Type uE) [NormedAddCommGroup E]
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
    (∃ K : ℝ, ∀ n, ∀ s ∈ Icc ((z (φ (σ n))).time + 1 / 2 + t₀) ((z (φ (σ n))).time + 1 / 2 + b),
      riemannianEDistOf ((X (φ (σ n))).data.S.base.metric s) (xs n) (p (φ (σ n)))
        ≤ ENNReal.ofReal K) →
    ∀ x : R.flow.SpaceTime, CentredLimitPointsConverge C σ (fun _ => t₀) xs x →
    ∀ (hJ : Ioo (t₀ - r ^ 2) b ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart)
      (x' : (R.flow.restrict hJ).regularPart),
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
      ∀ s : ℝ, t₀ ≤ s → s < b →
        s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
          (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).survivalTimes x'

/-- **P1 asks no more than the general 7a-5b**: the general sibling implies P1 (the distance
hypothesis is dropped). -/
theorem centredLimitForwardSurvivalDist_of_general
    (hF : CentredLimitForwardSurvivalStatement.{u} E) :
    CentredLimitForwardSurvivalDistStatement.{u} E := by
  intro _ hdim r t₀ b hr htb hb A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad _ x hx
  exact hF hdim r t₀ b hr htb hb A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad x hx

/-- **The centre case of P1** (`xᵢ = pᵢ`): along every `𝔽`-limit, every subsequence `σ` and
every within-`C` limit `x` at shifted time `t₀` of the centres `pᵢ` with
`r_Rm(pᵢ, zᵢ + 1/2 + t₀) ≥ r`, every regular point of `R|J`, `J = (t₀ - r², b)`, over `x`
survives to every `s ∈ [t₀, b)`. -/
def CentredLimitForwardSurvivalCentreStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ σ : ℕ → ℕ, StrictMono σ →
    (∀ n, ENNReal.ofReal r ≤ curvatureRadius (X (φ (σ n))).data.S (p (φ (σ n)))
      ((z (φ (σ n))).time + 1 / 2 + t₀)) →
    ∀ x : R.flow.SpaceTime,
      CentredLimitPointsConverge C σ (fun _ => t₀) (fun n => p (φ (σ n))) x →
    ∀ (hJ : Ioo (t₀ - r ^ 2) b ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart)
      (x' : (R.flow.restrict hJ).regularPart),
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
      ∀ s : ℝ, t₀ ≤ s → s < b →
        s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
          (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).survivalTimes x'

/-- **The centre corollary of P1**: `xᵢ = pᵢ` and `K = 0` (`d_s(pᵢ, pᵢ) = 0`). -/
theorem centredLimitForwardSurvival_centre
    (hD : CentredLimitForwardSurvivalDistStatement.{u} E) :
    CentredLimitForwardSurvivalCentreStatement.{u} E := by
  intro _ hdim r t₀ b hr htb hb A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ hrad x hx
  refine hD hdim r t₀ b hr htb hb A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ
    (fun n => p (φ (σ n))) hrad ⟨0, fun n s _ => ?_⟩ x hx
  rw [riemannianEDistOf_self]
  exact zero_le

end RicciFlow.Bamler.Structure
