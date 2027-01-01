/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren

/-! # The Claim of `Lem_improve_rrm_10`, split at the limit point `x∞`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, the Claim
(TeX lines 7110–7121). Units and pointing as in `CentredPastFlatLimitAdapterChildren.lean`: the
rows `CentredPastRows.limitRow` are pointed at `(pᵢ, zᵢ + 1/2)` (paper time `0`), shifted time is
paper time divided by two, and the centre `(pᵢ, zᵢ)` sits at shifted time `-1/2`.

The paper's Claim has two parts, and the split follows them:

1. `CentredLimitCentreSubconvergeStatement` (first part, lines 7111 and 7115–7119): along a
   further subsequence the centres converge within `C` to some point `x∞` of the limit;
2. `CentredLimitCentreChartStatement` (second part, lines 7112 and 7120): every within-`C` limit
   `x∞` of the centres is `c₀(q₀, -1/2)` for a regular chart `c₀` of dimension `4` whose times
   contain `(-3/2, 0)`.

`centredLimitCentreClaim_of_children` proves the frozen `CentredLimitCentreClaimStatement` from
the two children. The point `x∞` of child 1 is obtained once and passed to child 2 as data.

Neither child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, an all-`φ`/all-`Δ` hypothesis,
`CentredPastRadiusFloorStatement`, `CentredPastWindowCurvatureBoundStatement`,
`CentredPastEnlarged*` or `CentredPastCurvatureDecayStatement`. The only row curvature input is
the field `CentredPastRows.radius` (`r_Rm(pᵢ, zᵢ) ≥ 1`), as in the paper. Neither child reads
`FlatWindowConverges`.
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

/-- **Child 1 of the Claim: the centres subconverge** (Bamler III lines 7111, 7115–7119). Along
every `𝔽`-limit `(φ, R, C)` of the centred limit rows there is a further subsequence `κ` and a
point `x∞` of the limit with `(pᵢ, zᵢ) → x∞` within `C` along `φ ∘ κ` (shifted time `-1/2`).

*Why true (route).* Bamler I Proposition 9.5 (`HKCenterConstantRmBound`; Lean
`kernel_worldline_wasserstein_le`, `KernelLocation.lean`) with `r_Rm(pᵢ, zᵢ) ≥ 1`
(`CentredPastRows.radius`, two-sided, so it covers the forward slab `[zᵢ, zᵢ + 1/2]`) bounds
`d_{W₁}^{g(zᵢ)}(δ_{pᵢ}, ν_{pᵢ, zᵢ + 1/2; zᵢ})` uniformly, so `pᵢ` lies within a uniform distance
of the `H_n`-centres at time `zᵢ`; equivalently the kernel potential of the pole at `(pᵢ, zᵢ)` is
bounded (`K ≥ c > 0` on the worldline). With the pole entropy floor `-Y` this is the
`RegularScaleFloor` at `a = 1/2` with some `ρ > 0`, and the general subconvergence statement
`LimitRowRegularScaleSubconvergeStatement` (`LimitRowRegularScaleGeneral.lean`, compactness of
conjugate heat flows within `C` plus `Thm_conv_parab_nbhd`(b)) gives `κ` and `x∞`. The two
vocabularies agree verbatim (`CentredLimitPointsConverge` is `LimitRowPointsConvergeWithin`
restated); this file does not import that module, to keep `NoncollapsedRFLimit*` out of the
import closure. Size: 150–250 over the general subconvergence statement (the potential floor
from Proposition 9.5 and the kernel identification `atRegularPole_kernel_eq`); the general
statement itself is the open tree of `limitRowRegularScaleSubconverge'_of_children`.

*Refute verdict (adversarial).* Not vacuous: the binders are exactly those of the frozen Claim,
which is consumed by `centredLimit_subseq_of_children`. Quantifier order: `κ` and `x∞` are
chosen after `(φ, R, C)`, as in the paper ("after passing to a subsequence"). Junk values: the
centres are read at row time `zᵢ`, inside the regular slab `[zᵢ - δᵢ⁻¹, zᵢ + 1/2]` of the row
(`CentredPastRows.slab`), and the radius at `(pᵢ, zᵢ)` is read in the row's full domain, regular
on `[zᵢ - δᵢ⁻¹, zᵢ + 100]`. No regularity of `x∞` is claimed here. -/
def CentredLimitCentreSubconvergeStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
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
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ xinf : R.flow.SpaceTime,
      CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n))) xinf

/-- **Child 2 of the Claim: every limit of the centres is a point of a two-sided regular chart**
(Bamler III lines 7112, 7120; Bamler II `SYNConvParabNbhd`, Definition 9.30, Theorem 9.31(a)).
Along every `𝔽`-limit `(φ, R, C)` of the centred limit rows and every subsequence `κ`, every
within-`C` limit `x∞` of the centres `(pᵢ, zᵢ)` along `φ ∘ κ` is `c₀(q₀, -1/2)` for a regular
chart `c₀` of `R` of dimension `4` whose times contain `(-3/2, 0)`.

*Why true (route).* `r_Rm(pᵢ, zᵢ) ≥ 1` (two-sided) gives `|Rm| ≤ 1` on
`B_{zᵢ}(pᵢ, 1) × [zᵢ - 1, zᵢ + 1]`, i.e. shifted times `[-3/2, 1/2] ∩ (-∞, 0]` of the row.
`SYNConvParabNbhd` (Theorem 9.58) with the within-`C` convergence `(pᵢ, zᵢ) → x∞` gives
`x∞ ∈ ℛ` (Definition 9.30 and Theorem 9.31(a), as in the proved
`limitRowRegularScaleLimitSlice`) and, for `A < 1`, survival of `B(x∞, A)` on every closed
sub-window of the open window `(-3/2, 0)`. The point is that the window is open at both ends:
the limit's pole slice `0` is a point, so `IsUnscathed x∞ A 1 (1/2)` in `R` itself is false
(its `Icc` reaches the slice `0`). The chart is therefore built in the open time restriction
`R.flow.restrict` to `J = Ioo (-3/2) 0`, where `P(x∞; A, -10, 10)` is unscathed (`Icc ∩ J = J`),
by `unscathedChartRealizationK` (`ChartRealizationProof.lean`; window `Ioo ∩ J = J`), and lifted
to `R` by `RegularChart.liftTimeRestrictionOfLeftAccumulation` (`RegularChartTimeLift.lean`).
Its dimension is `4 = dim E` by `limitRowStarDim`. Size: 300–450. Next split: (i) `x∞`
regular with `B(x∞, A)` surviving on `(-3/2, 0)` (`SYNConvParabNbhd`, the row radius only);
(ii) the generic open-window chart (realization in the restriction and the lift; no rows).

*Refute verdict (adversarial).* Not vacuous: its hypotheses are the frozen Claim's binders plus
child 1's conclusion, which is satisfiable whenever the Claim's hypotheses are (child 1). It is
universal in `κ` and in the limit point `x∞`; this is true since every limit of the centres is
regular (the curvature bound holds along the whole sequence), and needed since the assembly
cannot choose `x∞`. Junk values: the chart times `(-3/2, 0)` are open, so no closed-end survival
at shifted time `-3/2` (paper `-2`, where only `T⁻ < 2` is claimed) or at the pole slice `0` is
asked; the future side up to shifted time `0` uses only the two-sided radius at the centre. The
time of `x∞` is `-1/2` by the convergence (times converge within `C`). -/
def CentredLimitCentreChartStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ xinf : R.flow.SpaceTime,
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n))) xinf →
    ∃ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
      c₀.dim = 4 ∧ Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times ∧ c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) = xinf

/-- **The Claim of `Lem_improve_rrm_10`, over its two children** (Bamler III lines 7110–7121):
child 1 gives `κ` and the limit `x∞` of the centres, child 2 realizes `x∞` as `c₀(q₀, -1/2)`. -/
theorem centredLimitCentreClaim_of_children
    (h1 : CentredLimitCentreSubconvergeStatement.{u} E)
    (h2 : CentredLimitCentreChartStatement.{u} E) :
    CentredLimitCentreClaimStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
  obtain ⟨κ, hκ, xinf, hx⟩ := h1 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
  obtain ⟨c₀, q₀, hq₀, hd, ht, heq⟩ :=
    h2 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ xinf hx
  exact ⟨κ, hκ, c₀, q₀, hq₀, hd, ht, heq ▸ hx⟩

end RicciFlow.Bamler.Structure
