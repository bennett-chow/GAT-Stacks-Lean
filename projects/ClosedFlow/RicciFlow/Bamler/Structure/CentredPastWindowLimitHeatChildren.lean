/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastWindowLocalLimitProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartFormula

/-! # Children of (H): the window limit solves the heat equation of the chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (iii),
`eq_y_infty_identities` ("`∂_t y∞ = Δ y∞`"), lines 7127–7131; Bamler II, arXiv:2008.09298v2,
Theorem 9.31. The frozen (H) `CentredPastWindowLimitHeatStatement`
(`CentredPastWindowTiedLimitChildren.lean`) is closed in `CentredPastWindowLimitHeatProof.lean`
by `centredPastWindowLimitHeat_of_children` over the two children frozen here:

* (H1) `CentredPastWindowChartReadLimitStatement`: for glued maps `Dg` of Theorem 9.31 on a
  window `(a, 0)`, the moving-chart reads `uᵢ(Tᵢ + s, Dg.map i (c(ch⁻¹ x₁, s)))` of the centred
  coordinates converge, along a subsequence of `κ`, in `C^∞` on the compacta of
  `ch.target × (a', b')` to `Ψ(ch⁻¹ x₁, s)`: the given `Ψ` is pinned by the ties;
* (H2) `LimitRowChartCoeffTendstoStatement` (**generic**, over `LimitRow` families): the
  coefficients `A = G⁻¹` (`ccpA`) and `b = -G^{ab}Γ^k_{ab} + G^{km}τ_m` (`ccpB`) of the moving
  chart converge at every point of `ch.target × (a', b')` to `G∞⁻¹` and
  `-G∞^{ab} Γ∞^k_{ab}` of the limit chart metric (`regularChartMetricJet`,
  `regularChartDrift`): the time-vector drift `τ` tends to `0`.

The rest of (H) (the passage of the drift equation to the limit, the slice restriction of the
jets and the chart Laplacian through `sliceChartLaplacianFormula`) is proved in the closer file.

No statement here takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash
transfer, `prop161_frontier`, `NoncollapsedRFLimit*`, `Box210NullEvery`, fixed-time nullity,
`hBoot`, `CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*`, `CurvatureDecay`, or
`Thm1550Compactness/TimeInvariant/Product`, and no all-`φ` or all-`Δ` hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The limit chart coefficients -/

section LimitCoefficients

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The coordinate jet of the limit chart metric `g'_s` in the chart `ch` at `x = (x₁, s)`:
`G∞_ab = g'_s(dch⁻¹ e_a, dch⁻¹ e_b)(ch⁻¹ x₁)` and its first derivatives (the function part
is `0` and unused). -/
def regularChartMetricJet (c : F.RegularChart)
    (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) : CoordJet c.dim :=
  coordJet (pullbackMetricCoefficients (c.metric x.2) ch.symm) (fun _ => 0) x.1

/-- The drift `-G∞^{ab} Γ∞^k_{ab}` of the coordinate Laplacian of `g'_s` in the chart `ch`. -/
def regularChartDrift (c : F.RegularChart)
    (ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) (k : Fin c.dim) : ℝ :=
  -∑ a, ∑ b, (regularChartMetricJet c ch x).1⁻¹ a b *
    jetChristoffel (regularChartMetricJet c ch x) k a b

end LimitCoefficients

/-! ## The children -/

variable (E) in
/-- **Child (H1): the moving-chart reads converge to the pinned limit** (Bamler III Theorem
15.50 (i), lines 7127–7131; Bamler II Theorem 9.31). In the setting of (H) (a tied `y∞`, a
regular chart `c`, `[s₀ - ε, s₀ + ε]` inside the chart times and the window, `Ψ` jointly smooth
and equal to `y∞ ∘ c` there), for glued maps `Dg` of Theorem 9.31 along the whole sequence on
the window `(a, 0)`, every `[a', b'] ⊆ (s₀ - ε, s₀ + ε)` inside the interior of the chart
times, every atlas chart `ch` of `c.Carrier` and every coordinate `l`: along a subsequence
`κ ∘ κ''` the reads `(x₁, s) ↦ uᵢ(Tᵢ + s, Dg.map i (c(ch⁻¹ x₁, s)))` of the normalized
coordinates converge in `C^∞` on the compacta of `ch.target × (a', b')` to `Ψ(ch⁻¹ x₁, s)`.

*Route.* As `centredPastWindowLocalLimit_of_coordSup`: the space-time coordinate family over
`c` on `(a', b')` with jet bounds from `limitRowHeatChartJet` and the window coordinate sup
bound `CentredWindowChartCoordSupStatement`; the proved joint limit `spaceTimeCoordJointLimit`
along `κ` gives `κ''` and a joint limit `Ψ'` in every product chart; `Dg.point_tendsto` and
the tie along `κ ∘ κ'' ∘ (· + N)` pin `Ψ' = y∞ ∘ c = Ψ` on `univ × (a', b')`, an open set, so
the convergence to `Ψ'` is convergence to `Ψ`. Size: 200–300 lines (mostly the assembly of
(L)); proved over the sup bound in `CentredPastWindowChartReadLimitProof.lean`.

*Refute note.* True; not vacuous (static flat `ℝ⁴` rows, identity maps, linear `y`: the reads
are the constant sequence `Ψ ∘ (ch⁻¹ × id)`). Junk: before `c(K) ⊆ Dg.domain i` the reads are
arbitrary, but `C^∞` convergence on a compact only constrains the tail; the window clamp of
`stChartWindowPoint` is the identity on `(a', b')`. The limit is pinned only through ties at
regular points of `(a, -1/2)`, which `c(q, s)`, `s ∈ (a', b')`, are. Quantifiers: `κ''` after
`ch` and `l` (one per chart and coordinate suffices for (H)). -/
def CentredPastWindowChartReadLimitStatement : Prop :=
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
    ∀ (a : ℝ) (κ : ℕ → ℕ), StrictMono κ → ∀ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
    (∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a (-1 / 2) →
      CentredLimitPointTieAt C (fun n => κ (θ n)) (x.time : ℝ) (fun l => yinf l x) x) →
    ∀ (c : R.flow.RegularChart) (s₀ ε : ℝ), 0 < ε → Icc (s₀ - ε) (s₀ + ε) ⊆ c.times →
      Icc (s₀ - ε) (s₀ + ε) ⊆ Ioo a (-1 / 2) → ∀ Ψ : Fin 2 → c.Carrier → ℝ → ℝ,
      (∀ l, ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ l))
        (univ ×ˢ Ioo (s₀ - ε) (s₀ + ε))) →
      (∀ (s : ℝ) (hs : s ∈ c.times), s ∈ Ioo (s₀ - ε) (s₀ + ε) → ∀ l q,
        yinf l (c.toSpaceTime (q, ⟨s, hs⟩)) = Ψ l q s) →
    ∀ (M : ℕ), (∀ k, (h.limitRow Y hent (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow (h.limitRow Y hent) φ R M a)
      (limitRowWindowCorrespondence (h.limitRow Y hent) φ R C M a) (∅ ∩ Ioo a 0)
      (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow (h.limitRow Y hent) φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow (h.limitRow Y hent) φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong'' (h.limitRow Y hent) φ R C M a hI hIn hcompat id)
      (a' b' : ℝ) (hab : a' ≤ b') (hsub : Icc a' b' ⊆ interior c.times),
    Icc a' b' ⊆ Ioo (s₀ - ε) (s₀ + ε) →
    ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier, ∀ l : Fin 2,
    ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧
      MapCInfConvergenceOnCompacts (ch.target ×ˢ Ioo a' b')
        (fun n (x : EuclideanSpace ℝ (Fin c.dim) × ℝ) =>
          centredPoleCoords B y (fun i => (z i).time) p (φ (κ (κ'' n))) l
            ((h.limitRow Y hent (φ (κ (κ'' n)))).T + x.2)
            (Dg.map (κ (κ'' n)) (stChartWindowPoint c hab hsub (ch.symm x.1, x.2))))
        (fun x => Ψ l (ch.symm x.1) x.2)

variable (E) in
/-- **Child (H2): the moving-chart coefficients converge** (generic; Bamler II Theorem 9.31:
`ψᵢ^* gᵢ → g∞` and `ψᵢ^* ∂_t → ∂_t` in `C^∞_loc`). For glued maps `Dg` of Theorem 9.31 along
the whole sequence on a window `(w, 0)`, a regular chart `c` with `[a, b]` inside the interior of
its times and inside `(w, 0)`, and an atlas chart `ch`: at every `x ∈ ch.target × (a, b)` the
leading coefficients `ccpA = Gᵢ⁻¹` converge to `G∞⁻¹` and the drifts
`ccpB = -Gᵢ^{ab}Γᵢ^k_{ab} + Gᵢ^{km}τᵢ_m` converge to `-G∞^{ab}Γ∞^k_{ab}`.

*Route.* The chart region point `(s, x₁, e_a, e_b)` lies in `ℛ*` (`lrhcg_mem_region_star`), so
`Dg.joint_metric` (orders `0` and `1`, on a compact neighbourhood, with the affine chain rule
for `x ↦ (x.2, x.1, e_a, e_b)`) gives `Gᵢ(x) → G∞(x)` and `∂_l Gᵢ(x) → ∂_l G∞(x)`, and
`Dg.time_vector` (order `0`) gives `τᵢ(x) → 0`. `G∞(x)` is invertible
(`ccb_chartGram_det_ne_zero`), so `Gᵢ(x)⁻¹ → G∞(x)⁻¹` (`tendsto_jet_inv`), and the Christoffel
symbols and drifts converge as polynomials in these. `∂_l G∞` is the derivative of the
operator-valued `pullbackMetricCoefficients (c.metric s) ch⁻¹` (smooth on `ch.target`), read on
`e_a, e_b`. Size: 150–250 lines.

*Refute note.* True; not vacuous (static flat `ℝ⁴` rows, identity maps: `Gᵢ = G∞ = δ`,
`τᵢ = 0`). Junk: `ccpMetric` is `0` off the chart times, but `x.2 ∈ (a, b)` is a chart time;
`fderiv` of `G∞` is the genuine derivative since `ch⁻¹` and `g'_s` are smooth at `x₁`.
For a family drifting along a translation of flat rows, `τᵢ ↛ 0`; this is excluded by
`Dg.time_vector`. Quantifiers: whole sequence, pointwise in `x`. -/
def LimitRowChartCoeffTendstoStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (w : ℝ) (M : ℕ),
    Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w))
      (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M w hI hIn hcompat id)
      (c : R.flow.RegularChart) (a b : ℝ), Icc a b ⊆ interior c.times → Icc a b ⊆ Ioo w 0 →
    ∀ ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
    ∀ x ∈ ch.target ×ˢ Ioo a b,
      (∀ k l, Tendsto (fun i => ccpA Z φ Dg.map c ch i k l x) atTop
        (𝓝 ((regularChartMetricJet c ch x).1⁻¹ k l))) ∧
      ∀ k, Tendsto (fun i => ccpB Z φ Dg.map c ch i k x) atTop
        (𝓝 (regularChartDrift c ch x k))

end RicciFlow.Bamler.Structure
