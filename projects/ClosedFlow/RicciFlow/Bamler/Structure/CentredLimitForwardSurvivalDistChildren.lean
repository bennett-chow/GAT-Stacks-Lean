/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitForwardSurvivalDist
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof

/-! # P1 over two children: a density floor along the worldline, and Theorem 9.58 (b)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7112–7118 and 7139–7142; Bamler II
(`synthflow31-arxiv-2.tex`) `Thm_conv_parab_nbhd` = Theorem 9.58 (l.6202–6215, clause (b)).

`centredLimitForwardSurvivalDist_of_children` proves `CentredLimitForwardSurvivalDistStatement`
over
- (i) `CentredLimitForwardDensityFloorStatement`: under the radius and distance bounds, the
  limit density `v^∞` (`limitRowStarDensity`, the density of the pole conjugate heat flow of
  `R`) is `≥ c > 0` at the points `x'(s)` of the worldline of `x'`, `s ∈ [t₀, s₁]`, `s₁ < b`;
- (ii) `CentredLimitForwardDeathDensityStatement`: under the radius bound alone, if `x'` does
  not survive to some `s ∈ [t₀, b)`, then `v^∞` is arbitrarily small at points `x'(t)`,
  `t ∈ [t₀, s)` (Theorem 9.58 (b) at the death time).

If `x'` failed to survive to `s < b`, (ii) at `ε = c` contradicts (i) at `s₁ = s`.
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

/-- **Child (i): the limit density floor along the worldline** (Bamler III lines 7112–7118;
Bamler I `HKCenterConstantRmBound`). With the binders of P1 (radius and distance bounds), for
every regular point `x'` of `R|J` over `x` and every `s₁ < b` there is `c > 0` such that at
every time `s ∈ [t₀, s₁]` to which `x'` survives, the survivor `x'(s)` has `v^∞(x'(s)) ≥ c`.

*Why true (route).* Row level: the pole kernel `K(pᵢ, zᵢ + 1/2; ·)` has an `H`-centre within
bounded distance of `pᵢ(t)` (`HKCenterConstantRmBound`, `r_Rm(pᵢ, zᵢ) ≥ 1`); with
`d_s(xᵢ, pᵢ) ≤ K`, `r_Rm(xᵢ) ≥ r` and age `≥ -s₁ > 0` this gives a Gaussian lower bound
`K(pᵢ, zᵢ + 1/2; xᵢ, zᵢ + 1/2 + s) ≥ c` (template: the proved `limitRowStaticWorldlineKernelLower`,
Perelman's Harnack along the static worldline, and `CentredChartKernelHarnackStatement`).
Limit: on the unscathed `P°(x'; r', -r'², T')` of Theorem 9.58 (`P° ⊆ ℛ*`) the worldline points
`x'(s)` are within-`C` limits of `(xᵢ, zᵢ + 1/2 + s)`, and the proved
`limitRowWindowDensityPass` carries the bound to `v^∞`. Size: 500–700; next split (i-a) the
row Gaussian floor, (i-b) the identification of `x'(s)` as a limit of the row worldline and the
pass. -/
def CentredLimitForwardDensityFloorStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C,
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
      ∀ s₁ : ℝ, s₁ < b → ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc t₀ s₁,
        ∀ zz : (R.flow.restrict hJ).regularPart,
          ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).SurvivesTo x' s zz →
          c ≤ limitRowStarDensity R hlim.2.1
            (R.flow.restrictSpaceTimeEquiv hJ (zz : (R.flow.restrict hJ).SpaceTime)).val

/-- **Child (ii): Theorem 9.58 (b) at a death before `b`** (Bamler II `Thm_conv_parab_nbhd`,
l.6202–6215; `thm924`). With the binders of the general 7a-5b (radius bound only), if a regular
point `x'` of `R|J` over `x` does not survive to some `s ∈ [t₀, b)`, then for every `ε > 0` some
survivor `x'(t)`, `t ∈ [t₀, s)`, has `v^∞(x'(t)) < ε`.

*Why true (route).* Theorem 9.58 at radius `r' < r` (as in the proved
`centredLimitHalfRadiusSmoothNbhd`: window family of the `xᵢ`, `lem1516g_finite_regular`, the
transfers to `R|J`) gives `T' ≤ r'²` with `P°(x'; r', -r'², T')` unscathed. If `T' = r'²` for
all `r' < r`, `x'` survives on `[t₀, t₀ + r²) ⊇ [t₀, b)`; so some `T' < r'²`, and
`t₀ + T' ≤ s < b`. Clause (b) of `thm924` for `v^∞` (`IsChartDensityBefore` of
`limitRowStarDensity`, `limitRowStarDensity_density_eq`) gives `sup_{B(x', D')(t)} v^∞ → 0` as
`t ↗ t₀ + T'`; `x'(t)` lies in `B(x', D')(t)` for `t ∈ [t₀, t₀ + T')`. Size: 300–400 (the
general-radius 7a-5a `CentredLimitSmoothNbhdStatement` with clause (b) kept). -/
def CentredLimitForwardDeathDensityStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ hlim : IsLimitRowSlabLimit (h.limitRow Y hent) φ R C,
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
        s ∉ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
          (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).survivalTimes x' →
        ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ico t₀ s, ∃ zz : (R.flow.restrict hJ).regularPart,
          ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
            (Ioo_nontrivial_of_lt (forwardWindow_lt hr htb)) hcompat).SurvivesTo x' t zz ∧
          limitRowStarDensity R hlim.2.1
            (R.flow.restrictSpaceTimeEquiv hJ (zz : (R.flow.restrict hJ).SpaceTime)).val < ε

/-- **P1 over its two children** (see the module docstring). -/
theorem centredLimitForwardSurvivalDist_of_children
    (hfl : CentredLimitForwardDensityFloorStatement.{u} E)
    (hdd : CentredLimitForwardDeathDensityStatement.{u} E) :
    CentredLimitForwardSurvivalDistStatement.{u} E := by
  intro _ hdim r t₀ b hr htb hb A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad hK x hx
    hJ hcompat x' hx' s hs hsb
  by_contra hns
  obtain ⟨c, hc, hfloor⟩ := hfl hdim r t₀ b hr htb hb A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    σ hσ xs hrad hK x hx hJ hcompat x' hx' s hsb
  obtain ⟨t, ht, zz, hzz, hlt⟩ := hdd hdim r t₀ b hr htb hb A X e y w T₀ L z p B δ D h Y hent φ R C
    hlim σ hσ xs hrad x hx hJ hcompat x' hx' s hs hsb hns c hc
  exact absurd (hfloor t ⟨ht.1, ht.2.le⟩ zz hzz) (not_le.2 hlt)

end RicciFlow.Bamler.Structure
