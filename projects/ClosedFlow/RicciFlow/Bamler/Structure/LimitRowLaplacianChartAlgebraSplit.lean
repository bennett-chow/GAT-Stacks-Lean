/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGradSqChartIdentityProof
import RicciFlow.Geometry.Operator.LaplacianFamily

/-! # The `Δf` chart algebra (KJ-Δ′) split along the `|∇f|²` pattern (job J532)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`).

Target: (KJ-Δ′) `LimitRowLaplacianChartAlgebraStatement` (`LimitRowPotentialHigherJetSplit.lean`)
`= LimitRowAtomChartAlgebraStatement E sliceJetLaplacianAtom`. The route is the proved (KJ-g′)
chain (`limitRowGradSqChartAlgebra`, J466/J481/J490/J499/J517):

* (G-1) the generic read → atom transfer `limitRowAtomReadTransfer` (proved, reused);
* (Δ-s) the row-level `C¹` of `Δf` on the smooth slab: **proved here**
  (`sliceJetLaplacianAtomRowC1`, from `contMDiffOn_laplacian_of_metricFamilySmoothOn` with
  `LimitRow.metricFamilySmoothOn_slab` and `LimitRow.potential_joint_contMDiffOn`);
* (Δ-b) the chart reads `A_k(σ, z) = Δf_k(Ψ_k(σ, z), σ)` are eventually uniformly `C¹` on
  `B̄(w, ε)`, through the chart formula `lrlcLaplacianFormula`
  `A = G^{ij}(∂_i∂_jF - Γ^l_{ij}∂_lF)`, `F = -log Φ - C(σ)`, split as
  - (Δ-id) `LimitRowLaplacianChartIdentityStatement`: the read is the formula near `B̄(w, ε)`;
    **proved here over** the pointwise identity (Δ-id-pt) `LimitRowLaplacianReadEqFormulaStatement`
    (`limitRowLaplacianChartIdentity_of_pointwise`, the setting of `limitRowGradSqChartIdentity`);
  - (Δ-alg) `LimitRowLaplacianFormulaC1Statement`: the formula has eventually uniform `C¹`
    bounds on `B̄(w, ε)` (the twin of `limitRowGradSqFormulaC1`).

Proved here: (Δ-s); the algebraic formula `lrlcTrace` and the chart formula; (Δ-id) over
(Δ-id-pt); (Δ-b) over (Δ-id), (Δ-alg); (KJ-Δ′) over (Δ-id-pt), (Δ-alg); and the hDevWA shared
child (J) `WeakBckwdsDevRowLocalJetBoundC3Statement'` over (Δ-id-pt), (Δ-alg), with (KJ-g′)
the proved `limitRowGradSqChartAlgebra`.

Open children: (Δ-id-pt) `LimitRowLaplacianReadEqFormulaStatement`, (Δ-alg)
`LimitRowLaplacianFormulaC1Statement`.

No `NashRowStarCover`, `NashRowOriginalRadius*`, `Box216BridgeTransport`, CurvBall hypothesis,
`hessTensorAt`, all-`φ` or all-`Δ` hypothesis, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry (pullbackMetricCoefficients)
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Matrix Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (Δ-s): `Δf` is `C¹` on the smooth slab of every row -/

/-- **(Δ-s) holds: `Δf` is `C¹` on the smooth slab of every row.** At a slab time
`σ ∈ (shiftStart, 0)`, `T + σ` lies in the open slab, where the metric family is smooth
(`LimitRow.metricFamilySmoothOn_slab`) and the kernel potential is jointly `C^∞`
(`LimitRow.potential_joint_contMDiffOn`), so `(t, y) ↦ Δ_{g(t)} f(t, ·)(y)` is jointly `C^∞`
(`contMDiffOn_laplacian_of_metricFamilySmoothOn`); compose with `(u, y) ↦ (T + u, y)`. -/
theorem sliceJetLaplacianAtomRowC1 : LimitRowAtomRowC1.{u} E sliceJetLaplacianAtom := by
  intro Y Z₀ σ hσ1 hσ0
  have ht : Z₀.T + σ ∈ Ioo (splittingStart Z₀.T Z₀.tolerance 1) Z₀.T := by
    rw [LimitRow.shiftStart_eq] at hσ1
    constructor <;> linarith
  have hG := Z₀.metricFamilySmoothOn_slab ht
  have hL := RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_metricFamilySmoothOn hG
    (J := Ioo (splittingStart Z₀.T Z₀.tolerance 1) Z₀.T) isOpen_Ioo (fun _ h => h)
    (u := fun t => kernelPotential Z₀.S.base.metric Z₀.K t Z₀.T Z₀.p)
    Z₀.potential_joint_contMDiffOn
  have hJ : ∀ x, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ × Z₀.M => sliceJetLaplacianAtom Y Z₀ s.2 s.1) (σ, x) := by
    intro x
    have h := hL.contMDiffAt (x := (Z₀.T + σ, x)) (prod_mem_nhds (isOpen_Ioo.mem_nhds ht) univ_mem)
    have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun s : ℝ × Z₀.M => (Z₀.T + s.1, s.2)) (σ, x) :=
      ((contMDiffAt_const (c := Z₀.T)).add contMDiffAt_fst).prodMk contMDiffAt_snd
    exact h.comp (σ, x) hmap
  refine ⟨fun x => (hJ x).mdifferentiableAt (by simp), fun x => ?_⟩
  exact ((hJ x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).of_le (by simp)

/-! ## The chart formula -/

open Matrix in
/-- **The coordinate Laplacian of `F = -log Φ - C`**: for a coefficient matrix `G`, its partials
`dG m i j = ∂_m G_{ij}`, a value `φ = Φ(q)`, the partials `ℓ_i = ∂_iΦ` and the second partials
`H i j = ∂_i∂_jΦ`, the expression `G^{ij}(∂_i∂_jF - Γ^l_{ij}∂_lF)` with
`∂_lF = -ℓ_l/φ`, `∂_i∂_jF = -H_{ij}/φ + ℓ_iℓ_j/φ²` and
`Γ^l_{ij} = ½ G^{lm}(∂_iG_{jm} + ∂_jG_{im} - ∂_mG_{ij})` (`Matrix.inv` for `G⁻¹`). -/
def lrlcTrace {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ) (dG : ι → ι → ι → ℝ)
    (φ : ℝ) (ℓ : ι → ℝ) (H : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (Matrix.of G)⁻¹ i j *
    (-H i j / φ + ℓ i * ℓ j / φ ^ 2 +
      ∑ l, ((1 / 2 : ℝ) * ∑ m, (Matrix.of G)⁻¹ l m * (dG i j m + dG j i m - dG m i j)) *
        ℓ l / φ)

/-- **The chart formula of `Δf`** along a space-time map `ψ`: `lrlcTrace` of
`G = lrsChartGram g T (lrstRead ψ p c c')`, `∂_mG_{ij} = DG(q)(0, e_m)_{ij}`, `Φ = lrphKernelRead`,
`∂_iΦ = DΦ(q)(0, e_i)` and `∂_i∂_jΦ = D²Φ(q)((0, e_i), (0, e_j))`, `e = chartModelBasis`. -/
def lrlcLaplacianFormula {Y : ℝ} (Z₀ : LimitRow.{u} E Y) {I : Set ℝ} {F : MetricFlow.{u} I}
    (ψ : F.SpaceTime → Z₀.M) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun q => lrlcTrace (lrsChartGram Z₀.S.base.metric Z₀.T (lrstRead ψ Z₀.p c c') q)
    (fun m i j => fderiv ℝ (lrsChartGram Z₀.S.base.metric Z₀.T (lrstRead ψ Z₀.p c c')) q
      ((0 : ℝ), chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m) i j)
    (lrphKernelRead Z₀ ψ c c' q)
    (fun i => fderiv ℝ (lrphKernelRead Z₀ ψ c c') q
      ((0 : ℝ), chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i))
    (fun i j => iteratedFDeriv ℝ 2 (lrphKernelRead Z₀ ψ c c') q
      ![((0 : ℝ), chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i),
        ((0 : ℝ), chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) j)])

/-! ## The children -/

variable (E) in
/-- **Child (Δ-id-pt): the `Δf` read equals the chart formula at a chart point** where the
space-time read is smooth, the row time is in the open slab and the pulled back metric is
positive definite (the hypotheses of the proved `lrgsi_read_eq_formula`).

*Why true (route, 150-250 lines).* Let `Ψσ = Ψ(σ, ·)`, `x = Ψσ(z)`, `g = g(T + σ)`,
`f = -log K(p, T; ·, T + σ) - C(σ)` (`kernelPotential`). `L = dΨσ_z` is injective (`b > 0`),
hence invertible (`hdim`), so `Ψσ` is a local diffeomorphism near `z` and `b = Ψσ^* g` is the
metric with coefficients `G = lrsChartGram` (`coefficientGram`, `pullbackMetricCoefficients`).
The Laplacian is natural: `Δ_g f(x) = Δ_b(f ∘ Ψσ)(z)`, and in the coordinates `z` the Levi-Civita
Laplacian is `G^{ij}(∂_i∂_j u - Γ^l_{ij}∂_l u)` (Hessian in chart frames:
`hessFun_tangentCoordChange_eq_sum`, `chartHessianTensor`, `Box218ChartHessPairingContSplit.lean`;
coordinate formula of the connection Laplacian: foundation
`Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula`). With
`u = f ∘ Ψσ = -log Φ(σ, ·) - C(σ)` (`Φ > 0`: kernel positivity on the slab):
`∂_l u = -ℓ_l/Φ`, `∂_i∂_j u = -H_{ij}/Φ + ℓ_iℓ_j/Φ²`; the joint partials `DΦ(q)(0, ·)`,
`D²Φ(q)((0, ·), (0, ·))`, `DG(q)(0, ·)` are the `z`-partials (`Φ`, `G` are `C²` near `q`: `hΨ`,
`htime`, `hqt`). This is `lrlcTrace`.

*Refute check.* Flat static rows, `Ψ` the identity, Gaussian pole: `G = I`, `Γ = 0`,
`log Φ = -(n/2) log(4π(-σ)) + |z|²/(4σ)`, so the formula is
`-ΔΦ/Φ + |∇Φ|²/Φ² = -Δ log Φ = -n/(2σ) = n/(2τ) = Δf`. -/
def LimitRowLaplacianReadEqFormulaStatement : Prop :=
  ∀ {Y : ℝ} (Z₀ : LimitRow.{u} E Y) {I : Set ℝ} {F : MetricFlow.{u} I}
    (ψ : F.SpaceTime → Z₀.M) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c.dim = Module.finrank ℝ E → ∀ {q : ℝ × EuclideanSpace ℝ (Fin c.dim)}
    (hqt : q.1 ∈ interior c.times),
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞ (lrstRead ψ Z₀.p c c') q →
    Z₀.T + q.1 ∈ Ioo (splittingStart Z₀.T Z₀.tolerance 1) Z₀.T →
    (∀ v : EuclideanSpace ℝ (Fin c.dim), v ≠ 0 →
      0 < pullbackMetricCoefficients (Z₀.S.base.metric (Z₀.T + q.1))
        (lrstSliceRead ψ c c' q.1 (interior_subset hqt)) q.2 v v) →
    lrgsAtomRead Z₀ (sliceJetLaplacianAtom Y Z₀) ψ c c' q = lrlcLaplacianFormula Z₀ ψ c c' q

variable (E) in
/-- **Child (Δ-id): the `Δf` read is the chart formula near `B̄(w, ε)`** (proved below over
(Δ-id-pt): `limitRowLaplacianChartIdentity_of_pointwise`). The twin of
`LimitRowGradSqChartIdentityStatement`. -/
def LimitRowLaplacianChartIdentityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (a : ℝ),
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
    Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
    ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε,
      lrgsAtomRead (Z (φ k)) (sliceJetLaplacianAtom Y (Z (φ k))) (D.map k) c c' =ᶠ[𝓝 q]
        lrlcLaplacianFormula (Z (φ k)) (D.map k) c c'

variable (E) in
/-- **Child (Δ-alg): the `Δf` chart formula has eventually uniform `C¹` bounds on `B̄(w, ε)`.**
In the setting of `LimitRowAtomChartReadC1Statement`, with the (KJ-3) bound on `B̄(w, ε)`.

*Why true (route, 200-300 lines; the twin of `limitRowGradSqFormulaC1`).* Eventually in `k`, on
`B̄(w, ε)`: `G = G_k` is `C^∞` with `‖G‖ + ‖DG‖ + ‖D²G‖ ≤ B_G` (`limitRowScalarChartGramC3Bound`)
and coercive, `G ≥ λ` (`D.chartLower`), so `‖G⁻¹‖ ≤ 1/λ` and `D(G⁻¹) = -G⁻¹ DG G⁻¹`
(`lrgsf_coercive`, `lrgsf_inverse_bound`, `hasFDerivAt_ringInverse`); `Φ = Φ_k` is `C^∞` with
`|Φ| + ‖DΦ‖ + ‖D²Φ‖ + ‖D³Φ‖ ≤ B` (the (KJ-3) hypothesis) and `Φ ≥ c₀ > 0` (`D.density_lower`, as
in `limitRowGradSqFormulaC1`). The formula `lrlcTrace(G, ∂G, Φ, ∂Φ, ∂²Φ)` is a polynomial in
`G⁻¹`, `∂G`, `∂Φ`, `∂²Φ` and `Φ⁻¹`; its derivative involves `D(G⁻¹)`, `D²G`, `D²Φ`, `D³Φ`
(`fderiv_iteratedFDeriv`) and `DΦ/Φ²`, all bounded uniformly in `k`.

*Refute check.* Flat static rows, Gaussian pole, `σ ≤ -δ < 0` on the ball: the formula is
`n/(2τ)`, `τ = -σ`, with derivative `(n/(2τ²), 0)`, bounded on the ball. -/
def LimitRowLaplacianFormulaC1Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (a : ℝ),
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
    Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
    LimitRowKernelChartC3On D c c' (Metric.closedBall w ε) →
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε,
      ‖lrlcLaplacianFormula (Z (φ k)) (D.map k) c c' q‖ +
        ‖fderiv ℝ (lrlcLaplacianFormula (Z (φ k)) (D.map k) c c') q‖ ≤ B

/-! ## The glue -/

/-- **(Δ-id) over (Δ-id-pt).** As `limitRowGradSqChartIdentity`: eventually in `k`, the chart
image of `B̄(w, 3ε/2)` lies in `D.domain k` (`D.exhausts`), where the read is smooth and the row
time is in the open slab (`lrhcgD_region_setup`), and the pulled back metrics are coercive there
(`D.chartLower`); on the open ball `B(w, 3ε/2) ⊇ B̄(w, ε)` the pointwise identity applies. -/
theorem limitRowLaplacianChartIdentity_of_pointwise
    (hpt : LimitRowLaplacianReadEqFormulaStatement.{u} E) :
    LimitRowLaplacianChartIdentityStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w (3 * ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w _
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  set d₀ := c.toSpaceTime (c'.symm w.2, ⟨w.1, hwt⟩) with hd₀
  set Lr := lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' Kb with hLrdef
  have hrc : ContinuousOn (lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c') Kb :=
    (continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
      ⟨interior_subset (hKbs hq).1, (hKbs hq).2.1⟩
  have hLrc : IsCompact Lr := hKbc.image_of_continuousOn hrc
  have hLrs : Lr ⊆ Star := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKbs hq)).2.2
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (D.exhausts Lr hLrc hLrs)
  obtain ⟨lam, hlam, k₂, hlower⟩ := D.chartLower c hc' w hε hball
  have hdim : c.dim = Module.finrank ℝ E := D.dim_eq c (c'.symm w.2, ⟨w.1, hwt⟩) (hw.2.2 hwt)
  filter_upwards [eventually_ge_atTop (max (max k₁ k₂) M)] with k hk q hq
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hkM : M ≤ k := (le_max_right _ _).trans hk
  have hst : (Z (φ k)).shiftStart < a := by
    have h := hlt (k - M)
    rwa [Nat.sub_add_cancel hkM] at h
  have hball' : Metric.ball w (3 * ε / 2) ∈ 𝓝 q :=
    Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hq)
  filter_upwards [hball'] with q' hq'
  have hq'K : q' ∈ Kb := Metric.ball_subset_closedBall hq'
  have hreg : q' ∈ lrstChartRegion₀ c c' (D.domain k) :=
    (mem_lrstChartRegion₀_iff c c' d₀ _ q').2
      ⟨(hKbs hq'K).1, (hKbs hq'K).2.1, hk₁ k hk1 ⟨q', hq'K, rfl⟩⟩
  obtain ⟨hΨ, htime⟩ := lrhcgD_region_setup D.toPrimeOfId.toMaps c hc' k hst hreg
  refine hpt (Z (φ k)) (D.map k) c c' hdim (hKbs hq'K).1 hΨ htime ?_
  intro v hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  exact lt_of_lt_of_le (mul_pos hlam (pow_pos hv' 2))
    (hlower k hk2 q' hq'K (interior_subset (hKbs hq'K).1) v)

/-- **(Δ-b) over (Δ-id) and (Δ-alg).** Near each point of `B̄(w, ε)` the read is the chart
formula, so it has the formula's value and derivative there. -/
theorem limitRowLaplacianChartReadC1_of_children
    (hid : LimitRowLaplacianChartIdentityStatement.{u} E)
    (halg : LimitRowLaplacianFormulaC1Statement.{u} E) :
    LimitRowAtomChartReadC1Statement.{u} E sliceJetLaplacianAtom := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball h3
  obtain ⟨B, hB⟩ :=
    halg Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball h3
  refine ⟨B, ?_⟩
  filter_upwards [hB, hid Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball]
    with k hBk hk q hq
  have he := hk q hq
  rw [he.eq_of_nhds, he.fderiv_eq]
  exact hBk q hq

/-- **(KJ-Δ′) over (Δ-id-pt) and (Δ-alg)**: (G-1) `limitRowAtomReadTransfer` and (Δ-s)
`sliceJetLaplacianAtomRowC1` are proved. -/
theorem limitRowLaplacianChartAlgebra_of_children
    (hpt : LimitRowLaplacianReadEqFormulaStatement.{u} E)
    (halg : LimitRowLaplacianFormulaC1Statement.{u} E) :
    LimitRowLaplacianChartAlgebraStatement.{u} E :=
  limitRowAtomChartAlgebra_of_read sliceJetLaplacianAtom limitRowAtomReadTransfer
    sliceJetLaplacianAtomRowC1
    (limitRowLaplacianChartReadC1_of_children (limitRowLaplacianChartIdentity_of_pointwise hpt)
      halg)

/-- **hDevWA (J) over (Δ-id-pt) and (Δ-alg)**: (KJ-g′) is the proved
`limitRowGradSqChartAlgebra`. -/
theorem weakBckwdsDevRowLocalJetBoundC3'_of_laplacianChildren
    (hpt : LimitRowLaplacianReadEqFormulaStatement.{u} E)
    (halg : LimitRowLaplacianFormulaC1Statement.{u} E) :
    WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E :=
  weakBckwdsDevRowLocalJetBoundC3'_of_chartAlgebra limitRowGradSqChartAlgebra
    (limitRowLaplacianChartAlgebra_of_children hpt halg)

end RicciFlow.Bamler.Structure
