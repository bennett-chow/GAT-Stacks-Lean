/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGradSqChartAlgebraProof
import RicciFlow.Bamler.Structure.LimitRowScalarChartJetDerivBoundProof

/-! # (G-2b): the `|∇f|²` chart reads are eventually uniformly `C¹` (job J490)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`).

Target: (G-2b) `LimitRowGradSqChartReadC1Statement` (`LimitRowGradSqChartAlgebraProof.lean`).

The read `A_k(σ, z) = |∇f_k|²(Ψ_k(σ, z), σ)` is split into two steps through the explicit chart
formula `lrgsGradSqFormula`,
`A = (∂Φ)ᵀ G⁻¹ (∂Φ) / Φ²`, `G = lrsChartGram g_k T_k Ψ_k`, `∂_iΦ = DΦ_k(0, e_i)`,
`Φ = lrphKernelRead`, `e = chartModelBasis`:

* (G-2b-id) `LimitRowGradSqChartIdentityStatement`: eventually in `k`, near every point of
  `B̄(w, ε)`, the read equals the formula (geometry: the slice of `Ψ_k` is a local chart and
  `f = -log Φ - (n/2) log(4π(-σ))`);
* (G-2b-alg) `LimitRowGradSqFormulaC1Statement`: the formula has eventually uniform `C¹` bounds on
  `B̄(w, ε)` (algebra: `D(G⁻¹) = -G⁻¹ DG G⁻¹`, quotient rule).

Proved here: `limitRowGradSqChartReadC1_of_children` ((G-2b) over the two).

No `NashRowStarCover`, `NashRowOriginalRadius*`, `Box216BridgeTransport`, CurvBall hypothesis,
`hessTensorAt`, all-`φ` or all-`Δ` hypothesis, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The chart formula -/

open Matrix in
/-- **The dual quadratic form of a coefficient matrix**: `ℓᵀ G⁻¹ ℓ` (`Matrix.inv`, so `0` when
`G` is singular). For `G_{lm} = b(e_l, e_m)` positive definite and `ℓ_i = λ(e_i)` this is
`|λ|²_{b⁻¹}`. -/
def lrgsDualSq {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ) (ℓ : ι → ℝ) : ℝ :=
  ℓ ⬝ᵥ ((Matrix.of G)⁻¹ *ᵥ ℓ)

/-- **The chart formula of `|∇f|²`** along a space-time map `ψ`:
`(σ, z) ↦ (∂Φ)ᵀ G⁻¹ (∂Φ) / Φ²` with `G = lrsChartGram g T (lrstRead ψ p c c')` the coefficient
matrix of the pulled back slice metric, `Φ = lrphKernelRead` the kernel read and
`∂_iΦ = DΦ(σ, z)(0, e_i)` its spatial partials in `chartModelBasis`. -/
def lrgsGradSqFormula {Y : ℝ} (Z₀ : LimitRow.{u} E Y) {I : Set ℝ} {F : MetricFlow.{u} I}
    (ψ : F.SpaceTime → Z₀.M) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun q => lrgsDualSq (lrsChartGram Z₀.S.base.metric Z₀.T (lrstRead ψ Z₀.p c c') q)
      (fun i => fderiv ℝ (lrphKernelRead Z₀ ψ c c') q
        ((0 : ℝ), chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i)) /
    lrphKernelRead Z₀ ψ c c' q ^ 2

/-! ## The children -/

variable (E) in
/-- **Child (G-2b-id): the `|∇f|²` read is the chart formula near `B̄(w, ε)`.** In the setting of
`LimitRowAtomChartReadC1Statement`: eventually in `k`, at every `q ∈ B̄(w, ε)`, the read
`A_k = lrgsAtomRead (Z (φ k)) (sliceJetGradSqAtom Y (Z (φ k))) (D.map k) c c'` agrees with
`lrgsGradSqFormula (Z (φ k)) (D.map k) c c'` on a neighbourhood of `q`.

*Why true (route, 80-130 lines).* `B̄(w, 3ε/2) ⊆ B(w, 2ε)` is compact in the chart region of `ℛ*`;
by `D.exhausts` its chart image lies in `D.domain k` for `k ≥ k₁`, so on the open
`B(w, 3ε/2) ⊇ B̄(w, ε)` the read `Ψ_k` is jointly smooth (`D.joint_smooth`) and every time is a
chart time. Fix `q' = (σ, z)` there and `x = Ψ_k(σ, z)`. By `D.chartLower` (on `B̄(w, 3ε/2)`,
`k ≥ k₀`) `L = dΨ_k(σ, ·)_z` is injective, hence invertible (`D.dim_eq`). The potential is
`f(·, T + σ) = -log K(p, T; ·, T + σ) - (n/2) log(4π(-σ))` (`kernelPotential`), and
`f(Ψ_k(σ, ·), T + σ) = -log Φ_k(σ, ·) - const(σ)` with `Φ_k(σ, z) = K(p, T; x, T + σ) > 0`
(`LimitRow` kernel positivity on the slab, `σ ∈ (a, 0)`). Hence
`d_x f ∘ L = d_z(f ∘ Ψ_k(σ, ·)) = -d_zΦ_k / Φ_k`, and with `G_{lm} = g(L e_l, L e_m)`
(`lrsChartGram`, `coefficientGram_apply`, `pullbackMetricCoefficients_apply`),
`|∇f|²_g(x) = |d_x f|²_{g⁻¹} = |d_x f ∘ L|²_{G⁻¹} = (∂Φ)ᵀ G⁻¹ (∂Φ) / Φ²`.

*Refute check.* Flat static rows, `Ψ_k` the identity, Gaussian pole:
`Φ = (4π(-σ))^{-n/2} e^{|z|²/(4σ)}`, `G = I`, `∂_iΦ / Φ = z_i/(2σ)`, so the formula is
`|z|²/(4σ²) = |∇f|²`. -/
def LimitRowGradSqChartIdentityStatement : Prop :=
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
      lrgsAtomRead (Z (φ k)) (sliceJetGradSqAtom Y (Z (φ k))) (D.map k) c c' =ᶠ[𝓝 q]
        lrgsGradSqFormula (Z (φ k)) (D.map k) c c'

variable (E) in
/-- **Child (G-2b-alg): the chart formula has eventually uniform `C¹` bounds on `B̄(w, ε)`.** In
the setting of `LimitRowAtomChartReadC1Statement`, with the (KJ-3) bound on `B̄(w, ε)`.

*Why true (route, 120-180 lines).* Eventually in `k`, on `B̄(w, ε)`:
* `G = G_k` is `C^∞` with `‖DG‖ ≤ B_G` (`limitRowScalarChartGramC3Bound`) and
  `G ≥ λ` (`D.chartLower` on `B̄(w, 3ε/2)` with `coefficientGram_apply`), so `‖G⁻¹‖ ≤ C_d / λ`
  and `D(G⁻¹) = -G⁻¹ DG G⁻¹` has norm `≤ C_d B_G / λ²` (`Matrix.inv` is smooth on invertible
  matrices: adjugate over determinant, or `hasFDerivAt_ring_inverse` in the `L∞` operator norm);
* `Φ = Φ_k` is `C^∞` with `|Φ| + ‖DΦ‖ + ‖D²Φ‖ ≤ B` ((KJ-3) hypothesis) and `Φ ≥ c₀ > 0`
  (`D.density_lower` on the compact chart image of `B̄(w, ε)`, at `σ = 0`);
* `ℓ_i = DΦ(0, e_i)` has `|ℓ_i| ≤ ‖e_i‖ B` and `|Dℓ_i| ≤ ‖e_i‖ B`.
Then `|A| ≤ |ℓ|² ‖G⁻¹‖ / c₀²` and
`‖DA‖ ≤ (‖D(G⁻¹)‖ |ℓ|² + 2 ‖G⁻¹‖ |ℓ| |Dℓ|) / c₀² + 2 ‖G⁻¹‖ |ℓ|² ‖DΦ‖ / c₀³`, all uniform in `k`.

*Refute check.* Flat static rows, Gaussian pole, `σ ≤ -δ < 0` on the ball: the formula is
`|z|²/(4σ²)`, with derivative `(-|z|²/(2σ³), z/(2σ²))`, bounded on the ball. -/
def LimitRowGradSqFormulaC1Statement : Prop :=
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
      ‖lrgsGradSqFormula (Z (φ k)) (D.map k) c c' q‖ +
        ‖fderiv ℝ (lrgsGradSqFormula (Z (φ k)) (D.map k) c c') q‖ ≤ B

/-! ## The glue -/

/-- **(G-2b) over (G-2b-id) and (G-2b-alg).** Near each point of `B̄(w, ε)` the read is the chart
formula, so it has the formula's value and derivative there. -/
theorem limitRowGradSqChartReadC1_of_children
    (hid : LimitRowGradSqChartIdentityStatement.{u} E)
    (halg : LimitRowGradSqFormulaC1Statement.{u} E) :
    LimitRowGradSqChartReadC1Statement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball h3
  obtain ⟨B, hB⟩ :=
    halg Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball h3
  refine ⟨B, ?_⟩
  filter_upwards [hB, hid Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball]
    with k hBk hk q hq
  have he := hk q hq
  rw [he.eq_of_nhds, he.fderiv_eq]
  exact hBk q hq

end RicciFlow.Bamler.Structure
