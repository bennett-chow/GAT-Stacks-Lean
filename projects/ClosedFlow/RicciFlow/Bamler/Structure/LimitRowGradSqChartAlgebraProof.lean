/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowPotentialHigherJetSplit

/-! # The `|∇f|²` chart algebra (KJ-g′) over a generic read transfer (job J466)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`).

Target: (KJ-g′) `LimitRowGradSqChartAlgebraStatement` (`LimitRowPotentialHigherJetSplit.lean`).

The atom jet `LimitRowAtomJetAt` of an atom `a` at `x = Ψ_k(q)` is read off the chart read
`A_k(σ, z) = a(Ψ_k(σ, z), σ)`, `Ψ_k = lrstRead (D.map k) p_k c c'`, in two steps:

* (G-1) `LimitRowAtomReadTransferStatement` (generic in the atom, reused by (KJ-Δ′); **proved**:
  `limitRowAtomReadTransfer`): if the atom
  is `C¹` on the smooth slab of every row (`LimitRowAtomRowC1`) and the reads `A_k` have
  eventually uniform `C¹` bounds on `B̄(w, ε)` (`LimitRowAtomChartReadC1On`), then the atom jet is
  eventually bounded there. This is the transfer of `limitRowKernelJet_chartBall`: the chart field
  `X` (`dΨ_k(1, X) = 0`, `|X| ≤ 1`) gives `∂_u a = DA_k(q)(1, X)`, and `chartLower` gives
  `|d_x a(v)| ≤ ‖DA_k(q)‖ λ^{-1/2} |v|_g`;
* (G-2) for `a = |∇f|²`: (G-2s) `SliceJetGradSqAtomRowC1Statement`, the row-level smoothness of
  `|∇f|²` on the smooth slab, and (G-2b) `LimitRowGradSqChartReadC1Statement`, the coordinate
  formula `A = G^{ij} ∂_i F ∂_j F` with its `C¹` bounds from (KJ-3), the metric `C³` bound,
  `chartLower` and `density_lower`.

Proved here: the chain rule `lrgs_fderiv_atomRead`; (G-1) `limitRowAtomReadTransfer`;
`limitRowAtomChartAlgebra_of_read` (generic glue); `limitRowGradSqChartAlgebra_of_children`
((KJ-g′) over (G-1), (G-2s), (G-2b)) and `limitRowGradSqChartAlgebra_of_gradSqChildren` ((KJ-g′)
over (G-2s), (G-2b) alone).

Open children: (G-2s) `SliceJetGradSqAtomRowC1Statement`, (G-2b)
`LimitRowGradSqChartReadC1Statement`.

No `NashRowStarCover`, `NashRowOriginalRadius*`, `Box216BridgeTransport`, CurvBall hypothesis,
`hessTensorAt`, all-`φ` or all-`Δ` hypothesis, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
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

/-! ## The chart read of an atom -/

/-- **The space-time chart read of an atom** `a` of a row along a space-time map `ψ`:
`A(σ, z) = a(ψ(c(c'⁻¹ z, σ)), σ)` (with the point `p` of the row off the chart times). -/
def lrgsAtomRead {Y : ℝ} (Z₀ : LimitRow.{u} E Y) (a : Z₀.M → ℝ → ℝ) {I : Set ℝ}
    {F : MetricFlow.{u} I} (ψ : F.SpaceTime → Z₀.M) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) :
    ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
  fun q => a (lrstRead ψ Z₀.p c c' q) q.1

variable (E) in
/-- **An atom is `C¹` on the smooth slab of every row**: at every slab time
`σ ∈ (shiftStart, 0)`, `(u, x) ↦ a(x, u)` is differentiable at every `(σ, x)`, and `a(·, σ)` is
`C¹` on the row manifold. -/
def LimitRowAtomRowC1 (atom : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) : Prop :=
  ∀ (Y : ℝ) (Z₀ : LimitRow.{u} E Y) (σ : ℝ), Z₀.shiftStart < σ → σ < 0 →
    (∀ x : Z₀.M, MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ)
      (fun s : ℝ × Z₀.M => atom Y Z₀ s.2 s.1) (σ, x)) ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (fun x => atom Y Z₀ x σ)

section Glued

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- **The eventual uniform `C¹` bound of the chart reads of an atom on a set `S`**: there is `B`
with, eventually in `k`, `|A_k q| + ‖DA_k q‖ ≤ B` at every `q ∈ S`, where
`A_k = lrgsAtomRead (Z (φ k)) (atom Y (Z (φ k))) (D.map k) c c'`. -/
def LimitRowAtomChartReadC1On (atom : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ)
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
    (c : R.flow.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (S : Set (ℝ × EuclideanSpace ℝ (Fin c.dim))) : Prop :=
  ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ S,
    ‖lrgsAtomRead (Z (φ k)) (atom Y (Z (φ k))) (D.map k) c c' q‖ +
      ‖fderiv ℝ (lrgsAtomRead (Z (φ k)) (atom Y (Z (φ k))) (D.map k) c c') q‖ ≤ B

end Glued

/-! ## The children -/

variable (E) in
/-- **(G-1): the generic read → atom transfer** (proved below: `limitRowAtomReadTransfer`). For
every atom that is `C¹` on the smooth slab of every row, in the setting of
`LimitRowAtomJetChartBallStatement`: eventually uniform `C¹` bounds of the chart reads `A_k` on
`B̄(w, ε)` give the atom jet bound on `B̄(w, ε)`.

*Why true (route; the transfer of `limitRowKernelJet_chartBall`, 100-150 lines).* Fix `k` large
(`k ≥ M`, `k ≥ k₀` of `D.chartLower`, the chart field of `D.chartField` at `δ = 1` exists) and
`q = (σ, z) ∈ B̄(w, ε)`; `σ ∈ (a, 0)` from `hball`, so `shiftStart_k < σ < 0` (`hlt`). Let
`F(s) = a(s.2, s.1)` on `ℝ × M_k`, differentiable at `(σ, Ψ_k q)` (`LimitRowAtomRowC1`). Chain
rule: `A_k = F ∘ (q' ↦ (q'.1, Ψ_k q'))`, so `DA_k(q)(τ, v) = DF(τ, dΨ_k(τ, v))`.
* value: `|a(x, σ)| = |A_k q| ≤ B`;
* time: `u ↦ a(x, u) = F(u, x)` has derivative `DF(1, 0) = DF(1, dΨ_k(1, X)) = DA_k(q)(1, X)`, of
  size `≤ ‖DA_k q‖ · ‖(1, X)‖ ≤ B`;
* space: `C¹` from `LimitRowAtomRowC1`; `d_x a(L u) = DF(0, L u) = DA_k(q)(0, u)` with
  `L = dΨ_k(0, ·)`, invertible by `chartLower` (`λ|u|² ≤ g(Lu, Lu)`) and `D.dim_eq`; so
  `|d_x a(v)| ≤ B λ^{-1/2} |v|_g`. The bound is `max B (B / √λ)`.

*Refute check.* Constant atom `a ≡ 1`: `A_k ≡ 1`, jet bound `1`. -/
def LimitRowAtomReadTransferStatement : Prop :=
  ∀ (atom : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ), LimitRowAtomRowC1.{u} E atom →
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
    LimitRowAtomChartReadC1On atom D c c' (Metric.closedBall w ε) →
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε, ∀ hq : q.1 ∈ c.times,
      LimitRowAtomJetAt (Z (φ k)) (atom Y (Z (φ k)))
        (D.map k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)))
        ((c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)).time : ℝ) B

variable (E) in
/-- **Generic read child of one atom**: in the setting of `LimitRowAtomChartAlgebraStatement`,
the (KJ-3) bound on `B̄(w, ε)` gives eventually uniform `C¹` bounds of the atom's chart reads on
`B̄(w, ε)`. -/
def LimitRowAtomChartReadC1Statement
    (atom : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) : Prop :=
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
    LimitRowAtomChartReadC1On atom D c c' (Metric.closedBall w ε)

variable (E) in
/-- **Child (G-2s): `|∇f|²` is `C¹` on the smooth slab of every row.** At `σ ∈ (shiftStart, 0)`
the pole kernel is `C^∞` and positive on `[T + σ - η, T + σ + η] × M` (`contMDiffOn_fixed_pole`,
`positive`), so `f = -log K - (n/2) log(4π(-u))` is jointly `C^∞` there; with the jointly smooth
metrics, `(u, x) ↦ |∇f|²_{g(T + u)}(x)` is jointly `C^∞` near `(σ, x)`, and `C¹` in space by
`normGradSqFun_contMDiff` with `kernelPotential_contMDiff`.

*Refute check.* Flat static row, Gaussian pole: `|∇f|² = |x|²/(4u²)`, smooth for `u < 0`. -/
def SliceJetGradSqAtomRowC1Statement : Prop :=
  LimitRowAtomRowC1.{u} E sliceJetGradSqAtom

variable (E) in
/-- **Child (G-2b): the `|∇f|²` coordinate formula and its `C¹` bounds.** In the setting of
`LimitRowAtomChartAlgebraStatement`, the reads `A_k(σ, z) = |∇f_k|²(Ψ_k(σ, z), σ)` have
eventually uniform `C¹` bounds on `B̄(w, ε)`.

*Why true (route, 150-250 lines).* With `G = lrsChartGram g_k T_k Ψ_k` (`C^∞`, uniform `C³`
bounds: `limitRowScalarChartGramC3Bound`; `G ≥ λ` by `D.chartLower`) and `Φ = Φ_k` (uniform `C³`
bounds: (KJ-3); `Φ ≥ c₀ > 0` by `D.density_lower`), the slice `Ψ_k(σ, ·)` is a local chart of
`g(T + σ)`, and `A = G^{ij} ∂_iΦ ∂_jΦ / Φ²` (the `log(4π(-σ))` term has no `z`-derivative). So
`|A| ≤ λ⁻¹ B² c₀⁻²` and `‖DA‖` is bounded by a polynomial in `‖G‖_{C¹}`, `λ⁻¹`, `‖Φ‖_{C²}`,
`c₀⁻¹` (`D(G⁻¹) = -G⁻¹ DG G⁻¹`).

*Refute check.* Flat static rows, Gaussian pole: `A = |z|²/(4σ²)`, `σ ≤ -δ < 0` on the ball, and
`DA = (-|z|²/(2σ³), z/(2σ²))` are bounded. -/
def LimitRowGradSqChartReadC1Statement : Prop :=
  LimitRowAtomChartReadC1Statement.{u} E sliceJetGradSqAtom

/-! ## (G-1) is proved -/

/-- **The chain rule for an atom read along a space-time map.** For `Ψ : ℝ × ℝ^d → M` into a
row, differentiable at `q`, and an atom `f` with `(u, x) ↦ f(x, u)` differentiable at
`(q.1, Ψ q)`, the read `q' ↦ f(Ψ q', q'.1)` is differentiable at `q` with derivative
`(τ, v) ↦ ∂_u f(τ) + d_x f(dΨ_q(τ, v))`. -/
theorem lrgs_fderiv_atomRead {Y : ℝ} (Z₀ : LimitRow.{u} E Y) (f : Z₀.M → ℝ → ℝ) {d : ℕ}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin d) → Z₀.M} {q : ℝ × EuclideanSpace ℝ (Fin d)}
    (hΨ : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q)
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ)
      (fun s : ℝ × Z₀.M => f s.2 s.1) (q.1, Ψ q)) :
    DifferentiableAt ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => f (Ψ q') q'.1) q ∧
      ∀ (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => f (Ψ q') q'.1) q (τ, v) =
          mvfderiv 𝓘(ℝ, ℝ) (fun u => f (Ψ q) u) q.1 τ +
            mvfderiv 𝓘(ℝ, E) (fun x' => f x' q.1) (Ψ q)
              (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q (τ, v)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
      (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => q'.1) q
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_fst
  have hcomp := hf.hasMFDerivAt.comp q (h1.prodMk hΨ.hasMFDerivAt)
  have hF : HasFDerivAt (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => f (Ψ q') q'.1) _ q :=
    hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  refine ⟨hF.differentiableAt, fun τ v => ?_⟩
  have hm : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
      (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => f (Ψ q') q'.1) q = _ := hcomp.mfderiv
  have hfm : fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => f (Ψ q') q'.1) q (τ, v) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
        (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => f (Ψ q') q'.1) q (τ, v) := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hfm, hm]
  change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) (fun s : ℝ × Z₀.M => f s.2 s.1) (q.1, Ψ q)
      ((τ : ℝ), mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q (τ, v)) = _
  exact mfderiv_prod_eq_add_apply hf

/-- **(G-1) holds: the generic read → atom transfer.** The proof is the transfer of
`limitRowKernelJet_chartBall` with the chain rule `lrgs_fderiv_atomRead`. -/
theorem limitRowAtomReadTransfer : LimitRowAtomReadTransferStatement.{u} E := by
  intro atom hrow _ Y Z _ φ R C _ M a hlt _ hI hIn hcompat D c c' hc' w ε hε hball hread
  obtain ⟨B, hB⟩ := hread
  have hw : w ∈ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) :=
    hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (c'.symm w.2, ⟨w.1, hwt⟩) (hw.2.2 hwt)
  obtain ⟨lam, hlam, k₀, hlower⟩ := D.chartLower c hc' w hε hball
  have hfield := D.chartField c hc' w hε hball one_pos
  have hsl0 : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  refine ⟨max B (B / Real.sqrt lam), ?_⟩
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop M, hfield, hB] with
    k hk0 hkM hX hBk
  obtain ⟨X, -, -, hXq⟩ := hX
  rintro ⟨σ, z⟩ hq hσ
  change σ ∈ c.times at hσ
  set Ψ : ℝ × EuclideanSpace ℝ (Fin c.dim) → (Z (φ k)).M :=
    lrstRead (D.map k) (Z (φ k)).p c c' with hΨdef
  have hXn : ‖X (σ, z)‖ ≤ 1 := (hXq (σ, z) hq).1
  have hΨd : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ (σ, z) :=
    (hXq (σ, z) hq).2.1
  have hX0 : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ (σ, z)
      ((1 : ℝ), X (σ, z)) = 0 := (hXq (σ, z) hq).2.2
  set x₀ : (Z (φ k)).M := D.map k (c.toSpaceTime (c'.symm z, ⟨σ, hσ⟩)) with hx₀
  have hθ : Ψ (σ, z) = x₀ := by
    simp only [hΨdef, hx₀, lrstRead, hσ, ↓reduceDIte]
    rfl
  -- the slab time
  have hσa : σ ∈ Ioo a 0 := by
    have hr := hball (Metric.closedBall_subset_ball (by linarith) hq)
    obtain ⟨hsw, -⟩ := hr.2.2 hσ
    exact hsw
  have hss : (Z (φ k)).shiftStart < σ := by
    have h := hlt (k - M)
    rw [Nat.sub_add_cancel hkM] at h
    exact h.trans hσa.1
  obtain ⟨hFd, hC1⟩ := hrow Y (Z (φ k)) σ hss hσa.2
  obtain ⟨-, hGf⟩ := lrgs_fderiv_atomRead (Z (φ k)) (atom Y (Z (φ k))) hΨd (hFd (Ψ (σ, z)))
  -- the bounds on the read
  have hb := hBk (σ, z) hq
  have hDA : ‖fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      atom Y (Z (φ k)) (Ψ q') q'.1) (σ, z)‖ ≤ B := by
    have h := norm_nonneg (lrgsAtomRead (Z (φ k)) (atom Y (Z (φ k))) (D.map k) c c' (σ, z))
    have h' : ‖fderiv ℝ (lrgsAtomRead (Z (φ k)) (atom Y (Z (φ k))) (D.map k) c c') (σ, z)‖ ≤
        B := by linarith
    exact h'
  have hval : |atom Y (Z (φ k)) x₀ σ| ≤ B := by
    have h := norm_nonneg
      (fderiv ℝ (lrgsAtomRead (Z (φ k)) (atom Y (Z (φ k))) (D.map k) c c') (σ, z))
    have h' : ‖lrgsAtomRead (Z (φ k)) (atom Y (Z (φ k))) (D.map k) c c' (σ, z)‖ ≤ B := by
      linarith
    rw [Real.norm_eq_abs] at h'
    rw [← hθ]
    exact h'
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hDA
  have hB1 : B ≤ max B (B / Real.sqrt lam) := le_max_left _ _
  have hB2 : B / Real.sqrt lam ≤ max B (B / Real.sqrt lam) := le_max_right _ _
  change LimitRowAtomJetAt (Z (φ k)) (atom Y (Z (φ k))) x₀ σ (max B (B / Real.sqrt lam))
  refine ⟨hval.trans hB1, ?_, hC1, ?_⟩
  · -- the time rate
    have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => atom Y (Z (φ k)) x₀ u) σ :=
      MDifferentiableAt.comp σ (f := fun u : ℝ => (u, x₀)) (hFd x₀)
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have hgdiff : DifferentiableAt ℝ (fun u => atom Y (Z (φ k)) x₀ u) σ :=
      mdifferentiableAt_iff_differentiableAt.1 hgd
    refine ⟨deriv (fun u => atom Y (Z (φ k)) x₀ u) σ, hgdiff.hasDerivAt, ?_⟩
    have hdv : deriv (fun u => atom Y (Z (φ k)) x₀ u) σ =
        mvfderiv 𝓘(ℝ, ℝ) (fun u => atom Y (Z (φ k)) x₀ u) σ 1 := by
      rw [mvfderiv_real_model_eq_fderiv]
      rfl
    rw [hdv]
    have h1 := hGf 1 (X (σ, z))
    rw [hX0, map_zero, add_zero, hθ] at h1
    have hn : ‖((1 : ℝ), X (σ, z))‖ ≤ 1 := by
      rw [Prod.norm_def]
      exact max_le (by simp) hXn
    have h2 := (fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      atom Y (Z (φ k)) (Ψ q') q'.1) (σ, z)).le_opNorm ((1 : ℝ), X (σ, z))
    rw [h1, Real.norm_eq_abs] at h2
    calc _ ≤ _ := h2
      _ ≤ B * 1 := mul_le_mul hDA hn (norm_nonneg _) hB0
      _ = B := mul_one B
      _ ≤ _ := hB1
  · -- the spatial differential
    set L : EuclideanSpace ℝ (Fin c.dim) →L[ℝ] E :=
      mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (D.map k) c c' σ hσ) z with hLdef
    have hsl : lrstSliceRead (D.map k) c c' σ hσ =ᶠ[𝓝 z] Ψ ∘ fun z' => (σ, z') :=
      Filter.Eventually.of_forall fun z' => by
        simp only [Function.comp, hΨdef, lrstRead, hσ, ↓reduceDIte]
    have hincl : HasMFDerivAt (𝓡 c.dim) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim))
        (fun z' : EuclideanSpace ℝ (Fin c.dim) => (σ, z')) z
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
      hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_prodMk_right σ z)
    have hLm := (hΨd.hasMFDerivAt.comp z hincl).congr_of_eventuallyEq_abuse hsl
    have hLu : ∀ u, L u = mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ (σ, z)
        ((0 : ℝ), u) := fun u => congrArg (fun T => T u) hLm.mfderiv
    have hlow : ∀ u, lam * ‖u‖ ^ 2 ≤ ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner
        x₀ (L u) (L u) := fun u =>
      hlower k hk0 (σ, z) (Metric.closedBall_subset_closedBall (by linarith) hq) hσ u
    have hinj : Function.Injective (L : EuclideanSpace ℝ (Fin c.dim) →ₗ[ℝ] E) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have h1 := hlow u
      have h0 : @Eq (TangentSpace 𝓘(ℝ, E) x₀) (L u) 0 := hu
      have h3 : ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner x₀ (L u) (L u) = 0 := by
        simp [h0]
      rw [h3] at h1
      have h2 : ‖u‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        (le_antisymm h2 (sq_nonneg _)))
    have hsurj : Function.Surjective (L : EuclideanSpace ℝ (Fin c.dim) →ₗ[ℝ] E) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_euclideanSpace_fin, hd])).1 hinj
    have hkey : ∀ u, |mvfderiv 𝓘(ℝ, E) (fun x' => atom Y (Z (φ k)) x' σ) x₀ (L u)| ≤
        max B (B / Real.sqrt lam) *
          Real.sqrt (((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner x₀ (L u) (L u)) := by
      intro u
      have h1 := hGf 0 u
      have hz : mvfderiv 𝓘(ℝ, ℝ) (fun u => atom Y (Z (φ k)) (Ψ (σ, z)) u) (σ, z).1 (0 : ℝ) =
          0 := by exact ContinuousLinearMap.map_zero _
      rw [hz, zero_add, ← hLu, hθ] at h1
      rw [← h1]
      have h2 := (fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        atom Y (Z (φ k)) (Ψ q') q'.1) (σ, z)).le_opNorm ((0 : ℝ), u)
      rw [Real.norm_eq_abs] at h2
      have hn : ‖((0 : ℝ), u)‖ = ‖u‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      rw [hn] at h2
      set g2 := ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner x₀ (L u) (L u) with hg2
      have hsq : Real.sqrt lam * ‖u‖ ≤ Real.sqrt g2 := by
        rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hlam.le]
        exact Real.sqrt_le_sqrt (hlow u)
      have hu : ‖u‖ ≤ Real.sqrt g2 / Real.sqrt lam := by
        rw [le_div_iff₀ hsl0]
        linarith
      calc _ ≤ _ := h2
        _ ≤ B * (Real.sqrt g2 / Real.sqrt lam) :=
          mul_le_mul hDA hu (norm_nonneg _) hB0
        _ = B / Real.sqrt lam * Real.sqrt g2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB2 (Real.sqrt_nonneg _)
    intro v
    obtain ⟨u, hu⟩ := hsurj v
    have h := hkey u
    have hu' : L u = v := hu
    rw [hu'] at h
    exact h

/-! ## The glue -/

/-- **The chart algebra of an atom over (G-1), its row `C¹` and its read bounds** (generic; reused
by (KJ-Δ′)). -/
theorem limitRowAtomChartAlgebra_of_read
    (atom : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ)
    (hT : LimitRowAtomReadTransferStatement.{u} E) (hrow : LimitRowAtomRowC1.{u} E atom)
    (hread : LimitRowAtomChartReadC1Statement.{u} E atom) :
    LimitRowAtomChartAlgebraStatement.{u} E atom := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball h3
  exact hT atom hrow Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
    (hread Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball h3)

/-- **(KJ-g′) over (G-1), (G-2s) and (G-2b).** -/
theorem limitRowGradSqChartAlgebra_of_children
    (hT : LimitRowAtomReadTransferStatement.{u} E)
    (hs : SliceJetGradSqAtomRowC1Statement.{u} E)
    (hb : LimitRowGradSqChartReadC1Statement.{u} E) :
    LimitRowGradSqChartAlgebraStatement.{u} E :=
  limitRowAtomChartAlgebra_of_read sliceJetGradSqAtom hT hs hb

/-- **(KJ-g′) over (G-2s) and (G-2b) alone.** -/
theorem limitRowGradSqChartAlgebra_of_gradSqChildren
    (hs : SliceJetGradSqAtomRowC1Statement.{u} E)
    (hb : LimitRowGradSqChartReadC1Statement.{u} E) :
    LimitRowGradSqChartAlgebraStatement.{u} E :=
  limitRowGradSqChartAlgebra_of_children limitRowAtomReadTransfer hs hb

end RicciFlow.Bamler.Structure
