/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceAtomJetRProof

/-! # The three kernel-potential atom jets over one shared jet bound on compacta

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2008.09298v2 (`synthflow31-arxiv-2.tex`), Theorem 9.31
(`Thm_smooth_convergence`: `joint_metric`, `time_vector`, `density_joint`, `density_lower`).

`weakBckwdsDevRowLocalJetBoundC3'_of_children` proves the shared child
`WeakBckwdsDevRowLocalJetBoundC3Statement'` (`WeakBckwdsDevRowSliceLocalC1Split.lean`) over

* the two scalar children of the proved `R` atom (`WeakBckwdsDevRowSliceAtomJetRProof.lean`):
  `LimitRowScalarSpaceJetOnCompactStatement`, `LimitRowScalarTimeJetOnCompactStatement`;
* ONE shared child (K-J), `LimitRowPotentialJetOnCompactStatement` (**open**): on a compact
  `Q ⊆ ℛ*`, eventually in `k`, at the glued points `x = Dg.map k θ`, `θ ∈ Q`, at slab time
  `t(θ)`, the three kernel-potential atoms `f`, `|∇f|²`, `Δf` (`f = -log K - (n/2) log(4π(-u))`
  the potential of the pole) satisfy one pointwise `C¹` jet bound `LimitRowAtomJetAt`: value,
  time derivative (which exists), global `C¹` in space at that time, and the spatial differential
  in the norm of `g(T + t(θ))`.

Proved here, with no further input: the generic assembly
`weakBckwdsDevRowSliceAtomJet'_of_onCompact` (any atom: the jet bound on compacta of `ℛ*` gives the
slice atom jet bound `WeakBckwdsDevRowSliceAtomJetStatement'`), through the proved glued maps
(`limitRowSlab_nonempty_mapsAlong''`), the capture of `p m` in a chart piece `Q ⊆ ℛ*`
(`limitRowSliceChartCaptureAtRegular`) and the proved backward ball capture
(`limitRowBackwardBallChartCapture`); the projections of (K-J) to the three atoms; and the
corollaries for the three hDevWA local `C¹`/Lip leaves.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is a binder of any
statement here.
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

/-! ## The pointwise atom jet -/

/-- **The `C¹` jet bound of an atom at one row point and slab time**: `|a(x, σ)| ≤ B`,
`u ↦ a(x, u)` has a derivative at `σ` of size `≤ B`, `a(·, σ)` is `C¹` on the row manifold and
`|d_x a(·, σ)(v)| ≤ B |v|_{g(T + σ)}`. -/
def LimitRowAtomJetAt {Y : ℝ} (Z : LimitRow.{u} E Y) (a : Z.M → ℝ → ℝ) (x : Z.M) (σ B : ℝ) :
    Prop :=
  |a x σ| ≤ B ∧ (∃ d : ℝ, HasDerivAt (fun u => a x u) d σ ∧ |d| ≤ B) ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (fun x' => a x' σ) ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) x,
      |mvfderiv 𝓘(ℝ, E) (fun x' => a x' σ) x v| ≤
        B * Real.sqrt ((Z.S.base.metric (Z.T + σ)).inner x v v)

/-! ## The children -/

variable (E) in
/-- **Generic: the jet bound of one atom on compacta of `ℛ*`.** For glued maps `Dg` along the
whole sequence and a compact `Q ⊆ ℛ*` there is `B` with, eventually in `k`, for every `θ ∈ Q`,
the jet bound `LimitRowAtomJetAt` of `a` at `Dg.map k θ` and slab time `t(θ)`. -/
def LimitRowSliceAtomJetOnCompactStatement
    (a : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (w : ℝ),
    (∀ k, (Z (φ (k + M))).shiftStart < w) →
    Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w))
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (Q : Set R.flow.SpaceTime), IsCompact Q → Q ⊆ limitRowStar Z φ R C M w hI hIn hcompat →
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ θ ∈ Q,
      LimitRowAtomJetAt (Z (φ k)) (a Y (Z (φ k))) (Dg.map k θ) (θ.time : ℝ) B

variable (E) in
/-- **Child (K-J): the jet of the kernel potential is bounded on compacta of `ℛ*`.** For glued
maps `Dg` along the whole sequence and a compact `Q ⊆ ℛ*` there is `B` with, eventually in `k`,
for every `θ ∈ Q` at `x = Dg.map k θ` and slab time `t(θ)`: the three atoms
`f = -log K(p, T; ·, T + u) - (n/2) log(4π(-u))` (`sliceJetPotentialAtom`), `|∇f|²`
(`sliceJetGradSqAtom`) and `Δf` (`sliceJetLaplacianAtom`) satisfy the pointwise jet bound
`LimitRowAtomJetAt` with the same `B`.

*Why true (route).* `Q ⊆ ℛ*` is compact and `ℛ*` lies at window times in `(w, 0)`
(`limitRowStar`), so `t(θ) ≤ -δ < 0` on `Q`: the slab times `T + t(θ)` lie in the open smooth slab
before the pole time, where `K > 0` is smooth (`IsEvolvingHeatKernel`), so `f`, `|∇f|²`, `Δf`
are smooth in space-time (`kernelPotential_contMDiffOn_earlier`, `normGradSqFun_contMDiff`,
`contMDiff_laplacian_leviCivita`): the derivative in `u` exists and `a(·, σ)` is `C¹`. Cover `Q`
by finitely many compact chart pieces; there `density_joint` gives `C^∞` convergence of the chart
reads of `K` to the smooth limit density, `density_lower` a floor `K ≥ c₀ > 0`, and
`joint_metric` / `time_vector` `C^∞` convergence of the pulled back metrics and time vector to a
non-degenerate limit. So the chart three-jets of `K`, `K⁻¹`, `g`, `g⁻¹` (and one time derivative
of the two-jets) are eventually bounded on the pieces; `f = -log K - (n/2) log(4π(-u))`,
`|∇f|² = |∇K|²/K²`, `Δf = |∇K|²/K² - ΔK/K` and their first space-time derivatives are
polynomials in these jets, `K⁻¹`, `log K` and `log(-u)`, `(-u)⁻¹` with `-u ≥ δ`; and `|v|_g` is
comparable with the coordinate norm. This is the proved `limitRowKernelJetOnCompact` (kernel
value, rate and differential) two orders higher, with the floor of `density_lower`.

*Refute check.* Static flat rows `ℝⁿ` with the Gaussian pole: `f = |x|²/(4τ)`,
`|∇f|² = |x|²/(4τ²)`, `Δf = n/(2τ)`, `τ = -u`; on `τ ≥ δ` and `|x|` bounded (glued points of a
compact `Q`) all three, `∂_τ` of them and their differentials (`x/(2τ)`, `x/(2τ²)`, `0`) are
bounded. The bound fails as `τ → 0`, which `Q ⊆ ℛ*` compact excludes. -/
def LimitRowPotentialJetOnCompactStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (w : ℝ),
    (∀ k, (Z (φ (k + M))).shiftStart < w) →
    Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w))
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (Q : Set R.flow.SpaceTime), IsCompact Q → Q ⊆ limitRowStar Z φ R C M w hI hIn hcompat →
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ θ ∈ Q,
      LimitRowAtomJetAt (Z (φ k)) (sliceJetPotentialAtom Y (Z (φ k))) (Dg.map k θ)
          (θ.time : ℝ) B ∧
        LimitRowAtomJetAt (Z (φ k)) (sliceJetGradSqAtom Y (Z (φ k))) (Dg.map k θ)
          (θ.time : ℝ) B ∧
        LimitRowAtomJetAt (Z (φ k)) (sliceJetLaplacianAtom Y (Z (φ k))) (Dg.map k θ)
          (θ.time : ℝ) B

/-! ## The generic assembly -/

/-- **The slice atom jet bound from the jet bound on compacta of `ℛ*`**, for any atom. -/
theorem weakBckwdsDevRowSliceAtomJet'_of_onCompact
    (a : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ)
    (ha : LimitRowSliceAtomJetOnCompactStatement.{u} E a) :
    WeakBckwdsDevRowSliceAtomJetStatement'.{u} E a := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS _ _ _ z hz κ p hκ hconv
  have htol := (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨Dg⟩ := limitRowSlab_nonempty_mapsAlong'' htol hlim hlt hS hI hIn hcompat
  have hzw : ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 : ℝ) 0 :=
    ⟨by linarith [hz.1], hz.2⟩
  obtain ⟨c, q₀, ht₀, -, V', hV', ε', hε', Q, hQc, hQs, -, hVQ, hcap⟩ :=
    limitRowSliceChartCaptureAtRegular htol hlim hS hI hIn hcompat Dg z.2 hzw hκ hconv
  obtain ⟨ρ, hρ, hball⟩ := limitRowBackwardBallChartCapture (weakBckwdsDevSlabRows h L hξ hD)
    htol φ R C hlim M (-3) hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c q₀
    ((z : R.flow.SpaceTime).time : ℝ) ht₀ hzw V' hV' ε' hε' Q hQc hQs hVQ κ hκ
    (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p tendsto_const_nhds hcap
  obtain ⟨B, hB⟩ := ha (weakBckwdsDevSlabRows h L hξ hD) htol φ R C hlim M (-3) hlt hS hI
    hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' Q hQc hQs
  refine ⟨B.toNNReal, min ρ 1, lt_min hρ one_pos, ?_⟩
  have hB' : B ≤ (B.toNNReal : ℝ) := Real.le_coe_toNNReal _
  filter_upwards [hball, hκ.tendsto_atTop.eventually hB] with m hm h1
  intro σ hσ
  have hσ' : σ ∈ Icc (((z : R.flow.SpaceTime).time : ℝ) - ρ) ((z : R.flow.SpaceTime).time : ℝ) :=
    ⟨by linarith [hσ.1, min_le_left ρ 1], hσ.2⟩
  -- the captured point `p m` at time `σ`
  have hpp : riemannianEDistOf ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
      ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ)) (p m) (p m) < ENNReal.ofReal ρ := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρ
  obtain ⟨θ, hθQ, hθt, hθp⟩ := hm σ hσ' (p m) hpp
  obtain ⟨k0, ⟨d, hd, hdB⟩, k1, -⟩ := h1 θ hθQ
  rw [hθt, ← hθp] at k0 hd
  rw [hθt] at k1
  refine ⟨k0.trans hB', ⟨d, hd, hdB.trans hB'⟩, k1, fun x hx w => ?_⟩
  have hx' : riemannianEDistOf ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
      ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ)) (p m) x < ENNReal.ofReal ρ :=
    lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (min_le_left ρ 1))
  obtain ⟨θ', hθ'Q, hθ't, hθ'x⟩ := hm σ hσ' x hx'
  obtain ⟨-, -, -, k3⟩ := h1 θ' hθ'Q
  subst hθ'x
  rw [hθ't] at k3
  exact (k3 w).trans (mul_le_mul_of_nonneg_right hB' (Real.sqrt_nonneg _))

/-! ## The three kernel atoms from (K-J) -/

/-- (K-J) gives the jet bound of `f` on compacta. -/
theorem limitRowSliceAtomJetOnCompact_potential
    (hK : LimitRowPotentialJetOnCompactStatement.{u} E) :
    LimitRowSliceAtomJetOnCompactStatement.{u} E sliceJetPotentialAtom := by
  intro _ Y Z htol φ R C hlim M w hlt hS hI hIn hcompat Dg Q hQc hQs
  obtain ⟨B, hB⟩ := hK Z htol φ R C hlim M w hlt hS hI hIn hcompat Dg Q hQc hQs
  exact ⟨B, hB.mono fun _ hk θ hθ => (hk θ hθ).1⟩

/-- (K-J) gives the jet bound of `|∇f|²` on compacta. -/
theorem limitRowSliceAtomJetOnCompact_gradSq
    (hK : LimitRowPotentialJetOnCompactStatement.{u} E) :
    LimitRowSliceAtomJetOnCompactStatement.{u} E sliceJetGradSqAtom := by
  intro _ Y Z htol φ R C hlim M w hlt hS hI hIn hcompat Dg Q hQc hQs
  obtain ⟨B, hB⟩ := hK Z htol φ R C hlim M w hlt hS hI hIn hcompat Dg Q hQc hQs
  exact ⟨B, hB.mono fun _ hk θ hθ => (hk θ hθ).2.1⟩

/-- (K-J) gives the jet bound of `Δf` on compacta. -/
theorem limitRowSliceAtomJetOnCompact_laplacian
    (hK : LimitRowPotentialJetOnCompactStatement.{u} E) :
    LimitRowSliceAtomJetOnCompactStatement.{u} E sliceJetLaplacianAtom := by
  intro _ Y Z htol φ R C hlim M w hlt hS hI hIn hcompat Dg Q hQc hQs
  obtain ⟨B, hB⟩ := hK Z htol φ R C hlim M w hlt hS hI hIn hcompat Dg Q hQc hQs
  exact ⟨B, hB.mono fun _ hk θ hθ => (hk θ hθ).2.2⟩

/-! ## The glue -/

/-- **(J) over the two scalar children and (K-J).** -/
theorem weakBckwdsDevRowLocalJetBoundC3'_of_children
    (hRs : LimitRowScalarSpaceJetOnCompactStatement.{u} E)
    (hRt : LimitRowScalarTimeJetOnCompactStatement.{u} E)
    (hK : LimitRowPotentialJetOnCompactStatement.{u} E) :
    WeakBckwdsDevRowLocalJetBoundC3Statement'.{u} E :=
  ⟨weakBckwdsDevRowSliceAtomJetScalar'_of_children hRs hRt,
    weakBckwdsDevRowSliceAtomJet'_of_onCompact _ (limitRowSliceAtomJetOnCompact_laplacian hK),
    weakBckwdsDevRowSliceAtomJet'_of_onCompact _ (limitRowSliceAtomJetOnCompact_gradSq hK),
    weakBckwdsDevRowSliceAtomJet'_of_onCompact _ (limitRowSliceAtomJetOnCompact_potential hK)⟩

/-- **The three hDevWA Lip leaves over the two scalar children and (K-J).** -/
theorem weakBckwdsDevRowSliceLocalLip'_of_potentialJet
    (hRs : LimitRowScalarSpaceJetOnCompactStatement.{u} E)
    (hRt : LimitRowScalarTimeJetOnCompactStatement.{u} E)
    (hK : LimitRowPotentialJetOnCompactStatement.{u} E) :
    WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
        (fun _ Z x s => Z.sliceScalarDefect x s) ∧
      WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
        (fun _ Z x s => Z.sliceTraceDefect x s) ∧
      WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
        (fun _ Z x s => Z.sliceBracketDefect x s) :=
  weakBckwdsDevRowSliceLocalLip'_of_jet (weakBckwdsDevRowLocalJetBoundC3'_of_children hRs hRt hK)

end RicciFlow.Bamler.Structure
