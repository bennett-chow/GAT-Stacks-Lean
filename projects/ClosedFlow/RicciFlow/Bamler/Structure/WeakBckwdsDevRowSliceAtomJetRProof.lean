/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceLocalC1Split
import RicciFlow.Bamler.Structure.LimitRowBackwardBallChartCaptureProof

/-! # The scalar-curvature atom jet over two jet bounds on compacta

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence`
(Theorem 9.31).

`weakBckwdsDevRowSliceAtomJetScalar'_of_children` proves the atom instance
`WeakBckwdsDevRowSliceAtomJetStatement' sliceJetScalarAtom` (`WeakBckwdsDevRowSliceLocalC1Split`)
over two generic children (both **open**), the scalar analogues of
`LimitRowKernelJetOnCompactStatement`:

* `LimitRowScalarSpaceJetOnCompactStatement`: on a compact `Q ⊆ ℛ*`, eventually `|R| ≤ B` and
  `|d_x R(v)| ≤ B |v|_g` at the glued points `Dg.map k θ`, `θ ∈ Q`, at time `T + t(θ)`;
* `LimitRowScalarTimeJetOnCompactStatement`: there, eventually
  `|∂_u R(Dg.map k θ, T + u)|_{u = t(θ)}| ≤ B` (row time derivative at a fixed row point).

Proved here, with no further input:

* `LimitRow.scalar_contMDiffOn`: `R` is jointly smooth on `[start, T] × M` (the row metric is
  locally smooth there);
* `LimitRow.sliceJetScalarAtom_contMDiff`, `LimitRow.sliceJetScalarAtom_hasDerivAt`: the slice
  is `C¹` in space at slab times in `[start - T, 0]`, and differentiable in time at slab times in
  `(start - T, 0)`;
* the assembly: glued maps (`limitRowSlab_nonempty_mapsAlong''`), the capture of `p m` in a chart
  piece `Q ⊆ ℛ*` (`limitRowSliceChartCaptureAtRegular`), the backward ball capture (proved,
  `limitRowBackwardBallChartCapture`) and the two children on `Q`;
* the corollary `weakBckwdsDevRowSliceScalarLocalLip'_of_scalarJets` (hDevWA `hLipScalar`) over
  the same two children.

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

/-! ## Smoothness of the scalar curvature of a row -/

namespace LimitRow

variable {Y : ℝ}

/-- The scalar curvature of a limit row is jointly smooth on the closed slab `[start, T] × M`. -/
theorem scalar_contMDiffOn (Z : LimitRow.{u} E Y) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × Z.M => metricScalarAt (Z.S.base.metric q.1) q.2)
      (Icc (splittingStart Z.T Z.tolerance 1) Z.T ×ˢ univ) :=
  RicciFlow.Geometry.Operator.contMDiffOn_scalar_of_joint_metric_normed _
    Z.locallySmooth.contMDiffOn

/-- The slice `x ↦ R(x, T + σ)` is `C¹` for `T + σ ∈ [start, T]`. -/
theorem sliceJetScalarAtom_contMDiff (Z : LimitRow.{u} E Y) {σ : ℝ}
    (hσ : Z.T + σ ∈ Icc (splittingStart Z.T Z.tolerance 1) Z.T) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (fun x => sliceJetScalarAtom Y Z x σ) :=
  (Z.scalar_contMDiffOn.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨hσ, mem_univ x⟩)).of_le (by simp)

/-- `u ↦ R(x, T + u)` is differentiable at `σ` for `T + σ ∈ (start, T)`. -/
theorem sliceJetScalarAtom_hasDerivAt (Z : LimitRow.{u} E Y) (x : Z.M) {σ : ℝ}
    (hσ : Z.T + σ ∈ Ioo (splittingStart Z.T Z.tolerance 1) Z.T) :
    HasDerivAt (fun u => sliceJetScalarAtom Y Z x u)
      (deriv (fun u => sliceJetScalarAtom Y Z x u) σ) σ := by
  have hmem : Icc (splittingStart Z.T Z.tolerance 1) Z.T ×ˢ (univ : Set Z.M) ∈
      𝓝 (Z.T + σ, x) :=
    prod_mem_nhds (Icc_mem_nhds hσ.1 hσ.2) univ_mem
  have h1 := Z.scalar_contMDiffOn.contMDiffAt hmem
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun u : ℝ => ((Z.T + u, x) : ℝ × Z.M)) σ :=
    ((contDiff_const.add contDiff_id).contMDiff.prodMk contMDiff_const).contMDiffAt
  have h3 := h1.comp σ h2
  have h4 : DifferentiableAt ℝ (fun u => sliceJetScalarAtom Y Z x u) σ :=
    (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt (by simp)
  exact h4.hasDerivAt

end LimitRow

/-! ## The children -/

variable (E) in
/-- **Child (R-space): the scalar curvature and its differential are bounded on compacta of
`ℛ*`.** For glued maps `Dg` along the whole sequence and a compact `Q ⊆ ℛ*` there is `B` with,
eventually in `k`, for every `θ ∈ Q` at `x = Dg.map k θ` and time `T + t(θ)`: `|R| ≤ B` and
`|d_x R(v)| ≤ B |v|_{g(T + t(θ))}`.

*Why true (route).* As for `LimitRowKernelJetOnCompactStatement`: cover `Q` by finitely many
compact chart pieces; `joint_metric` gives `C^∞` convergence of the pulled back metrics to a
non-degenerate limit, so their coordinate three-jets are eventually bounded and the Gram matrices
uniformly non-degenerate; `R` is a smooth function of the two-jet (`metricScalarAt_eq_scalarJet`)
and `dR` of the three-jet, and `|v|_g` is comparable with the coordinate norm.

*Refute check.* Static flat rows: `R = 0`, `dR = 0`. Shrinking round spheres
`g(t) = 2(n-1)(-t) g_{S^n}`: the limit point at the singular time is not in `ℛ*`, so a compact
`Q ⊆ ℛ*` has `t(θ) ≤ -δ < 0` and `R = n/(2(-t))` is bounded there. -/
def LimitRowScalarSpaceJetOnCompactStatement : Prop :=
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
      |metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + (θ.time : ℝ)))
          (Dg.map k θ)| ≤ B ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) (Dg.map k θ),
        |mvfderiv 𝓘(ℝ, E) (fun x' => metricScalarAt
          ((Z (φ k)).S.base.metric ((Z (φ k)).T + (θ.time : ℝ))) x') (Dg.map k θ) v| ≤
        B * Real.sqrt (((Z (φ k)).S.base.metric ((Z (φ k)).T + (θ.time : ℝ))).inner
          (Dg.map k θ) v v)

variable (E) in
/-- **Child (R-time): the row time derivative of the scalar curvature is bounded on compacta of
`ℛ*`.** For glued maps `Dg` along the whole sequence and a compact `Q ⊆ ℛ*` there is `B` with,
eventually in `k`, for every `θ ∈ Q`: `|∂_u R(Dg.map k θ, T + u)|_{u = t(θ)}| ≤ B` (the
derivative at a fixed row point; `deriv` is `0` where it does not exist).

*Why true (route).* On a row `∂_t R = ΔR + 2|Ric|²` (Ricci flow), a smooth function of the
coordinate four-jet of the metric; on the chart pieces of `Q` these jets converge (`joint_metric`)
to those of the non-degenerate limit, so they are eventually bounded. Alternatively: the pulled
back row time vector converges to `∂_𝔱` (`time_vector`) and `R ∘ Ψ_k` converges in `C^∞`.

*Refute check.* Static flat rows: `∂_t R = 0`. Shrinking spheres: `∂_t R = n/(2t²)`, bounded for
`t(θ) ≤ -δ < 0`, which holds on a compact `Q ⊆ ℛ*`. -/
def LimitRowScalarTimeJetOnCompactStatement : Prop :=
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
      |deriv (fun u => metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + u))
          (Dg.map k θ)) (θ.time : ℝ)| ≤ B

/-! ## The assembly -/

/-- **The `R` atom jet over (R-space) and (R-time).** See the module docstring. -/
theorem weakBckwdsDevRowSliceAtomJetScalar'_of_children
    (hRs : LimitRowScalarSpaceJetOnCompactStatement.{u} E)
    (hRt : LimitRowScalarTimeJetOnCompactStatement.{u} E) :
    WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetScalarAtom := by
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
  obtain ⟨B₁, hB₁⟩ := hRs (weakBckwdsDevSlabRows h L hξ hD) htol φ R C hlim M (-3) hlt hS hI
    hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' Q hQc hQs
  obtain ⟨B₂, hB₂⟩ := hRt (weakBckwdsDevSlabRows h L hξ hD) htol φ R C hlim M (-3) hlt hS hI
    hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' Q hQc hQs
  refine ⟨(max B₁ B₂).toNNReal, min ρ 1, lt_min hρ one_pos, ?_⟩
  have hB : max B₁ B₂ ≤ ((max B₁ B₂).toNNReal : ℝ) := Real.le_coe_toNNReal _
  have hB1 : B₁ ≤ ((max B₁ B₂).toNNReal : ℝ) := (le_max_left _ _).trans hB
  have hB2 : B₂ ≤ ((max B₁ B₂).toNNReal : ℝ) := (le_max_right _ _).trans hB
  filter_upwards [hball, hκ.tendsto_atTop.eventually hB₁, hκ.tendsto_atTop.eventually hB₂,
    hκ.tendsto_atTop.eventually_ge_atTop M] with m hm h1 h2 hMm
  intro σ hσ
  set Z := weakBckwdsDevSlabRows h L hξ hD (φ (κ m)) with hZ
  have hσ' : σ ∈ Icc (((z : R.flow.SpaceTime).time : ℝ) - ρ) ((z : R.flow.SpaceTime).time : ℝ) :=
    ⟨by linarith [hσ.1, min_le_left ρ 1], hσ.2⟩
  -- the slab time `T + σ` lies in the open smooth slab of the row
  have hshift : Z.shiftStart < -3 := by
    have := hlt (κ m - M)
    rwa [Nat.sub_add_cancel hMm] at this
  rw [LimitRow.shiftStart_eq] at hshift
  have hσIoo : Z.T + σ ∈ Ioo (splittingStart Z.T Z.tolerance 1) Z.T :=
    ⟨by linarith [hσ.1, min_le_right ρ 1, hz.1], by linarith [hσ.2, hz.2]⟩
  -- the captured point `p m` at time `σ`
  have hpp : riemannianEDistOf (Z.S.base.metric (Z.T + σ)) (p m) (p m) < ENNReal.ofReal ρ := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρ
  obtain ⟨θ, hθQ, hθt, hθp⟩ := hm σ hσ' (p m) hpp
  obtain ⟨k1, -⟩ := h1 θ hθQ
  have k2 := h2 θ hθQ
  rw [hθt, ← hθp] at k1 k2
  refine ⟨k1.trans hB1, ⟨_, Z.sliceJetScalarAtom_hasDerivAt (p m) hσIoo, k2.trans hB2⟩,
    Z.sliceJetScalarAtom_contMDiff (Ioo_subset_Icc_self hσIoo), fun x hx w => ?_⟩
  have hx' : riemannianEDistOf (Z.S.base.metric (Z.T + σ)) (p m) x < ENNReal.ofReal ρ :=
    lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (min_le_left ρ 1))
  obtain ⟨θ', hθ'Q, hθ't, hθ'x⟩ := hm σ hσ' x hx'
  obtain ⟨-, k3⟩ := h1 θ' hθ'Q
  subst hθ'x
  rw [hθ't] at k3
  exact (k3 w).trans (mul_le_mul_of_nonneg_right hB1 (Real.sqrt_nonneg _))

/-! ## The scalar Lip leaf -/

/-- **`τR` is locally `C¹`** over (R-space) and (R-time). -/
theorem weakBckwdsDevRowSliceScalarLocalC1'_of_scalarJets
    (hRs : LimitRowScalarSpaceJetOnCompactStatement.{u} E)
    (hRt : LimitRowScalarTimeJetOnCompactStatement.{u} E) :
    WeakBckwdsDevRowSliceQuantityLocalC1Statement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s) :=
  weakBckwdsDevRowSliceScalarLocalC1'_of_atom
    (weakBckwdsDevRowSliceAtomJetScalar'_of_children hRs hRt)

/-- **hDevWA `hLipScalar`** over (R-space) and (R-time). -/
theorem weakBckwdsDevRowSliceScalarLocalLip'_of_scalarJets
    (hRs : LimitRowScalarSpaceJetOnCompactStatement.{u} E)
    (hRt : LimitRowScalarTimeJetOnCompactStatement.{u} E) :
    WeakBckwdsDevRowSliceQuantityLocalLipStatement'.{u} E
      (fun _ Z x s => Z.sliceScalarDefect x s) :=
  weakBckwdsDevRowSliceScalarLocalLip'_of_C1
    (weakBckwdsDevRowSliceScalarLocalC1'_of_scalarJets hRs hRt)

end RicciFlow.Bamler.Structure
