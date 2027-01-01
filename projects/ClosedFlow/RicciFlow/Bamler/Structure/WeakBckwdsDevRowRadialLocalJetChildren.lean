/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialLocalC1Jet
import RicciFlow.Bamler.Structure.LimitRowSliceChartCaptureAtRegular
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabAlong2

/-! # The local jet bound (Sp-L-J′) over a backward ball capture and jet bounds on compacta

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound` (l.5827);
Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`).

`weakBckwdsDevRowRadialLocalJetBound'_of_children` proves the frozen child
`WeakBckwdsDevRowRadialLocalJetBoundStatement'` (`WeakBckwdsDevRowRadialLocalC1Jet.lean`) over
three named children (all **open**):

* `LimitRowBackwardBallChartCaptureStatement` (generic, geometric): after the proved capture
  `limitRowSliceChartCaptureAtRegular`, a fixed `ρ > 0` such that eventually every row point
  `x` with `d_{g(T + σ)}(p m, x) < ρ`, `σ ∈ [s m - ρ, s m]`, is `Dg.map (κ m) θ` with `θ ∈ Q`
  and `t(θ) = σ`;
* `LimitRowKernelJetOnCompactStatement` (generic, analytic): on a compact `Q ⊆ ℛ*` the pole
  kernel, its time rate `kernelRate` and its spatial differential are eventually bounded at the
  glued points `Dg.map k θ`, `θ ∈ Q`;
* `WeakBckwdsDevRowCoordJetOnCompactStatement'` (analytic): the same for the coordinates `yᵢ`,
  their slice Laplacians and differentials.

Proved here: the assembly. The glued maps come from the proved
`limitRowSlab_nonempty_mapsAlong''`, the chart piece `Q` and the capture of `p m` from the proved
`limitRowSliceChartCaptureAtRegular`, and the kernel floor `c₀ ≤ K` from the field
`density_lower` of the glued maps (at time shift `0`).

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is a binder of any
statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (J-ball): backward balls about captured points are captured.** For glued maps `Dg`
along the whole sequence, a regular chart `c` with an interior chart time `t₀ ∈ (w, 0)`, a
neighbourhood `V'` of `q₀` and `ε > 0` with `c(V' × [t₀ - ε, t₀ + ε]) ⊆ Q`, `Q ⊆ ℛ*` compact,
and row points `p m` with `s m → t₀` which are eventually `Dg.map (κ m) c(q', s m)` with `q'` in
any prescribed neighbourhood of `q₀`: there is `ρ > 0` such that eventually, for every
`σ ∈ [s m - ρ, s m]`, every row point `x` with `d_{g(T + σ)}(p m, x) < ρ` is `Dg.map (κ m) θ`
for some `θ ∈ Q` with `t(θ) = σ`.

*Why true (route).* Fix an atlas chart `c'` at `q₀` and a coordinate ball `B(w₀, 2r)` about
`(t₀, c' q₀)` in the chart region of `c(V' × [t₀ - ε, t₀ + ε])`. The worldline step
(`LimitRowSpacetimeMapsAlong'.chartField` with `iws_worldline_of_small_field`) moves
`p m = Ψ_m(s m, c' q'ₘ)` to `p m = Ψ_m(σ, z'ₘ)` with `|z'ₘ - c' q'ₘ| ≤ δ r / 3` for
`|σ - s m| ≤ r / 4`. The uniform coercivity `λ |v|² ≤ Ψ_m^σ* g(T + σ)(v, v)`
(`LimitRowSpacetimeMapsAlong'.chartLower`) and the injectivity of the slice maps on `U_m`
(`injOn`) show that a row path of `g(T + σ)`-length `< λ^{1/2} r / 2` from `Ψ_m(σ, z'ₘ)` lifts
to the coordinate ball of radius `r / 2` about `z'ₘ` (path lifting for a local diffeomorphism
between manifolds of equal dimension, `dim_eq`). Take `ρ < min (r / 4, λ^{1/2} r / 2)`.

*Refute check.* Static flat rows with `Dg` the identity: `Q` a closed product neighbourhood,
the backward ball of radius `ρ` is a Euclidean ball, inside `Q` for small `ρ`. The conclusion
fails if `Q` is only a slice (`ε = 0` is excluded) or if `t₀` is a top chart time (excluded by
`t₀ ∈ interior c.times`). -/
def LimitRowBackwardBallChartCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (w : ℝ),
    Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w))
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) (q₀ : c.Carrier) (t₀ : ℝ), t₀ ∈ interior c.times →
    t₀ ∈ Ioo w 0 → ∀ V' ∈ 𝓝 q₀, ∀ ε : ℝ, 0 < ε → ∀ Q : Set R.flow.SpaceTime, IsCompact Q →
    Q ⊆ limitRowStar Z φ R C M w hI hIn hcompat →
    (∀ q' ∈ V', ∀ (τ : ℝ) (hτ : τ ∈ c.times), |τ - t₀| ≤ ε →
      c.toSpaceTime (q', ⟨τ, hτ⟩) ∈ Q) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ m))).M),
    Tendsto s atTop (𝓝 t₀) →
    (∀ V ∈ 𝓝 q₀, ∀ᶠ m in atTop, ∃ q' ∈ V, ∃ hτ : s m ∈ c.times,
      p m = Dg.map (κ m) (c.toSpaceTime (q', ⟨s m, hτ⟩))) →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m in atTop, ∀ σ ∈ Icc (s m - ρ) (s m), ∀ x : (Z (φ (κ m))).M,
      riemannianEDistOf ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + σ)) (p m) x <
        ENNReal.ofReal ρ → ∃ θ ∈ Q, (θ.time : ℝ) = σ ∧ x = Dg.map (κ m) θ

variable (E) in
/-- **Child (J-kernel): the kernel jet is bounded on compacta of `ℛ*`.** For glued maps `Dg`
along the whole sequence and a compact `Q ⊆ ℛ*` there is `B` with, eventually in `k`, for every
`θ ∈ Q` at `x = Dg.map k θ` and slab time `t(θ)`: `K(p, T; x, T + t(θ)) ≤ B`,
`|kernelRate x t(θ)| ≤ B` and `|d_x K(p, T; ·, T + t(θ))(v)| ≤ B |v|_{g(T + t(θ))}`.

*Why true (route).* Cover `Q` by finitely many compact chart pieces. On each,
`density_joint` gives `C^∞` convergence of `K ∘ Ψ_k` in chart coordinates to the smooth limit
density, so its coordinate `C²` norms are eventually bounded; `joint_metric` gives `C^∞`
convergence of the pulled back metrics to a nondegenerate limit, hence two-sided bounds and
bounded Christoffel symbols. So `|dK|_g` and `|ΔK|` are bounded, and
`kernelRate = -ΔK - ½ tr(∂_t g) K` with `tr(∂_t g) = -2 scal` bounded by the curvature-radius
floor `radius_lower`.

*Refute check.* Static flat rows: `K` is a Gaussian, all quantities are bounded on compacta.
Not vacuous; the bound may depend on `Q` only through the existential. -/
def LimitRowKernelJetOnCompactStatement : Prop :=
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
      (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (Dg.map k θ) ((Z (φ k)).T + (θ.time : ℝ)) ≤ B ∧
      |(Z (φ k)).kernelRate (Dg.map k θ) (θ.time : ℝ)| ≤ B ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) (Dg.map k θ),
        |mvfderiv 𝓘(ℝ, E) (fun x' => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T x'
          ((Z (φ k)).T + (θ.time : ℝ))) (Dg.map k θ) v| ≤
        B * Real.sqrt (((Z (φ k)).S.base.metric ((Z (φ k)).T + (θ.time : ℝ))).inner
          (Dg.map k θ) v v)

variable (E) in
/-- **Child (J-coord): the coordinate jet is bounded on compacta of `ℛ*`.** In the situation of
`WeakBckwdsDevRowRadialLocalJetBoundStatement'`, for glued maps `Dg` along the whole sequence
and a compact `Q ⊆ ℛ*` there is `B` with, eventually in `k`, for every `θ ∈ Q` at
`x = Dg.map k θ` and time `T + t(θ)` and every `i`: `|yᵢ| ≤ B`, `|Δyᵢ| ≤ B` and
`|d_x yᵢ(v)| ≤ B |v|_{g(T + t(θ))}`.

*Why true (route).* The strong splitting maps have conjugate mean `0` and integrated gradient
Gram error `≤ εᵢ` (`IsStrongSplittingMap.mean`, `.gram`), so the Poincaré inequality for the
conjugate heat kernel measure bounds `∫ yᵢ² dν_t` uniformly at the slab times; the kernel floor
(`density_lower`) turns this into an `L²` bound on chart pieces of `Q`, and the `yᵢ` solve the
heat equation (`WeakBckwdsRowHyps.heat`) on parabolic neighbourhoods of uniformly controlled
geometry (`joint_metric`, `radius_lower`); parabolic interior estimates bound `yᵢ`, `dyᵢ` and
`Δyᵢ = ∂_t yᵢ` on `Q`.

*Refute check.* Static flat cone rows `C(S¹_L) × ℝⁿ⁻²`: `yᵢ` are the linear coordinates, with
`Δyᵢ = 0` and `|dyᵢ| = 1`, bounded on compacta. Without the mean normalization a shift by
constants `cᵢ → ∞` would break `|yᵢ| ≤ B`; the normalization is part of `h.split`. -/
def WeakBckwdsDevRowCoordJetOnCompactStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3) o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
    (Dg : LimitRowSpacetimeMapsAlong' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
      hcompat id)
    (Q : Set R.flow.SpaceTime), IsCompact Q →
    Q ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat →
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ θ ∈ Q, ∀ i,
      |y (L.subsequence (ξ (φ k))) i
          ((weakBckwdsDevSlabRows h L hξ hD (φ k)).T + (θ.time : ℝ)) (Dg.map k θ)| ≤ B ∧
        |sliceLaplacian (weakBckwdsDevSlabRows h L hξ hD (φ k)).S.base.metric
          ((weakBckwdsDevSlabRows h L hξ hD (φ k)).T + (θ.time : ℝ))
          (y (L.subsequence (ξ (φ k))) i
            ((weakBckwdsDevSlabRows h L hξ hD (φ k)).T + (θ.time : ℝ))) (Dg.map k θ)| ≤ B ∧
        ∀ v : TangentSpace 𝓘(ℝ, E) (Dg.map k θ),
          |mvfderiv 𝓘(ℝ, E) (y (L.subsequence (ξ (φ k))) i
            ((weakBckwdsDevSlabRows h L hξ hD (φ k)).T + (θ.time : ℝ))) (Dg.map k θ) v| ≤
          B * Real.sqrt (((weakBckwdsDevSlabRows h L hξ hD (φ k)).S.base.metric
            ((weakBckwdsDevSlabRows h L hξ hD (φ k)).T + (θ.time : ℝ))).inner
              (Dg.map k θ) v v)

/-! ## The assembly -/

/-- **(Sp-L-J′) over the backward ball capture and the jet bounds on compacta.** See the module
docstring. -/
theorem weakBckwdsDevRowRadialLocalJetBound'_of_children
    (hA : LimitRowBackwardBallChartCaptureStatement.{u} E)
    (hK : LimitRowKernelJetOnCompactStatement.{u} E)
    (hY : WeakBckwdsDevRowCoordJetOnCompactStatement'.{u} E) :
    WeakBckwdsDevRowRadialLocalJetBoundStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS t₂ ht₂ z hz hzt κ s p hκ
    hconv
  have htol := (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨Dg⟩ := limitRowSlab_nonempty_mapsAlong'' htol hlim hlt hS hI hIn hcompat
  have hzw : (z.time : ℝ) ∈ Ioo (-3 : ℝ) 0 := ⟨hzt.1, hzt.2.trans_lt ht₂⟩
  obtain ⟨c, q₀, ht₀, -, V', hV', ε', hε', Q, hQc, hQs, -, hVQ, hcap⟩ :=
    limitRowSliceChartCaptureAtRegular htol hlim hS hI hIn hcompat Dg hz hzw hκ hconv
  have hs : Tendsto s atTop (𝓝 (z.time : ℝ)) := hconv.tendsto_time
  obtain ⟨ρ, hρ, hball⟩ := hA (weakBckwdsDevSlabRows h L hξ hD) htol φ R C hlim M (-3) hS hI
    hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c q₀ (z.time : ℝ) ht₀ hzw V' hV' ε' hε' Q
    hQc hQs hVQ κ hκ s p hs hcap
  obtain ⟨B₁, hB₁⟩ := hK (weakBckwdsDevSlabRows h L hξ hD) htol φ R C hlim M (-3) hlt hS hI hIn
    hcompat Dg.toLimitRowSpacetimeMapsAlong' Q hQc hQs
  obtain ⟨B₂, hB₂⟩ := hY n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' Q hQc hQs
  obtain ⟨η, hη, c₀, hc₀, hfl⟩ := Dg.density_lower Q hQc hQs
  refine ⟨max B₁ B₂, c₀, ρ, hc₀, hρ, ?_⟩
  filter_upwards [hball, hκ.tendsto_atTop.eventually hB₁, hκ.tendsto_atTop.eventually hB₂,
    hκ.tendsto_atTop.eventually hfl] with m hm h1 h2 h3
  intro σ hσ x hx
  obtain ⟨θ, hθQ, hθt, rfl⟩ := hm σ hσ x hx
  subst hθt
  obtain ⟨k1, k2, k3⟩ := h1 θ hθQ
  have k0 := h3 0 ⟨by linarith, hη.le⟩ θ hθQ
  rw [add_zero] at k0
  have hB1 : B₁ ≤ max B₁ B₂ := le_max_left _ _
  have hB2 : B₂ ≤ max B₁ B₂ := le_max_right _ _
  refine ⟨k0, k1.trans hB1, k2.trans hB1, fun v => (k3 v).trans
    (mul_le_mul_of_nonneg_right hB1 (Real.sqrt_nonneg _)), fun i => ?_⟩
  obtain ⟨j1, j2, j3⟩ := h2 θ hθQ i
  exact ⟨j1.trans hB2, j2.trans hB2, fun v => (j3 v).trans
    (mul_le_mul_of_nonneg_right hB2 (Real.sqrt_nonneg _))⟩

end RicciFlow.Bamler.Structure
