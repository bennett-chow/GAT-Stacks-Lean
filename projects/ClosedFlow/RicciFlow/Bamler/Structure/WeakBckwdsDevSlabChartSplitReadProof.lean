/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabChartSplitSubseqProof

/-! # (Q2a): a bounded, equicontinuous, capturing chart reading of the splitting coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199. Bamler II Theorem 9.31 (`Thm_smooth_convergence`, (a) and (c)).

J668's (Q2a) `WeakBckwdsDevSlabChartSplitReadStatement` asks for a reading `g k a x` of the
splitting coordinates at chart points that is eventually bounded and eventually equicontinuous at
every chart point, and captures the coordinates at every point sequence converging within `Cr`
to `c(x, s∞)`. The reading is

  `g k a x = yₐ(Φₖ(c(x, s∞)), Tₖ + s∞)`,

with `Φₖ = Dg.map k` the glued maps of Bamler II Theorem 9.31 along the whole sequence **tied to
the convergence `Cr`** (`LimitRowSpacetimeMapsAlong''`, field `point_tendsto`, Theorem 9.31(c)).

The tie matters: the maps of `limitRowSmoothConvergenceAlong'` (`LimitRowSpacetimeMaps'`) carry
no clause relating them to `Cr`. Every clause they do carry (metric, time vector, density and
kernel convergence) is preserved by precomposing with a time-preserving isometry of the limit
fixing the singleton slice, e.g. a rotation of the `ℝ^{n-2}` factor of a split static limit; such
a rotation moves `yₐ ∘ Φₖ`, so capture cannot follow from those maps alone. The tied maps are
produced here from the proved `limitRowSpacetimeWholeSequence'` over the proved
`limitRowGlueMapsCoreTendsto'` and `limitRowGlueFloorsWorldline`
(`weakBckwdsDevSlab_nonempty_mapsAlong''`, the general-window form of the proved
`limitRowSlab_nonempty_mapsAlong''`).

Split (both children over one fixed choice `Dg`, window `(s∞ - 1, 0)`):

* (Q2a-bd) `WeakBckwdsDevSlabChartSplitReadBoundStatement`: the reading is eventually bounded and
  eventually equicontinuous at every chart point.
* (Q2a-cap) `WeakBckwdsDevSlabChartSplitReadCaptureStatement`: the reading captures the
  coordinates at points converging within `Cr` to `c(x, s∞)`.
* Glue `weakBckwdsDevSlabChartSplitRead_of_children` (PROVED).

Guard: no `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, `Lem_tdrrm` (g) statement, SC,
SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo` or `CurvBall` lemma,
`Box216BridgeTransport`, hDevWA, spine box, `d_s|ℛ = d_g`, single-circle link or time-shift
invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open TopologicalSpace (Opens)
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The tied glued maps on a general window -/

/-- **The glued maps along the whole sequence, tied to the convergence, on a window `(a, 0)`.**
The proof of the proved `limitRowSlab_nonempty_mapsAlong''` (stated there for `a = -3`) for a
general window: `limitRowSpacetimeWholeSequence'` over `limitRowSpacetimeGlueAlongTendsto_of_core`
with the proved `limitRowGlueMapsCoreTendsto'` and `limitRowGlueFloorsWorldline`. -/
theorem weakBckwdsDevSlab_nonempty_mapsAlong'' [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hlim : IsLimitRowSlabLimit Z φ R C) {M : ℕ} {a : ℝ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) :
    Nonempty (LimitRowSpacetimeMapsAlong'' Z φ R C M a hI hIn hcompat id) := by
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  exact limitRowSpacetimeWholeSequence' (E := E) Y Z htol φ R C hlim a M hlt hS hI hIn
    hcompat fun σ hσ' => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y Z htol φ R C hlim a M hlt hS hI hIn hcompat σ
        hσ'
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩

/-! ## The reading -/

/-- **The chart reading of the splitting coordinates** through tied glued maps `Dg`:
`g k a x = yₐ(Φₖ(c(x, s∞)), Tₖ + s∞)`, `Φₖ = Dg.map k` (arbitrary off the domain `U_k`, which
eventually contains every compact subset of the chart slice). -/
def weakBckwdsDevSlabChartSplitRead [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M} {h : WeakBckwdsRowHyps n Y X D ε y U ψ}
    {t : ℕ → ℝ} {L : SplitConeLimitGen n (n - 2) 1 X y t} {ξ : ℕ → ℕ} {hξ : StrictMono ξ}
    {hD : ∀ j, 1 < D (L.subsequence (ξ j))} {κ₀ : ℕ → ℕ}
    {Rl : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {aw : ℝ}
    {hI : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw)}
    (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw hI hIn
      hcompat id)
    (c : Rl.flow.RegularChart) {slim : ℝ} (hslim : slim ∈ c.times) :
    ℕ → Fin (n - 2) → c.Carrier → ℝ :=
  fun k a x => y (L.subsequence (ξ (κ₀ k))) a
    ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + slim)
    (Dg.map k (c.toSpaceTime (x, ⟨slim, hslim⟩)))

/-! ## The children -/

variable (E) in
/-- **(Q2a-bd) The reading is eventually bounded and eventually equicontinuous at every chart
point** (Bamler III, proof of `Lem_weak_bckwds_pseudo`, l.7186–7199; Bamler II Theorem 9.31(a)).
For tied glued maps `Dg` on a window `(a, 0)` with `a < s∞`, at every chart point `x` the reading
`g k j x = yⱼ(Φₖ(c(x, s∞)), Tₖ + s∞)` is eventually bounded in `k`, and the `g k j` are eventually
equicontinuous at `x`.

*Why true.* `r = 1` and `εᵢ → 0`, so the splitting band `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]` and the heat window
`[Tᵢ - Dᵢ, Tᵢ]` eventually contain `[Tᵢ - 132, Tᵢ - 1/2]`. `IsStrongSplittingMap` gives conjugate
mean `0` at every band time and time-integrated Gram error `≤ εᵢ`; `∫|∇yⱼ|² dν_t` is
nondecreasing in `t` for heat solutions (`d/dt ∫|∇u|² dν = -2∫|∇²u|² dν`), hence `≤ 1 + o(1)` at
times `Tᵢ + s`, `s ∈ [-132, -1/2]`; the Poincaré inequality of the conjugate kernel measure gives
`∫ yⱼ² dν_{Tᵢ+s} ≤ 2·132·(1 + o(1))`. `c(x, s∞) ∈ ℛ = ℛ*` (open), so a compact space-time
neighbourhood `K` of it lies in `Dg.domain k` eventually (`Dg.exhausts`), with a curvature-radius
floor (`Dg.radius_lower`), a kernel floor (`Dg.density_lower`) and `C⁰` metric convergence
(`Dg.joint_metric`); hence `yⱼ ∘ Φₖ` is bounded in `L²` of `Φₖ(K)` uniformly, and interior parabolic
estimates for the heat equation bound `yⱼ`, `∇yⱼ` uniformly on a smaller neighbourhood. The
gradient bound and the almost isometry of `Φₖ(·, s∞)` give equi-Lipschitz in the chart metric.
Size: 120–180. Next split: (bd-L²) the uniform `L²(ν)` bound at times `Tᵢ + s` (50–80);
(bd-loc) interior parabolic `C¹` bound on `Φₖ(K)` from the floors (80–120). -/
def WeakBckwdsDevSlabChartSplitReadBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∀ (aw : ℝ) (M : ℕ), aw < slim →
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (k + M))).shiftStart < aw) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw)
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw)
      (∅ ∩ Ioo aw 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o,
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.OrdConnected)
    (hIn : ∀ o,
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.Nontrivial)
    (hcompat : RegularPartsCompatible
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw))
    (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw hI hIn
      hcompat id),
    (∀ a x, ∃ B : ℝ, ∀ᶠ k in atTop, |weakBckwdsDevSlabChartSplitRead Dg c hslim k a x| ≤ B) ∧
    ∀ a x, ∀ η > 0, ∃ V ∈ 𝓝 x, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ V,
      |weakBckwdsDevSlabChartSplitRead Dg c hslim k a z -
        weakBckwdsDevSlabChartSplitRead Dg c hslim k a x| < η

variable (E) in
/-- **(Q2a-cap) The reading captures the coordinates at converging points** (Bamler III, proof
of `Lem_weak_bckwds_pseudo`, l.7186–7199; Bamler II Theorem 9.31(c)). For tied glued maps `Dg`
on a window `(a, 0)` with `a < s∞`, for every subsequence `σ` and points `pₘ` at shifted times
`sₘ → s∞` converging within `Cr` (along `σ`) to `c(x, s∞)`,
`yⱼ(pₘ, T + sₘ) - g (σ m) j x → 0`.

*Why true.* `c(x, s∞) ∈ ℛ = ℛ*`. Theorem 9.31(c) in its "only if" direction (points converging
within `Cr` to a point of `ℛ*` eventually lie in the images `Φ(U_k)` with preimages converging in
space-time), applied to the tied maps (`Dg.point_tendsto` and uniqueness of limits within `Cr`
in `ℛ*`), writes `pₘ = Φ_{σ m}(qₘ)` with `qₘ → c(x, s∞)`, `t(qₘ) = sₘ`. On a compact space-time
neighbourhood of `c(x, s∞)` in `Dg.domain`, `yⱼ ∘ Φₖ` has uniformly bounded space-time gradient
(the (Q2a-bd) interior estimates, with `∂ₜyⱼ = Δyⱼ` bounded by the same parabolic estimates and
`Φₖ^* ∂_t → ∂_t`, `Dg.time_vector`), so
`|yⱼ(Φ_{σ m}(qₘ), T + sₘ) - yⱼ(Φ_{σ m}(c(x, s∞)), T + s∞)| ≤ C (d(qₘ, c(x, s∞)) + |sₘ - s∞|)
→ 0`. Size: 100–160. Next split: (cap-pt) the "only if" point capture for tied maps (60–100);
(cap-lip) the space-time Lipschitz bound of `yⱼ ∘ Φₖ` on a chart neighbourhood (60–90). -/
def WeakBckwdsDevSlabChartSplitReadCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∀ (aw : ℝ) (M : ℕ), aw < slim →
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (k + M))).shiftStart < aw) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw)
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw)
      (∅ ∩ Ioo aw 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o,
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.OrdConnected)
    (hIn : ∀ o,
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.Nontrivial)
    (hcompat : RegularPartsCompatible
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw))
    (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw hI hIn
      hcompat id),
  ∀ x : c.Carrier, ∀ (σ : ℕ → ℕ) (s : ℕ → ℝ)
    (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (σ m))).M), StrictMono σ →
    Tendsto s atTop (𝓝 slim) →
    CentredLimitPointsConverge Cr σ s p (c.toSpaceTime (x, ⟨slim, hslim⟩)) →
    ∀ a : Fin (n - 2),
    Tendsto (fun m => y (L.subsequence (ξ (κ₀ (σ m)))) a
      ((weakBckwdsDevSlabRows h L hξ hD (κ₀ (σ m))).T + s m) (p m) -
        weakBckwdsDevSlabChartSplitRead Dg c hslim (σ m) a x)
      atTop (𝓝 0)

/-! ## The glue -/

/-- **(Q2a) over (Q2a-bd) and (Q2a-cap).** The window `(s∞ - 1, 0)`, a tail `M` from
`IsLimitRowSlabLimit.exists_setting_restrict` (tolerances of the slab rows `→ 0`), the tied glued
maps `Dg` of `weakBckwdsDevSlab_nonempty_mapsAlong''`, and the reading
`weakBckwdsDevSlabChartSplitRead Dg c hslim`. -/
theorem weakBckwdsDevSlabChartSplitRead_of_children
    (hB : WeakBckwdsDevSlabChartSplitReadBoundStatement.{u} E)
    (hC : WeakBckwdsDevSlabChartSplitReadCaptureStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitReadStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI
  have htol := (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨N, hN⟩ := hlim.exists_setting_restrict htol (slim - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith [hslI.2]) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨Dg⟩ := weakBckwdsDevSlab_nonempty_mapsAlong'' htol hlim hlt hS hI hIn hcompat
  have haw : slim - 1 < slim := by linarith
  obtain ⟨hbd, heq⟩ := hB n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim
    hslI (slim - 1) N haw hlt hS hI hIn hcompat Dg
  exact ⟨weakBckwdsDevSlabChartSplitRead Dg c hslim, hbd, heq,
    hC n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI (slim - 1) N
      haw hlt hS hI hIn hcompat Dg⟩

end RicciFlow.Bamler.Structure
