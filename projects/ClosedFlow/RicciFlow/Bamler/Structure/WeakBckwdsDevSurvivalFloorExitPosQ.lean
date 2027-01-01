/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabCaptureStatic
import RicciFlow.Bamler.Structure.WeakBckwdsDevSurvivalFloorExit
import RicciFlow.Bamler.Structure.ConeLimitGenRadialWindow
import RicciFlow.Bamler.Structure.CodimTwoAlmostConeSlice
import RicciFlow.Bamler.Structure.ConeLimitRowLimitRowAdapterLimit

/-! # Forward persistence (3b′-S) restricted to `q∞ > 0`, over a slice floor and invariance

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Thm_limit_from_almost_cone`, the Claim
`eq_tdrrm_q_bound` (l.5803–5838) and the worldline sentence (l.5826–5829); `Lem_tdrrm` (a), (g)
(l.4740–4760); `Lem_weak_bckwds_pseudo` (l.7165–7299, especially l.7291–7293). Source note:
the project notes
`the project notes`, items 2a and 4.

**Why a restriction.** The frozen 3b′-S (`WeakBckwdsDevCaptureStaticPersistenceStatement`) asks
forward persistence at every `y₀ ∈ ℛ*` at times `[-2, -1]`. Its only consumer, the forward tube,
reads it at the points of the compact `Q` of 3b-1′, which are limits of `L.chart w` with
`w ∈ closure V ⊆ L.sector θ₀`. There `q∞ ≥ q_min > 0`. The points with `q∞ = 0` (the axis) carry
the open death-front question of the source note §2b, which the consumer never meets.

**The radial band.** `R` carries no `q∞` or `y∞`. `WeakBckwdsDevRadialBand C y z q₀ G` is the
row-level form of `q∞(z) ≥ q₀` and `f∞(z) ≤ G`: some family of row points converging to `z`
within `C` has row radial function `qᵢ = 4(Tᵢ - s)(fᵢ - Wᵢ) - Σ yᵢⱼ²` (`LimitRow.radial`, the
`qᵢ` of the slice-level Claim, `CodimTwoTdrrmQBoundLocal.lean`) at least `q₀` and row kernel
potential at most `G`. On `ℛ` the row functions converge smoothly (Bamler II Theorem 9.31), so
"some family" and "every family" agree up to the strictness of the bounds.

**Nodes frozen here (add-only).**

* **3b′-S′** `WeakBckwdsDevCaptureStaticPersistenceStatement'`: 3b′-S at points `y₀` in a
  radial band with `q₀ > 0`.
* **3b-1″** `WeakBckwdsDevCaptureSliceAnchorPosQStatement`: 3b-1′ whose `Q` also lies in the
  radial band given by strict cone bounds on `closure V`.
* **b1** `WeakBckwdsDevSliceRadiusFloorPosQStatement`: the selected radius `r̃` has a floor on
  the radial band at every slice in `(-3, t₂]`, `t₂ < 0`.
* **b2** `WeakBckwdsDevRadialBandInvariantStatement`: the radial band passes forwards along
  `∂_𝔱`-worldlines (`∂_𝔱 q∞ = 0`, `∂_𝔱 y∞ = 0`) at survival times up to `t₂ < 0`.

**Proved here.**

* `SplitConeLimitGen.exists_radialPotential_floor_of_compact`: on a compact subset of
  `L.sector θ₀`, `q_L ≥ q₀ > 0` and `f_L < G` (`q_L = r²` on the cone);
* `weakBckwdsDevForwardSlabCapture'_of_posQ`: the frozen (3b′) over 3b-1″ and 3b′-S′, with the
  cone bounds on `closure V` supplied by the lemma above;
* `weakBckwdsDevCaptureStaticPersistence'_of_children`: 3b′-S′ over b1, b2 and the existing
  `Thm1560KernelIdentityStatement`. This is the argument of
  `weakBckwdsDevCaptureTubeForwardChartSurvival_of_floor` and
  `weakBckwdsDevCaptureTubeForwardChart_of_survival`, run at one point. The floor along the
  worldline comes from b1 at the points `x(σ)`, which are in the band by b2. Lem_tdrrm (g) enters
  through the proved death clause `thm1560SlabRadiusDeath`.

The child `WeakBckwdsDevSurvivalFloorExitPosQStatement` proposed in the source note is not
frozen. b1 and b2 give the floor at all survival times up to `t₂`, so the first-exit form is not
needed.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither the
unrestricted `WeakBckwdsDevSurvivalFloorExitStatement`, the endpoint floor nor the static-limit
times clause is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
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
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The radial band -/

/-- **The radial band `q∞(z) ≥ q₀`, `f∞(z) ≤ G` at a point of the limit**, in row form (Bamler
III, l.5748 and `eq_def_q_i_codim_2`): along some subsequence `κ`, row points `pₘ` at slab times
`sₘ` converge within `C` to `z` with row radial function
`qᵢ(pₘ, Tᵢ + sₘ) = 4(-sₘ)(fᵢ - Wᵢ) - Σⱼ yᵢⱼ²` at least `q₀` and row kernel potential
`fᵢ(pₘ, Tᵢ + sₘ)` at most `G`, eventually in `m`. -/
def WeakBckwdsDevRadialBand [NeZero (Module.finrank ℝ E)] {Y : ℝ} {k : ℕ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (yr : ∀ j, Fin k → ℝ → (Z j).M → ℝ) (z : R.flow.SpaceTime) (q₀ G : ℝ) : Prop :=
  ∃ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ m))).M), StrictMono κ ∧
    LimitRowPointsConvergeWithin C κ s p z ∧
    ∀ᶠ m in atTop,
      q₀ ≤ (Z (φ (κ m))).radial (yr (φ (κ m))) ((Z (φ (κ m))).T + s m) (p m) ∧
      kernelPotential (Z (φ (κ m))).S.base.metric (Z (φ (κ m))).K ((Z (φ (κ m))).T + s m)
        (Z (φ (κ m))).T (Z (φ (κ m))).p (p m) ≤ G

/-! ## The cone bounds on a compact part of the sector -/

/-- **`q_L = r²` on the cone.** -/
theorem SplitConeLimitGen.radialPotential_cone {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitConeLimitGen n k 1 X y t)
    (p : L.Link × ℝ × EuclideanSpace ℝ (Fin k)) (hp : 0 < p.2.1) :
    L.radialPotential (L.cone p) = p.2.1 ^ 2 := by
  have hage := L.age_pos
  unfold SplitStaticLimitGen.radialPotential
  rw [L.cone_potential p hp]
  simp only [L.cone_coordinate p hp]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- **The cone bounds on a compact part of the sector** (source note §4): on a compact
`K ⊆ L.sector θ₀` the limit radial function is bounded below by some `q₀ > 0` and the limit
potential is bounded above, strictly. -/
theorem SplitConeLimitGen.exists_radialPotential_floor_of_compact {n k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ} (L : SplitConeLimitGen n k 1 X y t) (θ₀ : L.Link) {K : Set L.Limit}
    (hK : IsCompact K) (hsub : K ⊆ L.sector θ₀) :
    ∃ q₀ G : ℝ, 0 < q₀ ∧ ∀ w ∈ K, q₀ < L.radialPotential w ∧ L.potential w < G := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, 0, one_pos, fun w hw => by rw [he] at hw; exact absurd hw (notMem_empty w)⟩
  have hpos : ∀ w ∈ K, 0 < L.radialPotential w := by
    intro w hw
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hsub hw
    rw [L.radialPotential_cone p hp]
    positivity
  obtain ⟨w₀, hw₀, hmin⟩ :=
    hK.exists_isMinOn hne L.radialPotential_contMDiff.continuous.continuousOn
  obtain ⟨w₁, -, hmax⟩ := hK.exists_isMaxOn hne L.potential_smooth.continuous.continuousOn
  refine ⟨L.radialPotential w₀ / 2, L.potential w₁ + 1, half_pos (hpos w₀ hw₀),
    fun w hw => ⟨?_, ?_⟩⟩
  · have h1 : L.radialPotential w₀ ≤ L.radialPotential w := hmin hw
    linarith [hpos w₀ hw₀]
  · have h2 : L.potential w ≤ L.potential w₁ := hmax hw
    linarith

/-! ## The frozen nodes -/

variable (E) in
/-- **3b′-S′: forward persistence in `ℛ*` at points with `q∞ > 0`** (Bamler III, l.7291–7293,
l.5826–5829). The binders and the conclusion are those of 3b′-S
(`WeakBckwdsDevCaptureStaticPersistenceStatement`), with the radial band
`q∞(y₀) ≥ q₀ > 0`, `f∞(y₀) ≤ G` (`WeakBckwdsDevRadialBand`) at `y₀`.

*Why true (route).* `weakBckwdsDevCaptureStaticPersistence'_of_children`: b2 keeps the
worldline of `y₀` in a radial band, b1 gives the selected radius a floor there, and the death
clause (`Lem_tdrrm` (g)) then excludes a first exit before `t₂`.

*Refute verdict.* Survives. It is not vacuous: take static flat rows (flat tori of growing
size) with `y` the first `n - 2` coordinates. Then `qᵢ → x²ₙ₋₁ + x²ₙ`, and every point off the
axis lies in a band with `q₀ > 0`. There is no trivial witness, since `t₂ > -1 ≥ t(y₀)`. It is
weaker than 3b′-S, which implies it by dropping the band. The excluded points, those with
`q∞ = 0`, are the only ones where a death front of parabolic dimension `n` is not ruled out by
the dimension bound at `Δ = 2` (source note §2b). The consumer never reads them
(`weakBckwdsDevForwardSlabCapture'_of_posQ`). -/
def WeakBckwdsDevCaptureStaticPersistenceStatement' : Prop :=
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
      (hcompat : RegularPartsCompatible
        (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))),
    ∀ y₀ ∈ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat,
      (y₀.time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    ∀ q₀ G : ℝ, 0 < q₀ → WeakBckwdsDevRadialBand C (fun j => y (L.subsequence (ξ j))) y₀ q₀ G →
    ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 →
    ∃ (c : R.flow.RegularChart) (q : c.Carrier) (t₁ : ℝ) (hy : (y₀.time : ℝ) ∈ c.times),
      t₁ < y₀.time ∧ Icc t₁ t₂ ⊆ interior c.times ∧ y₀ = c.toSpaceTime (q, ⟨y₀.time, hy⟩) ∧
      ∀ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t₁ t₂ →
        c.toSpaceTime (q', ⟨s, hs⟩) ∈
          limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat

variable (E) in
/-- **3b-1″: 3b-1′ with `Q` in the radial band of `closure V`** (Bamler III, l.7240–7242 and
l.7292–7294; Bamler II Theorem 9.31(a),(c)). The binders are those of 3b-1′
(`WeakBckwdsDevCaptureSliceAnchorStatement`) together with strict cone bounds
`q₀ < q_L`, `f_L < G` on `closure V`. The conclusion is that of 3b-1′, and in addition every
`y' ∈ Q` lies in the radial band `(q₀, G)`.

*Why true (route).* As for 3b-1′. The row radial functions and potentials at the slices
`tᵢ` converge to `q_L` and `f_L` uniformly on the compact `closure V`
(`potential_converges`, `coordinate_converges`, `Wᵢ → W_L`, `Tᵢ - tᵢ → L.age`). Each `y' ∈ Q`
hit at a late index `k` has `Dg.map k y' = chart w`. By the uniform convergence of the row
functions along the glued maps on the compact `Q ⊆ ℛ*`, the limit values at `y'` are within
`o(1)` of `q_L(w) > q₀` and `f_L(w) < G`. The margin is positive because `closure V` is compact.
Taking `Q` to be the closure of the points hit at late indices keeps the strict bounds.

*Refute verdict.* Survives. It is not vacuous: for static flat rows, `Q` is a compact slab over
`closure V`, and `q_L = r² ≥ q_min > 0` there. Without the strict margin it could fail: if the
bounds were only `q₀ ≤ q_L`, the row values could tend to `q₀` from below at every point. The
band clause is stated only for `Q`, at times in `[-2, -1]`. -/
def WeakBckwdsDevCaptureSliceAnchorPosQStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (Rd : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd) →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    closure V ⊆ L.sector θ₀ →
  ∀ q₀ G : ℝ, (∀ w ∈ closure V, q₀ < L.radialPotential w ∧ L.potential w < G) →
  ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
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
      (hcompat : RegularPartsCompatible
        (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
      (Dg : LimitRowSpacetimeMapsAlong' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
        hcompat id),
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀' : c₀.Carrier)
      (hs₀ : -L.age ∈ c₀.times),
    CentredLimitPointsConverge C κ
      (fun k => t (L.subsequence (ξ (φ (κ k)))) - (X (L.subsequence (ξ (φ (κ k))))).time)
      (fun k => x' (L.subsequence (ξ (φ (κ k))))) (c₀.toSpaceTime (q₀', ⟨-L.age, hs₀⟩)) →
    ∃ Q : Set R.flow.SpaceTime, IsCompact Q ∧
      Q ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat ∧
      (∀ y' ∈ Q, (y'.time : ℝ) ∈ Icc (-2 : ℝ) (-1)) ∧
      (∀ y' ∈ Q, WeakBckwdsDevRadialBand C (fun j => y (L.subsequence (ξ j))) y' q₀ G) ∧
      ∀ᶠ k in atTop, ∀ w ∈ closure V, ∃ y' ∈ Q,
        (y'.time : ℝ) = t (L.subsequence (ξ (φ (κ k)))) -
          (X (L.subsequence (ξ (φ (κ k))))).time ∧
        Dg.map (κ k) y' = L.chart (ξ (φ (κ k))) w

variable (E) in
/-- **b1: the slice floor of `r̃` on a radial band** (Bamler III, Claim `eq_tdrrm_q_bound`,
l.5803–5838, in its local form; `Prop_extending_splitting_maps_almost_radial`;
`epsRegCodimTwoDomain`; `Lem_tdrrm` (a)). For every selected radius `r̃`
(`Thm1560IsSlabWindowRadius`), every `q₀ > 0`, `G` and `t₂ < 0` there is `ρ > 0` with
`r̃(z) ≥ ρ` at every regular `z` with `t(z) ∈ (-3, t₂]` in the radial band `(q₀, G)`.

*Why true (route).* This is the source note §2a, step 1. The bound `fᵢ ≤ G` puts the row points
in `P*(xᵢ, Tᵢ; A(G, Y))`. Prop_extending at pole scale `r ≤ min(1, √(ε|t₂|))` respects the time
cap `t ≤ Tᵢ - εr²`. It makes the rows strongly `(n - 1, ε, βλ)`-split at row points with
`qᵢ ≥ q₀/2`, where `λ = min(√q₀/4, 1/2)`. Static rows with that splitting have
`r_Rm ≥ εβλ` (`Aspt_working_ass` at `Δ = 2`, alternative (ii): `workingAssumptionTwo`). `r̃` is
the limit of the row radii along every family converging to `z` (`SelbrWindowConv`), and these
families eventually have `qᵢ ≥ q₀/2`. No worldline is used.

*Refute verdict.* Survives. On static flat rows `r̃ = ∞`. On a static flat cone,
`r̃(z) ≈ c √q∞(z) ≥ c √q₀` at every slice. No singular point with `q∞ ≥ q₀` exists: by the Claim,
`𝒮 ⊆ {q∞ = 0}`. The floor degenerates as `t₂ → 0` (through the time cap) and as `q₀ → 0`, and
both are fixed here. The weakest link is that the radial mass and transport inputs of
Prop_extending hold at every slice, not only at ages in `[1, 2]`. They do, because those inputs
are integrals over windows `[Tᵢ - ε⁻¹, Tᵢ - ε]` of the `εᵢ`-selfsimilar and `εᵢ`-static rows,
which contain every slice in `(-3, t₂]` once `εᵢ < |t₂|`. The scale cap above is the only age
dependence. -/
def WeakBckwdsDevSliceRadiusFloorPosQStatement : Prop :=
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
    ∀ (κ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞),
      Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) φ R C κ Rad →
    ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart →
      (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
      WeakBckwdsDevRadialBand C (fun j => y (L.subsequence (ξ j))) z q₀ G →
      ENNReal.ofReal ρ ≤ Rad z

variable (E) in
/-- **b2: the radial band passes forwards along `∂_𝔱`** (Bamler III, `eq_q_infty_idenitities`,
l.5753, and l.5828: `∂_𝔱 q∞ = 0`, `∂_𝔱 y∞ = 0` on `ℛ`). For a regular `x` with
`t(x) ∈ [-2, -1]` in the radial band `(q₀, G)`, `q₀ > 0`, and every `t₂ < 0`, there is `G'`
such that every point `x(σ)` of the forward worldline of `x`, at a survival time
`σ ∈ [t(x), t₂]`, lies in the radial band `(q₀/2, G')`.

*Why true (route).* On `ℛ` the limit is Ricci flat and the selfsimilarity identities hold at
all negative times. The rows are `εᵢ`-static and `εᵢ`-selfsimilar on `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]`.
So `τ|∇f∞|² = f∞ - W∞`, `∂_𝔱 f∞ = |∇f∞|²` and `∂_𝔱 y∞ = Δy∞ = 0`, which give
`∂_𝔱 q∞ = -4(f∞ - W∞) + 4τ|∇f∞|² = 0`. These are pointwise identities on `ℛ` and use no
completeness. Along `x(σ)` this gives `q∞(x(σ)) = q∞(x) ≥ q₀ > q₀/2` and
`|y∞(x(σ))| = |y∞(x)|`. Hence `f∞(x(σ)) = W∞ + |t(x)| (f∞(x) - W∞)/|σ|`, which is bounded on
`σ ≤ t₂`. The row values along families converging to `x(σ)` (Bamler II Theorem 9.31) then lie
in the band `(q₀/2, G')` eventually, because the bounds are strict.

*Refute verdict.* Survives. On static flat rows, `q = x²ₙ₋₁ + x²ₙ` is constant in time, and
`f = |x|²/4τ` grows only like `1/|σ|`. That growth is why `G'` depends on `t₂ < 0` and why
`t₂ = 0` is excluded. A worldline cannot run into the axis, since `q∞` is constant on it.
Halving `q₀` avoids the case where the row values tend to `q₀` from below. Expanders are
excluded because the rows are static. `survivalPoint x σ` is read only at survival times. -/
def WeakBckwdsDevRadialBandInvariantStatement : Prop :=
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
    ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
      (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
    ∀ x : R.flow.regularPart, ((x : R.flow.SpaceTime).time : ℝ) ∈ Icc (-2 : ℝ) (-1) →
    ∀ q₀ G : ℝ, 0 < q₀ →
      WeakBckwdsDevRadialBand C (fun j => y (L.subsequence (ξ j))) x.val q₀ G →
    ∀ t₂ : ℝ, t₂ < 0 →
    ∃ G' : ℝ, ∀ σ ∈ Icc ((x : R.flow.SpaceTime).time : ℝ) t₂,
      σ ∈ (R.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      WeakBckwdsDevRadialBand C (fun j => y (L.subsequence (ξ j)))
        ((R.flow.regularPartSpacetime hI hIn hcompat).survivalPoint x σ).val (q₀ / 2) G'

/-! ## The closures -/

/-- **(3b′) over 3b-1″ and 3b′-S′.** The cone bounds on `closure V`
(`SplitConeLimitGen.exists_radialPotential_floor_of_compact`, from `closure V ⊆ L.sector θ₀`)
feed 3b-1″, whose compact `Q` lies in the radial band `(q₀, G)`, `q₀ > 0`. About each `y₀ ∈ Q`
the persistence chart of 3b′-S′ over `[a, t₂]`, `a = max t₁ (-5/2)`, and a compact
neighbourhood `K₀` of its chart point give, by the uniform 9a-1b
(`limitRowWorldlineChartCaptureUniform`), a chart piece capturing an open neighbourhood of
`y₀`; finitely many cover `Q` (the argument of `weakBckwdsDevCaptureTube_of_staticPersistence`,
which reads 3b′-S only at the points of `Q`). The assembly is that of
`weakBckwdsDevForwardSlabCapture'_of_staticPersistence`. Conditional on 3b-1″ and 3b′-S′. -/
theorem weakBckwdsDevForwardSlabCapture'_of_posQ
    (hsl : WeakBckwdsDevCaptureSliceAnchorPosQStatement.{u} E)
    (hp : WeakBckwdsDevCaptureStaticPersistenceStatement'.{u} E) :
    WeakBckwdsDevForwardSlabCaptureStatement'.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub hD φ R C hlim M hlt hS hI hIn hcompat Dg κ hκ c₀ q₀ hs₀ hconv t₂ ht₂
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨qm, G, hqm, hqG⟩ := L.exists_radialPotential_floor_of_compact θ₀ hcl hsub
  obtain ⟨Q, hQc, hQs, hQt, hQb, hQev⟩ := hsl n hdim h2n Y X D ε y U ψ h t ht L Rd x' hdist ξ
    hξ θ₀ x₀ z hsec hz hch hcurv V hVo hVc hx₀ hcl hsub qm G hqG hD φ R C hlim M hlt hS hI hIn
    hcompat Dg κ hκ c₀ q₀ hs₀ hconv
  have hcov : WeakBckwdsDevTubeCovers (map := Dg.map)
      (limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat) t₂ Q := by
    refine weakBckwdsDevTubeCovers_of_isCompact hQc ?_
    intro y₀ hy₀
    obtain ⟨c, q, t₁, hy, ht₁, hint, hyeq, hstar⟩ := hp n hdim h2n Y X D ε y U ψ h t L ξ hξ hD
      φ R C hlim M hlt hS hI hIn hcompat y₀ (hQs hy₀) (hQt y₀ hy₀) qm G hqm (hQb y₀ hy₀) t₂ ht₂
    set a : ℝ := max t₁ (-5 / 2) with ha
    have hya : a < y₀.time := max_lt ht₁ (by linarith [(hQt y₀ hy₀).1])
    have hyt₂ : (y₀.time : ℝ) < t₂ := by linarith [(hQt y₀ hy₀).2, ht₂.1]
    have hat₂ : a ≤ t₂ := by linarith
    have hint' : Icc a t₂ ⊆ interior c.times :=
      (Icc_subset_Icc (le_max_left _ _) le_rfl).trans hint
    have hstar' : ∀ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc a t₂ →
        c.toSpaceTime (q', ⟨s, hs⟩) ∈
          limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat :=
      fun q' s hs hsI => hstar q' s hs ⟨(le_max_left _ _).trans hsI.1, hsI.2⟩
    have : LocallyCompactSpace c.Carrier :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
    obtain ⟨K₀, hK₀c, hK₀n⟩ := exists_compact_mem_nhds q
    obtain ⟨Lc, hLc, hLchart, hev⟩ := limitRowWorldlineChartCaptureUniform htol hlim hlt hS Dg
      c hat₂ hint' hstar' K₀ hK₀c
    set W : Set R.flow.SpaceTime :=
      c.toSpaceTime '' (interior K₀ ×ˢ {τ : c.times | (τ : ℝ) ∈ Ioo a t₂}) with hW
    have hWo : IsOpen W := c.isOpenEmbedding_toSpaceTime.isOpenMap _
      (isOpen_interior.prod (isOpen_Ioo.preimage continuous_subtype_val))
    have hyW : y₀ ∈ W :=
      ⟨(q, ⟨y₀.time, hy⟩), ⟨mem_interior_iff_mem_nhds.2 hK₀n, hya, hyt₂⟩, hyeq.symm⟩
    refine ⟨W, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hyW), [⟨c, a, t₂, Lc⟩], ?_, ?_⟩
    · intro p hp'
      rw [List.mem_singleton] at hp'
      subst hp'
      refine ⟨hint', ht₂.2, hLc, ?_, hLchart⟩
      intro y' hy'
      obtain ⟨q', s, hs, hsI, rfl⟩ := hLchart y' hy'
      exact hstar' q' s hs hsI
    · filter_upwards [hev] with k hk
      rintro _ ⟨⟨q', τ⟩, ⟨hq', hτ⟩, rfl⟩ σ hσ
      have hτσ : (τ : ℝ) ≤ σ := hσ.1
      obtain ⟨y', hy', hy't, hy'm⟩ := hk q' (interior_subset hq') τ τ.2 ⟨hτ.1.le, hτ.2.le⟩ σ
        ⟨by linarith [hτ.1], hσ.2⟩
      exact ⟨_, List.mem_singleton_self _, y', hy', hy't, hy'm⟩
  obtain ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, hev⟩ :=
    exists_fin_of_weakBckwdsDevTubeCovers hcov
  refine ⟨N, c, a, b, K, hint, hb0, hK, hKstar, hKchart, ?_⟩
  filter_upwards [hQev, hκ.tendsto_atTop.eventually hev] with k hk1 hk2 w hw s hs
  obtain ⟨y₁, hy₁Q, hy₁t, hy₁m⟩ := hk1 w hw
  obtain ⟨m, y', hy'K, hy't, hy'm⟩ := hk2 y₁ hy₁Q (s - (X (L.subsequence (ξ (φ (κ k))))).time)
    ⟨by rw [hy₁t]; linarith [hs.1], by linarith [hs.2]⟩
  exact ⟨m, y', hy'K, hy't, hy'm.trans hy₁m⟩

/-- **3b′-S′ over b1, b2 and the kernel identity.** Let `y₀ ∈ ℛ*` lie in the radial band
`(q₀, G)`, `q₀ > 0`, and let `x = y₀` as a regular point. For `t₃ ∈ (-1, 0)`, b2 keeps `x(σ)`,
`σ ∈ [t(x), t₃]` a survival time, in the band `(q₀/2, G')`, and b1 gives a selected radius
`r̃ ≥ ρ > 0` there. If `x` first failed to survive at `T ≤ t₃`, the death clause
`thm1560SlabRadiusDeath` at `x(T - η)`, `η < ρ²`, would make every later kernel vanish along the
worldline, which `thm1560NoEarlyDeath_of_translation` excludes (the argument of
`weakBckwdsDevCaptureTubeForwardChartSurvival_of_floor`). So `x` survives until `t₂/2`, and the
flow-box chart of an unscathed parabolic neighbourhood (the argument of
`weakBckwdsDevCaptureTubeForwardChart_of_survival`) has interior times containing
`[t(y₀) - ε₀/4, t₂]`. Its points at times in `[max t₁ (-5/2), t₂]` are regular at window times,
hence in `ℛ*` (`limitRowRegularStar`). Conditional on b1, b2 and
`Thm1560KernelIdentityStatement`. -/
theorem weakBckwdsDevCaptureStaticPersistence'_of_children
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hb1 : WeakBckwdsDevSliceRadiusFloorPosQStatement.{u} E)
    (hb2 : WeakBckwdsDevRadialBandInvariantStatement.{u} E) :
    WeakBckwdsDevCaptureStaticPersistenceStatement'.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat y₀ hy₀
    hy₀t q₀ G hq₀ hband t₂ ht₂
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hreg : y₀ ∈ R.flow.regularPart :=
    limitRowStar_subset_regularPart hlim.2.1 hS hI hIn hcompat hy₀
  have hRt : R.times = Iic 0 := hlim.2.1
  have hI' : R.times.OrdConnected := by
    rw [hRt]
    exact ordConnected_Iic
  have hIn' : R.times.Nontrivial := by
    rw [hRt]
    exact ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  set 𝓢 := R.flow.regularPartSpacetime hI' hIn' hcompat'
  set x : R.flow.regularPart := ⟨y₀, hreg⟩
  have hxt : ((x : R.flow.SpaceTime).time : ℝ) ∈ Icc (-2 : ℝ) (-1) := hy₀t
  -- the floor along the worldline, from b1 and b2
  have hfl : ∀ t₃ : ℝ, t₃ ∈ Ioo (-1 : ℝ) 0 → ∃ (κ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞),
      Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) φ R C κ Rad ∧
      ∃ r : ℝ, 0 < r ∧ ∀ σ ∈ Icc ((x : R.flow.SpaceTime).time : ℝ) t₃,
        σ ∈ 𝓢.survivalTimes x → ENNReal.ofReal r ≤ Rad (𝓢.survivalPoint x σ).val := by
    intro t₃ ht₃
    obtain ⟨κ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius htol hlim
    obtain ⟨G', hG'⟩ := hb2 n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI'
      hIn' hcompat' x hxt q₀ G hq₀ hband t₃ ht₃.2
    obtain ⟨ρ, hρ, hρfl⟩ := hb1 n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS κ
      Rad hRad (q₀ / 2) G' t₃ (half_pos hq₀) ht₃.2
    refine ⟨κ, Rad, hRad, ρ, hρ, fun σ hσ hσS => ?_⟩
    have htime : (((𝓢.survivalPoint x σ).val.time : ℝ)) = σ := by
      have h1 := 𝓢.time_survivalPoint hσS
      rwa [regularPartSpacetime_time] at h1
    refine hρfl _ (𝓢.survivalPoint x σ).2 ?_ (hG' σ hσ hσS)
    rw [htime]
    exact ⟨by linarith [hσ.1, hxt.1], hσ.2⟩
  -- forward survival of `x`
  have hsurv : ∀ t₃ : ℝ, t₃ ∈ Ioo (-1 : ℝ) 0 → t₃ ∈ 𝓢.survivalTimes x := by
    intro t₃ ht₃
    have hB := weakBckwdsDevSurvival_ricciEnergyVanishes h L hξ hD
    have ht : ((x : R.flow.SpaceTime).time : ℝ) ∈ 𝓢.survivalTimes x := by
      have h0 := 𝓢.time_mem_survivalTimes x
      rwa [regularPartSpacetime_time] at h0
    refine mem_of_no_first_exit ht
      (fun σ hσ hσ0 => survivalTimes_mem_nhds_of_mem hσ
        (by rw [hlim.2.1]; exact Iic_mem_nhds hσ0)) (by linarith [hxt.2, ht₃.1]) ht₃.2 ?_
    intro T hxT hT0 hIco hTS
    obtain ⟨κ, Rad, hRad, r, hr, hfloor⟩ :=
      hfl (max t₃ T) ⟨lt_max_of_lt_left ht₃.1, max_lt ht₃.2 hT0⟩
    set η : ℝ := min (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ)) / 2 with hηdef
    have hη0 : 0 < η := by
      have : 0 < min (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ)) :=
        lt_min (by positivity) (by linarith)
      positivity
    have hη2 : η < r ^ 2 := by
      have := min_le_left (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ))
      have : 0 < r ^ 2 := by positivity
      linarith
    have hη3 : η < T - ((x : R.flow.SpaceTime).time : ℝ) := by
      have := min_le_right (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ))
      linarith
    have hσI : T - η ∈ Ico ((x : R.flow.SpaceTime).time : ℝ) T := ⟨by linarith, by linarith⟩
    have hσS : T - η ∈ 𝓢.survivalTimes x := hIco hσI
    have hσR : ENNReal.ofReal r ≤ Rad (𝓢.survivalPoint x (T - η)).val :=
      hfloor (T - η) ⟨hσI.1, le_max_of_le_right hσI.2.le⟩ hσS
    set w := 𝓢.survivalPoint x (T - η)
    have hwt : ((w : R.flow.SpaceTime).time : ℝ) = T - η := by
      have h1 := 𝓢.time_survivalPoint hσS
      rwa [regularPartSpacetime_time] at h1
    have hIcow : Ico ((w : R.flow.SpaceTime).time : ℝ) T ⊆ 𝓢.survivalTimes w := by
      intro s hs
      obtain ⟨v, hv⟩ := hIco ⟨by linarith [hs.1, hσI.1], hs.2⟩
      exact (survivesTo_survivalPoint_of_survivesTo hσS hv).mem_survivalTimes
    have hTSw : T ∉ 𝓢.survivalTimes w := fun h1 => hTS (thm1560_survivalTimes_subset hσS h1)
    have hvan : ∀ x'' : R.flow.SpaceTime, T < (x''.time : ℝ) → (x''.time : ℝ) < 0 →
        (thm1560Spacetime R.flow hI' hIn' hcompat').SupTendstoZero {x} T
          (fun v => R.flow.regularPartHeatKernel x'' v) := by
      intro x'' hx''1 hx''2
      have hDth := thm1560SlabRadiusDeath Y (weakBckwdsDevSlabRows h L hξ hD) htol φ R C hlim
        hI' hIn' hcompat' κ Rad hRad w r T hr hσR (by rw [hwt]; exact hσI.2) hT0
        (by rw [hwt]; linarith) hIcow hTSw x'' hx''1 hx''2
      intro ε' hε'
      obtain ⟨δ', hδ', hh⟩ := hDth ε' hε'
      refine ⟨δ', hδ', fun s hsT v hv u hu => ?_⟩
      rw [mem_singleton_iff] at hv
      subst hv
      exact hh s hsT w (mem_singleton w) u (survivesTo_survivalPoint_of_survivesTo hσS hu)
    exact thm1560NoEarlyDeath_of_translation thm1560KernelTranslation
      (thm1560RicciFlat_of_glueCore limitRowGlueMapsCoreTendsto') hK Y
      (weakBckwdsDevSlabRows h L hξ hD) htol hB φ R C hlim hI' hIn' hcompat' x T hxT hT0 hIco
      hvan
  -- the forward chart
  have hchart : ∃ (c : R.flow.RegularChart) (q : c.Carrier) (t₁ : ℝ)
      (hy : (y₀.time : ℝ) ∈ c.times),
      t₁ < y₀.time ∧ Icc t₁ t₂ ⊆ interior c.times ∧ y₀ = c.toSpaceTime (q, ⟨y₀.time, hy⟩) := by
    set t₂' : ℝ := t₂ / 2 with ht₂'
    have ht₂'m : t₂' ∈ Ioo (-1 : ℝ) 0 :=
      ⟨by linarith [ht₂.1, ht₂'], by linarith [ht₂.2, ht₂']⟩
    have hsv : t₂' ∈ 𝓢.survivalTimes x := hsurv t₂' ht₂'m
    obtain ⟨c, hcn, hyr⟩ := id hreg
    obtain ⟨⟨q, s₀⟩, hp⟩ : ∃ p : c.Carrier × c.openTimes, c.toRegularPartChart p = x :=
      c.mem_range_toRegularPartChart (x := x) hcn hyr
    have hpt : (s₀ : ℝ) = (y₀.time : ℝ) :=
      congrArg (fun z : R.flow.regularPart => ((z : R.flow.SpaceTime).time : ℝ)) hp
    have ht0 : (y₀.time : ℝ) < 0 := by linarith [hy₀t.2]
    have hon : c.openTimes ∈ 𝓝 (s₀ : ℝ) := by
      have h0 := c.openTimes_mem_nhdsWithin _ s₀.2
      have hRn : R.times ∈ 𝓝 (s₀ : ℝ) :=
        mem_of_superset (Iic_mem_nhds (by rw [hpt]; exact ht0)) fun r hr => by
          rw [hRt]
          exact hr
      rwa [nhdsWithin_eq_nhds.2 hRn] at h0
    obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.1 hon
    have hwin : Ioo ((s₀ : ℝ) - ε₀) ((s₀ : ℝ) + ε₀) ⊆ c.openTimes := by
      rw [← Real.ball_eq_Ioo]
      exact hball₀
    let g : c.Carrier → 𝓢.slice (s₀ : ℝ) := fun w =>
      ⟨c.toRegularPartChart (w, s₀), rfl⟩
    have hg : Continuous g :=
      (c.toRegularPartChart.continuous.comp (Continuous.prodMk_left s₀)).subtype_mk _
    have hO := RicciFlowSpacetime.isOpen_setOf_mem_survivalTimes (𝓢 := 𝓢) (s₀ : ℝ) t₂'
    have hgq : g q ∈ {w : 𝓢.slice (s₀ : ℝ) | t₂' ∈ 𝓢.survivalTimes w} := by
      exact (congrArg (fun z : R.flow.regularPart => t₂' ∈ 𝓢.survivalTimes z) hp).mpr hsv
    have hpre : g ⁻¹' {w : 𝓢.slice (s₀ : ℝ) | t₂' ∈ 𝓢.survivalTimes w} ∈ 𝓝 q :=
      (hO.preimage hg).mem_nhds hgq
    have : LocallyCompactSpace c.Carrier :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
    obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds q
    obtain ⟨ρ, hρ, hballρ⟩ :=
      exists_riemannianBallOf_subset_of_mem_nhds (c.metric (s₀ : ℝ)) q (inter_mem hpre hKn)
    have hcK : IsCompact (closure (riemannianBallOf (c.metric (s₀ : ℝ)) q ρ)) :=
      hKc.of_isClosed_subset isClosed_closure
        (closure_minimal (hballρ.trans inter_subset_right) hKc.isClosed)
    have hx' : c.toRegularPartChart (q, ⟨(s₀ : ℝ), s₀.2⟩) = x := hp
    have hOU := RegularChart.isOpenUnscathed_toRegularPartChart hI' hIn' hcompat' c q s₀.2
      (half_pos hρ) hε₀ hε₀ (by rwa [show 2 * (ρ / 2) = ρ by ring]) hwin
    have hcap := RegularChart.sliceBall_subset_image_riemannianBallOf hI' hIn' hcompat' c q
      s₀.2 hρ hcK
    rw [hx'] at hOU hcap
    have htx : 𝓢.time x = (s₀ : ℝ) := hpt.symm
    have hU : 𝓢.IsUnscathed x (ρ / 4) (ε₀ / 2) (t₂' - 𝓢.time x) := by
      refine ⟨hOU.1 (ρ / 4) (by linarith), fun z hz s hs => ?_⟩
      have hz2 : z ∈ 𝓢.sliceBall x (ρ / 2) :=
        RicciFlowSpacetime.sliceBall_mono (𝓢 := 𝓢) x (by linarith) hz
      have hnear := hOU.2 z hz2
      obtain ⟨w, hw, hwz⟩ := hcap hz2
      have hfar : t₂' ∈ 𝓢.survivalTimes z := by
        have h1 := (hballρ hw).1
        change t₂' ∈ 𝓢.survivalTimes (c.toRegularPartChart (w, s₀)) at h1
        rw [← hwz]
        exact h1
      have hzt : 𝓢.time z = 𝓢.time x := hz.1
      have hself : 𝓢.time z ∈ 𝓢.survivalTimes z := 𝓢.time_mem_survivalTimes z
      obtain ⟨⟨hs1, hs2⟩, hsI⟩ := hs
      rcases le_or_gt s (𝓢.time x) with hsx | hsx
      · refine hnear ⟨⟨?_, ?_⟩, hsI⟩
        · change 𝓢.time x - ε₀ < s
          linarith
        · change s < 𝓢.time x + ε₀
          linarith
      · exact (RicciFlowSpacetime.ordConnected_survivalTimes (𝓢 := 𝓢) z).out hself hfar
          ⟨by rw [hzt]; exact hsx.le, by linarith⟩
    obtain ⟨c₂, w₂, hc₂⟩ := RegularChart.exists_isChartOver_of_isUnscathed hI' hIn' hcompat' x
      (by linarith : (0 : ℝ) < ρ / 4) (by linarith : (0 : ℝ) ≤ ε₀ / 2)
      (by rw [htx, hpt]; linarith [ht₂.1, hy₀t.2, ht₂'] : (0 : ℝ) ≤ t₂' - 𝓢.time x) hU
    have hsub : Ioo ((y₀.time : ℝ) - ε₀ / 2) t₂' ⊆ c₂.times := by
      intro s hs
      refine hc₂.window ⟨⟨hs.1, ?_⟩, ?_⟩
      · change s < 𝓢.time x + (t₂' - 𝓢.time x)
        linarith [hs.2]
      · rw [hRt]
        exact mem_Iic.2 (by linarith [hs.2, ht₂'m.2])
    refine ⟨c₂, w₂, (y₀.time : ℝ) - ε₀ / 4, hc₂.time_mem, by linarith, ?_, hc₂.apply_eq.symm⟩
    intro s hs
    exact (isOpen_Ioo.subset_interior_iff.2 hsub)
      ⟨by linarith [hs.1], by linarith [hs.2, ht₂.2, ht₂']⟩
  -- the chart points in `ℛ*`
  obtain ⟨c, q, t₁, hy, ht₁, hint, hyeq⟩ := hchart
  have hint' : Icc (max t₁ (-5 / 2)) t₂ ⊆ interior c.times :=
    (Icc_subset_Icc (le_max_left _ _) le_rfl).trans hint
  refine ⟨c, q, max t₁ (-5 / 2), hy, max_lt ht₁ (by linarith [hy₀t.1]), hint', hyeq,
    fun q' s hs hsI => ?_⟩
  exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
    (c.isRegularPoint (q', ⟨s, hs⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hsI))))
    (show s ∈ Ioo (-3 : ℝ) 0 from
      ⟨by linarith [hsI.1, le_max_right t₁ (-5 / 2 : ℝ)], by linarith [hsI.2, ht₂.2]⟩)

end RicciFlow.Bamler.Structure
