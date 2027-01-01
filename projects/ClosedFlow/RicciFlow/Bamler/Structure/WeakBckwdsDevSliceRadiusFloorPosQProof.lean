/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSurvivalFloorExitPosQ

/-! # b1 (the slice floor of `r̃` on a radial band) over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the Claim `eq_tdrrm_q_bound`
(l.5803–5838), `Prop_extending_splitting_maps_almost_radial`, `Lem_tdrrm` (a) (l.4743);
Bamler II Theorem 9.31. Source note:
the project notes
`the project notes`, §2a, step 1.

`weakBckwdsDevSliceRadiusFloorPosQ_of_children` proves the frozen
`WeakBckwdsDevSliceRadiusFloorPosQStatement` (b1, `WeakBckwdsDevSurvivalFloorExitPosQ.lean`)
over two children.

* **(i) row floor** `WeakBckwdsDevRowRadialRadiusFloorStatement`: on the rows themselves, at row
  points of slab time in `[-4, t₂]` with radial value `qᵢ ≥ q₀/2` and potential `fᵢ ≤ G + 1`, the
  slab curvature radius is eventually at least a uniform `c(q₀, G, t₂) > 0`. This is the
  row-level content of the Claim: Prop_extending at pole scale `≤ min(1, √(ε|t₂|))` and
  `epsRegCodimTwoDomain` (Prop 16.1 at `Δ = 2`). It uses no limit.
* **(ii) family transfer** `Thm1560SlabRadiusFamilyFloorStatement`: if some family along a
  subsequence `κ` of `φ` converges within `C` to a regular `z` of a window with slab radii
  eventually `≥ r`, then the selected radius `r̃` (selected along a possibly different `ψ`) has
  `r̃(z) ≥ r/2`. This is Bamler II Theorem 9.31 (b), (c) and `Lem_tdrrm` (a).

The assembly reads the band family of `z`, whose times converge to `t(z) ≤ t₂ < t₂/2`
(`LimitRowPointsConvergeWithin.tendsto_time`, proved here), applies (i) at `t₂/2` along the
family and then (ii) with `a = -3`. The floor is `ρ = c/2`.

*Refute verdict on the children.* (i) is not vacuous (static flat rows, where `r_Rm = ∞`); it is
false without the bound on `fᵢ` (points far from the pole) and without `q₀ > 0` (the axis of a
cone with angle `< 2π`). (ii) is false without the window `Setting` (then `r̃` is unconstrained
by `Thm1560IsSlabWindowRadius`); the loss `r/2` absorbs the boundary of the limit parabolic ball.
No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
`WeakBckwdsDevSurvivalFloorExitStatement`, the endpoint floor nor the static-limit times clause
is a binder of any statement here.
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

/-! ## Times of converging families -/

/-- **The times of row points converging within `C` converge to the time of the limit.** -/
theorem LimitRowPointsConvergeWithin.tendsto_time [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {κ : ℕ → ℕ} {s : ℕ → ℝ} {x : ∀ n, (Z (φ (κ n))).M}
    {p : R.flow.SpaceTime} (hp : LimitRowPointsConvergeWithin C κ s x p) :
    Tendsto s atTop (𝓝 (p.time : ℝ)) := by
  obtain ⟨xs, hxs, hc⟩ := hp
  have h := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc).1
  exact h.congr fun n => (hxs n).1

/-! ## The children -/

variable (E) in
/-- **Child (i): the row floor of the slab radius on the row radial band** (Bamler III, Claim
`eq_tdrrm_q_bound`, l.5803–5838, at the row level; `Prop_extending_splitting_maps_almost_radial`;
`epsRegCodimTwoDomain`). For rows satisfying (i)–(v), every `q₀ > 0`, `G` and `t₂ < 0` there is
`c > 0` such that, eventually in the row index `j`, every row point `x` at a slab time
`s ∈ [-4, t₂]` with `qⱼ(x, Tⱼ + s) ≥ q₀/2` and `fⱼ(x, Tⱼ + s) ≤ G + 1` has slab curvature radius
`r_Rm(x, s) ≥ c`.

*Why true (route).* `fⱼ ≤ G + 1` puts `(x, Tⱼ + s)` in `P*(xⱼ, Tⱼ; A(G, Y))` (Gaussian upper
bound and `H_n`-concentration). Prop_extending at pole scale `r ≤ min(1, √(ε|t₂|))` respects the
time cap `Tⱼ + s ≤ Tⱼ - εr²`; with the radial mass and transport inputs of the
`εⱼ`-selfsimilar and `εⱼ`-static rows on `[Tⱼ - εⱼ⁻¹, Tⱼ - εⱼ] ⊇ [Tⱼ - 4, Tⱼ + t₂]` (eventually),
it makes the row strongly `(n - 1, ε, βλ)`-split at `(x, Tⱼ + s)`, `λ = min(√q₀/4, 1/2)`. Then
`epsRegCodimTwoDomain` (alternative (ii) of `workingAssumptionTwo`) gives `r_Rm ≥ εβλ`. The slab
ends `shiftStart ≤ -Dⱼ → -∞` and `0` are far from `[-4, t₂]` at scale `εβλ ≤ √|t₂|`.

*Refute verdict.* Survives. Static flat rows: `r_Rm = ∞`. Static flat cone rows of angle
`< 2π`: `r_Rm ≈ c√q`, bounded below on `q ≥ q₀/2`. The `f` bound is needed (row points far from
the pole carry no information) and `q₀ > 0` is needed (the axis). The constant may depend on
`t₂` through the time cap. -/
def WeakBckwdsDevRowRadialRadiusFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)),
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
    ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (s : ℝ), s ∈ Icc (-4 : ℝ) t₂ →
      q₀ / 2 ≤ (weakBckwdsDevSlabRows h L hξ hD j).radial (y (L.subsequence (ξ j)))
        ((weakBckwdsDevSlabRows h L hξ hD j).T + s) x →
      kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
        (weakBckwdsDevSlabRows h L hξ hD j).K ((weakBckwdsDevSlabRows h L hξ hD j).T + s)
        (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p x ≤
          G + 1 →
      ENNReal.ofReal c ≤ selbrSlabRadius (weakBckwdsDevSlabRows h L hξ hD) R j x s

variable (E) in
/-- **Child (ii): a slab-radius floor along one converging family bounds `r̃`** (Bamler II
Theorem 9.31 (b), (c); Bamler III `Lem_tdrrm` (a), l.4743, and `Cl_rrm_RRstar_conv`). For an
`𝔽`-limit of limit rows with tolerances tending to `0`, a radius `r̃` selected along `ψ`
(`Thm1560IsSlabWindowRadius`), a window `(a, 0)` of a tail `M` of `φ` with its `Setting`, and
row points `x m` of `Z (φ (κ m))` at slab times `s m` converging within `C` to a regular `z` of
the window with slab radii eventually `≥ r > 0`: `r̃(z) ≥ r/2`.

*Why true (route).* Along `κ`, `|Rm| ≤ r⁻²` on the unscathed parabolic balls `P(x m; r)`; by
Theorem 9.31 they converge into `ℛ*` and the limit parabolic ball of radius `3r/4` about `z` is
relatively compact in `ℛ*` with `|Rm| ≤ r⁻²`. The convergence on `ℛ*` is smooth along the whole
sequence `φ` (glued maps of the whole sequence), so along `φ ∘ ψ` every window family converging
to `z` eventually has `P(·; r/2)` inside the images of that compact set (first exit along row
curves), with `|Rm| ≤ (r/2)⁻²` there. Hence its slab radii are eventually `≥ r/2`, and they
converge to `r̃(z)`.

*Refute verdict.* Survives. Not vacuous: static flat rows. Without the window `Setting` the
selection clause is vacuous and `r̃(z)` is unconstrained, so it is a binder. The factor `1/2`
absorbs the boundary of the limit parabolic ball: with factor `1` a curvature concentration at
distance exactly `r` in the rows along `ψ` is not excluded by the argument. -/
def Thm1560SlabRadiusFamilyFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ (a : ℝ) (M : ℕ), (∀ k, (Z (φ (k + M))).shiftStart < a) →
        Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ (s : ℕ → ℝ) (x : ∀ m, (Z (φ (κ m))).M)
        (z : R.flow.SpaceTime), z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioo a 0 →
        LimitRowPointsConvergeWithin C κ s x z →
      ∀ r : ℝ, 0 < r →
        (∀ᶠ m in atTop, ENNReal.ofReal r ≤ selbrSlabRadius Z R (φ (κ m)) (x m) (s m)) →
        ENNReal.ofReal (r / 2) ≤ Rad z

/-! ## The assembly -/

/-- **b1 over the row floor and the family transfer.** The band family of `z` has times
converging to `t(z) ∈ (-3, t₂]`, so eventually in `[-4, t₂/2]`; there it has `qᵢ ≥ q₀ ≥ q₀/2`
and `fᵢ ≤ G ≤ G + 1`, so the row floor (i) at `(q₀, G, t₂/2)` gives slab radii `≥ c` along it,
and the family transfer (ii) on the window `(-3, 0)` gives `r̃(z) ≥ c/2`. -/
theorem weakBckwdsDevSliceRadiusFloorPosQ_of_children
    (hrow : WeakBckwdsDevRowRadialRadiusFloorStatement.{u} E)
    (htr : Thm1560SlabRadiusFamilyFloorStatement.{u} E) :
    WeakBckwdsDevSliceRadiusFloorPosQStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hshift hS κ Rad hRad q₀ G t₂ hq₀ ht₂
  obtain ⟨c, hc, hev⟩ :=
    hrow n hn hn2 Y X D ε y U ψ h t L ξ hξ hD R q₀ G (t₂ / 2) hq₀ (by linarith)
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro z hz hzt hband
  obtain ⟨κb, s, p, hκb, hconv, hbev⟩ := hband
  have hs : Tendsto s atTop (𝓝 (z.time : ℝ)) := hconv.tendsto_time
  have hφκ : Tendsto (fun m => φ (κb m)) atTop atTop := (hZ.1.comp hκb).tendsto_atTop
  have hlo : ∀ᶠ m in atTop, -4 < s m := hs.eventually (lt_mem_nhds (by linarith [hzt.1]))
  have hhi : ∀ᶠ m in atTop, s m < t₂ / 2 := hs.eventually (gt_mem_nhds (by linarith [hzt.2]))
  refine htr Y _ ((h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD)
    φ R C hZ κ Rad hRad (-3) M hshift hS κb hκb s p z hz ⟨hzt.1, by linarith [hzt.2]⟩ hconv c hc
    ?_
  filter_upwards [hφκ.eventually hev, hbev, hlo, hhi] with m h1 h2 h3 h4
  exact h1 (p m) (s m) ⟨h3.le, h4.le⟩ (by linarith [h2.1]) (by linarith [h2.2])

end RicciFlow.Bamler.Structure
