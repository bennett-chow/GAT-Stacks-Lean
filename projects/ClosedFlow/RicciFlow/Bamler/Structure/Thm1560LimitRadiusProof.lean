/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffProof
import RicciFlow.Bamler.Structure.Thm1528WindowChildrenClosed

/-! # The radius on the limit (`Thm1560LimitRadiusStatement`), over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 15.16 (`Lem_tdrrm`, l.4741–4760)
and Lemma 15.27(a) (`Lem_eta_r_on_RR`(a), l.4952–4958), for the radius used in Claim 15.65.

## Proof of `Thm1560LimitRadiusStatement` (assembly, proved here)

1. **Selection (proved).** Along a subsequence `φ ∘ ψ`, with `C` reindexed along `ψ`, the
   curvature radii of the rows on their slabs `[shiftStart, 0]` (`selbrSlabRadius`, the radius
   of `limitRowWindowNashSupportRow'`) converge, on every window `(a, 0)` of every far tail
   with its `Setting` and along every family converging within the window correspondence, to
   one function `r̃` (`thm1560_exists_slabWindowRadius`, from the proved diagonal selection
   `exists_subseq_selbrWindowConv`, `thm1560WindowPointSelection`, `thm1560WindowCompare` and
   `thm1560WindowFamilyExtension`). This is `Lem_tdrrm`(a) for the subsequence, recorded as
   `Thm1560IsSlabWindowRadius`. The subsequence is kept explicit (`φ' = φ ∘ ψ`), so that the
   points of `ℛ*` for `φ` can be compared with those for `φ ∘ ψ` in (i).
2. **Properties (children).** The seven clauses of `Thm1560IsLimitRadius` are stated for every
   `r̃` with `Thm1560IsSlabWindowRadius`, one child per clause of the source:
   * `Thm1560SlabRadiusPosStatement` — (i), `Lem_tdrrm`(c), `r̃ > 0` on `ℛ*`;
   * `Thm1560SlabRadiusContinuousStatement` — (ii), continuity of `r̃` on `𝒳_{<0}`;
   * `Thm1560SlabRadiusSliceLipschitzStatement` — (iii), `Lem_tdrrm`(e);
   * `Thm1560SlabRadiusTimeStatement` — (iv), `Lem_tdrrm`(f);
   * `Thm1560SlabRadiusUnscathedStatement` — (v), `Lem_tdrrm`(g);
   * `Thm1560SlabRadiusSuperlevelStatement` — (vi), `Lem_tdrrm`(h);
   * `Thm1560SlabRadiusVolumeStatement` — (vii), `Lem_eta_r_on_RR`(a).
3. `thm1560LimitRadius_of_children` combines them for the one selected `r̃`.

The clause characterises `r̃` at every point of negative time (every such point is the limit
of a window family, `SelbrFamilyExtension`); every clause of `Thm1560IsLimitRadius` concerns
only points of negative time, so each child is a statement about the radius `r̃` of the
source, for the subsequence `φ ∘ ψ`. The rows are read on slabs ending at their pole, as in
the source's `I_i = (-T_i, 0]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The selected radius -/

/-- **`Lem_tdrrm`(a) for the subsequence `φ ∘ ψ`** (Bamler III, l.4743): `ψ` is strictly
increasing and on every window `(a, 0)` of every far tail of `φ ∘ ψ` (with `C` reindexed along
`ψ`) with its `Setting`, along every family converging within the window correspondence to
`z`, the slab curvature radii `selbrSlabRadius` converge to `rad z`. -/
def Thm1560IsSlabWindowRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (ψ : ℕ → ℕ) (rad : R.flow.SpaceTime → ℝ≥0∞) : Prop :=
  StrictMono ψ ∧ ∀ z, SelbrWindowConv Z φ R C (selbrSlabRadius Z R) ψ z (rad z)

/-- **The selection of `r̃`** (Bamler III, `Lem_tdrrm`(a), proof l.4770–4860; proved): the
diagonal selection `exists_subseq_selbrWindowConv` for the slab radius, with the proved point
selection and extension. -/
theorem thm1560_exists_slabWindowRadius [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) :
    ∃ (ψ : ℕ → ℕ) (rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ rad := by
  obtain ⟨ψ, hψ, rad, hrad⟩ := exists_subseq_selbrWindowConv hlim hZ (selbrSlabRadius Z R)
    (thm1560WindowPointSelection Y Z hlim φ R C hZ)
    (thm1560WindowExtension_of_children thm1560WindowCompare thm1560WindowFamilyExtension
      Y Z hlim φ R C hZ)
  exact ⟨ψ, rad, hψ, hrad⟩

/-! ## The children -/

variable (E) in
/-- **Child (i): `r̃ > 0` on `ℛ*`** (Bamler III, `Lem_tdrrm`(c), l.4746). Every point of
`ℛ*` of a window of `φ` (with its `Setting`) has `r̃ > 0`, for `r̃` selected along `φ ∘ ψ`.

*Why true.* A point of `ℛ*` for `φ` on the window `(a, 0)` is a point of `ℛ*` for `φ ∘ ψ`
on the same window of a far tail (smooth convergence passes to subsequences). There the rows
converge smoothly near the point, so `|Rm| ≤ c⁻²` on a uniform two-sided parabolic
neighbourhood of the approximating row points, whence `r_Rm ≥ c' > 0` along a window family
converging to it (the slab ends are far: `shiftStart → -∞`, the pole is at `0`, and the
window time is `< 0`); its limit is `r̃` by `Thm1560IsSlabWindowRadius`. -/
def Thm1560SlabRadiusPosStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ (a : ℝ) (M : ℕ), (∀ k, (Z (φ (k + M))).shiftStart < a) →
        ∀ hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)),
        ∀ hIn' : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial,
        ∀ {s : ℝ} (hs : s ∈ R.times) (hsw : s ∈ Ioo a 0) (y : R.flow.Slice ⟨s, hs⟩),
          limitRowWindowPoint Z φ R M a hs hsw y ∈
            smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
              hS.ordConnected_times hIn' hS.regularPartsCompatible' →
          0 < Rad ⟨⟨s, hs⟩, y⟩

variable (E) in
/-- **Child (ii): continuity of `r̃` on `𝒳_{<0}`** (Bamler III, `Lem_tdrrm`, l.4743).

*Why true.* The row radii are `1`-Lipschitz in space and satisfy `|∂_t r_Rm²| ≤ C` on the
slabs; passing these bounds to `r̃` through the window convergence (the spatial and temporal
moduli `Thm1560WindowModulusStatement`) gives a uniform local modulus of continuity at every
point of negative time, at singular points as well (`r̃` is small near them). -/
def Thm1560SlabRadiusContinuousStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
        ContinuousOn Rad {z | (z.time : ℝ) < 0}

variable (E) in
/-- **Child (iii): `r̃` is `1`-Lipschitz on every slice** (Bamler III, `Lem_tdrrm`(e),
l.4748).

*Why true.* `r_Rm` is `1`-Lipschitz on every time slice of every row; two points of one slice
of the limit are limits of window families in one window whose slice distances converge to
their distance (the slice isometries of the convergence), and `r̃` is the limit of the radii
along both families. -/
def Thm1560SlabRadiusSliceLipschitzStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ t : R.times, (t : ℝ) < 0 → ∀ x y : R.flow.Slice t,
        Rad (⟨t, x⟩ : R.flow.SpaceTime) ≤ Rad (⟨t, y⟩ : R.flow.SpaceTime) + edist x y

variable (E) in
/-- **Child (iv): `|∂_𝔱 r̃²| ≤ C(n)` along worldlines of `ℛ`** (Bamler III, `Lem_tdrrm`(f),
l.4749).

*Why true.* On the rows `|∂_t r_Rm²| ≤ C(n)` in the barrier sense. A worldline of `ℛ` on a
compact subinterval lies in `ℛ*` (`ℛ ⊆ ℛ*`), where the smooth convergence carries it to
worldlines of the rows, along which `r_Rm²` changes by at most `C(n) |s - t|`; pass to the
limit. On `{r̃ = ∞}` the bound is trivial. -/
def Thm1560SlabRadiusTimeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∃ Cn : ℝ≥0, ∀ {W : Set ℝ}, W.OrdConnected → W ⊆ Iio 0 →
        ∀ γ : ℝ → R.flow.regularPart,
          (thm1560Spacetime R.flow hI hIn hcompat).IsWorldlineOn γ W →
          ∀ s t : W, Rad (γ s).val ^ (2 : ℕ) ≤ Rad (γ t).val ^ (2 : ℕ) + (Cn : ℝ≥0∞) * edist s t

variable (E) in
/-- **Child (v): unscathed backward neighbourhoods of size `r̃`** (Bamler III, `Lem_tdrrm`(g),
l.4750–4755).

*Why true.* This is `Lem_tdrrm`(g) at `x ∈ ℛ_{<0}` with `r̃(x) > 0`: in a window `(a, 0)` with
`a < t(x) - r̃(x)² - 1` of a far tail, Bamler II, Theorem 9.24 at every radius `r < r̃(x)`
gives the finite-radius neighbourhoods (as in `lem1516g_of_rowGeometry`, for the rows
`limitRowWindowNashSupportRow'`), which exhaust the extended one; the window contains the whole
backward part and all of `(t(x), 0)`, so unscathedness passes to `ℛ` of `R.flow`. -/
def Thm1560SlabRadiusUnscathedStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ x : R.flow.regularPart, (thm1560Spacetime R.flow hI hIn hcompat).time x < 0 →
        0 < Rad x.val → ∃ Tstar : ℝ, 0 < Tstar ∧
          (thm1560Spacetime R.flow hI hIn hcompat).IsExtendedOpenUnscathed x (Rad x.val) Tstar

variable (E) in
/-- **Child (vi): compact superlevel sets in `P*`** (Bamler III, `Lem_tdrrm`(h), l.4756–4760).

*Why true.* `Lem_tdrrm`(h): `{r̃ > θ} ∩ P*(x_∞; A, -m) ∩ ℛ_t` has compact closure in `ℛ_t`
(points with `r̃ > θ` carry uniform smooth balls of radius `θ`, and `P*` is bounded). -/
def Thm1560SlabRadiusSuperlevelStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (A m θ : ℝ≥0), 0 < θ →
        ∀ (hb : (x₀.time : ℝ) - (m : ℝ) ∈ R.times) (t : ℝ), (x₀.time : ℝ) - (m : ℝ) ≤ t →
          t < 0 →
          IsCompact (closure (((↑) : (thm1560Spacetime R.flow hI hIn hcompat).slice t →
            R.flow.regularPart) ⁻¹' {q | ENNReal.ofReal (θ : ℝ) < Rad q.val ∧
              q.val ∈ R.flow.parabolicNeighborhood x₀ A m 0 hb}))

variable (E) in
/-- **Child (vii): the volume bounds of Lemma 15.27(a)** (Bamler III, `Lem_eta_r_on_RR`(a),
l.4954–4958), under Assumption 15.6.

*Why true.* `Lem_eta_r_on_RR`(a) for the subsequence `φ ∘ ψ`, which "allows the definition of
`r̃`": the sublevel cover of Proposition 15.26 (`Thm1528FullSublevelCoverPoleStatement`, for
rows read on their slabs ending at the pole) covers `{0 < r̃ ≤ r} ∩ P*(x₀; A, -T)` by
`≤ C r^{-n-2+Δ-ε}` cells `P*(x'; r)`, each of spacetime volume `≤ C r^{n+2}` and slice volume
`≤ C rⁿ` on `ℛ` (Bishop–Gromov on the rows, passed to the limit). The previous worker's route
(`Lem1527Statement`(a) on the support pair of `R.conjugate`, moved to `R` along
`ofConjugateHeatFlowSupportFlowIsometry`) needs the transport of slice volumes along flow
isometries, which the repository does not yet have. -/
def Thm1560SlabRadiusVolumeStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  Lem1527Statement.{u, u} n Δ → CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0) (ε : ℝ), 0 < ε →
        ∀ hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times, ∃ rbar Cv : ℝ, 0 < rbar ∧ 0 ≤ Cv ∧
          ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ rbar →
            (∫⁻ t in R.times, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
                Rad x ≤ (r : ℝ≥0∞) ∧
                (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase}) ≤
              ENNReal.ofReal (Cv * (r : ℝ) ^ ((Δ : ℝ) - ε)) ∧
            ∀ t : ℝ, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
                Rad x ≤ (r : ℝ≥0∞) ∧
                (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} ≤
              ENNReal.ofReal (Cv * (r : ℝ) ^ ((Δ : ℝ) - 2 - ε))

/-! ## The assembly -/

/-- **`Thm1560LimitRadiusStatement` over the seven property children** (Bamler III,
`Lem_tdrrm`, l.4741, and `Lem_eta_r_on_RR`(a), l.4952): the radius is the one selected by
`thm1560_exists_slabWindowRadius`, and each clause of `Thm1560IsLimitRadius` is the
corresponding child at that radius. -/
theorem thm1560LimitRadius_of_children {n Δ : ℕ}
    (hpos : Thm1560SlabRadiusPosStatement.{u} E)
    (hcont : Thm1560SlabRadiusContinuousStatement.{u} E)
    (hlip : Thm1560SlabRadiusSliceLipschitzStatement.{u} E)
    (htime : Thm1560SlabRadiusTimeStatement.{u} E)
    (hunsc : Thm1560SlabRadiusUnscathedStatement.{u} E)
    (hsup : Thm1560SlabRadiusSuperlevelStatement.{u} E)
    (hvol : Thm1560SlabRadiusVolumeStatement.{u} E n Δ) :
    Thm1560LimitRadiusStatement.{u} E n Δ := by
  intro _ hn _ hL hΔ Y Z hlim φ R C hZ hI hIn hcompat
  obtain ⟨ψ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius hlim hZ
  exact ⟨Rad, hpos Y Z hlim φ R C hZ ψ Rad hRad, hcont Y Z hlim φ R C hZ ψ Rad hRad,
    hlip Y Z hlim φ R C hZ ψ Rad hRad, htime Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad,
    hunsc Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad,
    hsup Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad,
    hvol hn hL hΔ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad⟩

end RicciFlow.Bamler.Structure
