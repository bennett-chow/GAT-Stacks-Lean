/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting

/-! # The slice engine over limit rows, closed over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection `subsec_setup_limit` and
`Cor_RRstar_RR` (line 5264); Bamler II (Inventiones 2023), Theorem 9.21 (arXiv numbering
9.31, smooth convergence on `ℛ*`) and Theorem 9.58.

The frozen engine `LimitRowSliceEngineStatement E` (`RegularPartEngineRow.lean`) is closed
here (`limitRowSliceEngine_of_children`) over three children. Route: for a regular chart `c`
of the limit and a chart time `s < 0`, take the window `Ioo (s - 1) 0`; a far tail of the
sequence restricted to the window satisfies `Setting`
(`IsLimitRowSlabLimit.exists_setting_restrict`). Every point of the slice of `c` at `s` is a
regular point of `R` (the chart times are a neighbourhood of `s`, child 1), hence a regular
point of the window flow (`limitRowWindowPoint_mem_regularPart`), hence a point of smooth
convergence `ℛ*` (child 2, `Cor_RRstar_RR`). On a slice inside `ℛ*` Theorem 9.21 gives the
slice convergence (child 3). An empty chart carries a trivial slice convergence
(`SliceConvergence.nonempty_of_isEmpty`) and the dimension clause is vacuous.

## Children

* `LimitRowChartTimesNhdStatement E` (child 1, metric-flow geometry of the limit): a
  nonempty regular chart of the limit has a neighbourhood of every chart time `s < 0` in
  its chart times. (The chart image is open in the natural topology, whose basic sets are
  two-sided `P*`-balls; in the limit, H-concentration and the full support of `ν^∞` give
  points at all nearby earlier and later times inside small `P*`-balls.)
* `LimitRowRegularStarStatement E` (child 2, `Cor_RRstar_RR`, `ℛ ⊆ ℛ*`): on every window
  where `Setting` holds, every regular point of the window limit flow is a point of smooth
  convergence. The limit-row form of `BadRowRegularStarStatement`.
* `LimitRowSmoothSetSliceStatement E` (child 3, Theorem 9.21 = arXiv 9.31 at one slice): if
  the slice of a nonempty regular chart `c` at a window time `s` lies in `ℛ*`, then
  `c.dim = dim E` and the rows at times `Tᵢ + s` converge to `(c.Carrier, c.metric s)` along
  the whole sequence `φ` in the sense of `SliceConvergence`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The empty slice -/

/-- **An empty manifold carries a slice convergence**: empty domains, and every field is
vacuous. -/
theorem SliceConvergence.nonempty_of_isEmpty {Y : ℝ} (X : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (t : ℝ) {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [IsEmpty N]
    (g : SmoothRiemannianMetric (𝓡 d) N) : Nonempty (SliceConvergence X φ t g) :=
  ⟨{ domain := fun _ => ∅
     domain_open := fun _ => isOpen_empty
     exhausts := fun _ _ => Eventually.of_forall fun _ z _ => isEmptyElim z
     chart := fun _ z => isEmptyElim z
     chart_smooth := fun _ _ hz => hz.elim
     chart_injOn := fun _ => injOn_empty _
     metric_converges := fun c _ _ _ _ _ _ _ =>
       ⟨0, fun _ _ _ _ x _ => isEmptyElim (c.symm x.1)⟩
     radius_lower := fun _ _ => ⟨1, one_pos, Eventually.of_forall fun _ z _ => isEmptyElim z⟩
     density_lower := fun _ _ =>
       ⟨1, one_pos, 1, one_pos, Eventually.of_forall fun _ _ _ z _ => isEmptyElim z⟩ }⟩

/-! ## The children -/

variable (E) in
/-- **Child 1 (chart times are a neighbourhood below the top).** Along an `𝔽`-limit of limit
rows with tolerances tending to zero, every nonempty regular chart `c` of the limit has a
neighbourhood of each chart time `s < 0` in its chart times (so its slice points are regular
points, journal Definition 9.11).

Why true: the image of `c` is open in the natural topology, whose basic sets are two-sided
`P*`-balls `P*(x; r)`. If `s` were the greatest chart time, at `x = c(y, s)` the ball
`P*(x; r')` would contain a point `z` at a time in `(s, s + r'²]`: by the reproduction
formula and the full support of `ν^∞_s` some `z ∈ X_{s+δ}` has `ν_{z;s}(B(x, r'/4)) ≥ m/2`,
`m = ν^∞_s(B(x, r'/4)) > 0`, and `H`-concentration bounds `d_{W₁}(δ_x, ν_{z;s})` by
`√(4Hδ/m + r'²/8) < r'` for small `δ`. Symmetrically an `H`-center of `ν_{x;s-δ}` lies in
`P*(x; r')` at the earlier time `s - δ`. Either point lies outside the chart image. -/
def LimitRowChartTimesNhdStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < 0 → Nonempty c.Carrier →
        c.times ∈ 𝓝[R.times] s

variable (E) in
/-- **Child 2 (`Cor_RRstar_RR`, `ℛ ⊆ ℛ*`, Bamler III l.5264).** For every `𝔽`-limit
`(φ, R, C)` of limit rows with tolerances tending to zero, every window `Ioo a 0` and tail `M`
on which `Setting` of Bamler II, Section 9.4 holds, every regular point of the window limit
flow is a point of smooth convergence. The limit-row form of `BadRowRegularStarStatement`;
the source states it in the general setting `subsec_setup_limit` of limit rows. -/
def LimitRowRegularStarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      (limitRowWindow Z φ R M a none).flow.regularPart ⊆
        smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn hcompat

variable (E) in
/-- **Child 3 (Bamler II, Theorem 9.21 = arXiv 9.31, at one slice).** For an `𝔽`-limit
`(φ, R, C)` of limit rows with tolerances tending to zero, a window `Ioo a 0` and a tail `M`
on which `Setting` holds, and a nonempty regular chart `c` of the limit whose slice at a
window time `s` lies in `ℛ*`: the chart has dimension `dim E`, and the rows at times `Tᵢ + s`
converge to `(c.Carrier, c.metric s)` along `φ` (`SliceConvergence`).

Why true: Theorem 9.21 gives an exhaustion `U₁ ⊂ U₂ ⊂ ⋯` of `ℛ*` and time-preserving
diffeomorphisms `ψ_i` onto open sets of the tail rows, for the whole tail sequence, with
`ψ_i^* g_i → g^∞`, `ψ_i^* ∂_t → ∂_t` and `ψ_i^* K_i → K^∞` in `C^∞_loc`; the limit charts are
compatible with `c` (`RegularPartsCompatible`), the slice of `c` at `s` is a subset of `ℛ*_s`
of dimension `dim E` (the rows' dimension), and restricting `ψ_i` to it gives the spatial
charts and the metric convergence. The radius floor follows from the uniform curvature bound
on a compact space-time neighbourhood and Theorem 9.21(c) (nearby row points converge into
`ℛ*`); the density floor from `K^∞ > 0` on `ℛ` (strong maximum principle and full support of
`ν^∞`) and `ψ_i^* ∂_t → ∂_t`. The finitely many indices before the tail get empty domains. -/
def LimitRowSmoothSetSliceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
        (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times) (hsw : s ∈ Ioo a 0),
      (∀ y : c.Carrier, limitRowWindowPoint Z φ R M a (c.times_subset hs) hsw
          (c.slice ⟨s, hs⟩ y) ∈
        smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn hcompat) →
      Nonempty c.Carrier →
      c.dim = Module.finrank ℝ E ∧ Nonempty (SliceConvergence Z φ s (c.metric s))

/-! ## The glue -/

/-- **The engine `LimitRowSliceEngineStatement E` over the three children.** -/
theorem limitRowSliceEngine_of_children
    (hT : LimitRowChartTimesNhdStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hsl : LimitRowSmoothSetSliceStatement.{u} E) :
    LimitRowSliceEngineStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ c s hs hs0
  by_cases hne : Nonempty c.Carrier
  · obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ (s - 1)
    obtain ⟨hlt, hS⟩ := hN N le_rfl
    have hsw : s ∈ Ioo (s - 1) 0 := ⟨by linarith, hs0⟩
    have hI := hS.ordConnected_times
    have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
    have hcompat := hS.regularPartsCompatible'
    have hnhd := hT Y Z hlim φ R C hZ c s hs hs0 hne
    have hpts : ∀ y : c.Carrier, limitRowWindowPoint Z φ R N (s - 1) (c.times_subset hs) hsw
        (c.slice ⟨s, hs⟩ y) ∈ smoothSet (limitRowWindowCorrespondence Z φ R C N (s - 1))
          (∅ ∩ Ioo (s - 1) 0) hI hIn hcompat := by
      intro y
      have hreg : (⟨⟨s, c.times_subset hs⟩, c.slice ⟨s, hs⟩ y⟩ : R.flow.SpaceTime) ∈
          R.flow.regularPart := ⟨c, hnhd, ⟨(y, ⟨s, hs⟩), rfl⟩⟩
      exact hstar Y Z hlim φ R C hZ (s - 1) N hS hI hIn hcompat
        (limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 N (s - 1) (c.times_subset hs) hsw
          _ hreg)
    obtain ⟨hd, hL⟩ := hsl Y Z hlim φ R C hZ (s - 1) N hlt hS hI hIn hcompat c s hs hsw hpts hne
    exact ⟨fun _ => hd, hL⟩
  · have : IsEmpty c.Carrier := not_nonempty_iff.mp hne
    exact ⟨fun h => absurd h hne, SliceConvergence.nonempty_of_isEmpty Z φ s (c.metric s)⟩

end RicciFlow.Bamler.Structure
