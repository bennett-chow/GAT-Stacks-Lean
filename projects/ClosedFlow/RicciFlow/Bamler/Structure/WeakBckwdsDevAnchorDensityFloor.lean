/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabAnchor
import RicciFlow.Bamler.Structure.LimitRowSubseqSlabLimitProof
import RicciFlow.Bamler.Structure.RepointedKernelDensityPointLimitChildren
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsDensity

/-! # Child 3a-D, the pole density floor, split by contradiction through an `𝔽`-limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7293–7296; Bamler II, arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`: Section 6 (compactness of
conjugate heat flows at bounded `W₁`-distance, Theorems 6.45 and 6.49), `Thm_conv_parab_nbhd`
(Theorem 9.58) and `Thm_smooth_convergence` (Theorem 9.31); Bamler I, arXiv:2008.07093v3,
`Prop_Var_location_Ric_bound` (location of the kernel under a Ricci bound).

`weakBckwdsDevAnchorDensityFloor_of_children` proves the frozen
`WeakBckwdsDevAnchorDensityFloorStatement` (`WeakBckwdsDevForwardSlabAnchor.lean`) over four
children. The route is by contradiction: if no `δ` works, a subsequence `κ` has
`K(pᵢ, Tᵢ; x'ᵢ, Tᵢ + s₀) < 1/(k + 1)` at `i = κ k`; the rows along `κ` are limit rows
(`WeakBckwdsRowHyps.limitRow`) with an `𝔽`-limit `(φ, R, C)` (proved `limitRowSubseqSlabLimit`).

* **(R) Radius floor at `Tᵢ + s₀`** (`WeakBckwdsDevAnchorRadiusFloorStatement`, open, row level):
  `|Rm| ≤ η(n)` on `B_{Tᵢ}(x, 10) × [Tᵢ - 100, Tᵢ]` gives `r_Rm(x, Tᵢ + s₀) ≥ 1` for every
  `s₀ ∈ (-1, 0)`. The proved `weakBckwdsDevAnchor_radius` covers only `|s₀| ≤ 1/(4(n² + 1))`.
* **(W) `W₁` bound of the point against the pole kernel** (`WeakBckwdsDevAnchorKernelW1Statement`,
  open, row level): `∫ d_{Tᵢ+s₀}(x, ·) dν_{pᵢ,Tᵢ; Tᵢ+s₀} ≤ D₁(n, Rd, s₀)`.
* **(P) Point compactness from a `W₁` bound** (`WeakBckwdsDevAnchorPointLimitStatement`, open,
  limit-row level): row points at the fixed relative time `s₀` with a radius floor and a `W₁`
  bound against the pole kernel subconverge within `C` to a point of `ℛ` at time `s₀`. This is
  the missing piece named in the parent's docstring: the proved `limitRowAlongCaptureSubconverge`
  asks for the density floor itself.
* **(U) Upper bounds pass to `v^∞`** (`WeakBckwdsDevAnchorUpperPassStatement`, limit-row level):
  if row points converge within `C` to `x∞ ∈ ℛ`, `𝔱x∞ = s₀ < 0`, and their pole kernels are
  eventually `≤ c`, then `v^∞(x∞) ≤ c`. The mirror of the proved `limitRowWindowDensityPass`
  (lower bounds), moved to `C` as in the proof of `repointedMovingKernelTendsto`.
* **Positivity, proved here** (`limitRowStarDensity_pos_of_mem_regularPart`): `v^∞ > 0` on `ℛ`
  at negative times (strong maximum principle and full support,
  `nonterminalDensity_pos_of_mem_regularPart`); no `ℛ* ⊆ ℛ` is used.

The glue: along the sub-subsequence of (P), the kernels are `< 1/(k + 1)`, so (U) gives
`v^∞(x∞) ≤ c` for every `c > 0`, against positivity.

No `Thm214Nash`, `hBoot`, `Box210`, `NoncollapsedRFLimit*` consumer of `hBoot`, all-`φ` or
all-`Δ` input; neither `ℛ = ℛ*` nor `ℛ* ⊆ ℛ`. `ℛ ⊆ ℛ*` enters (U) only through
`limitRowRegularStar`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (R): the radius floor at `Tᵢ + s₀` for every `s₀ ∈ (-1, 0)`** (row level).

There is `η = η(n) > 0` such that for rows satisfying (i)–(v) with windows `D > 1`, a row
index `i` and a point `x` with `|Rm| ≤ η` on `B_{Tᵢ}(x, 10) × [Tᵢ - 100, Tᵢ]`, the limit row
has `r_Rm(x, Tᵢ + s₀) ≥ 1` for every `s₀ ∈ (-1, 0)`.

*Why true (route).* The time window: `[Tᵢ + s₀ - 1, Tᵢ + s₀ + 1] ∩ [kernelStart, Tᵢ]` lies in
`[Tᵢ - 2, Tᵢ] ⊆ [Tᵢ - 100, Tᵢ]`, where `|Rm| ≤ η ≤ 1`. The ball: `|Ric| ≤ c(n) η` on
`B_{Tᵢ}(x, 10) × [Tᵢ - 100, Tᵢ]`, so as long as a curve of `g_{Tᵢ+s₀}`-length `< 1` from `x`
stays in `B_{Tᵢ}(x, 10)`, its `g_{Tᵢ}`-length is `< e^{c(n) η}` (the flow runs forward over a
time `|s₀| < 1`); a continuity argument then gives `B_{Tᵢ+s₀}(x, 1) ⊆ B_{Tᵢ}(x, 10)` once
`e^{c(n) η} < 10`. Library inputs: the distance-distortion files (`DistanceExpansion*`) and the
`IsCurvatureRadius` packaging used in `weakBckwdsDevAnchor_radius`.

*Refute verdict.* True as stated, not vacuous (flat rows: `r_Rm = ∞`). The proved
`curvatureRadius_sq_le_sq_add_time` route only reaches `|s₀| < 50/(n² + 1)`; the uniform
version needs the ball comparison above, not the radius modulus. Only times in the carrier
`[kernelStart, Tᵢ]` are read, so the forward part of the two-sided radius is void past `Tᵢ`. -/
def WeakBckwdsDevAnchorRadiusFloorStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n → ∃ η : ℝ, 0 < η ∧
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ) (hD : ∀ i, 1 < D i) (i : ℕ) (x : (X i).data.M),
    WeakBckwdsDevCurvSmall (X i) x η →
    ∀ s₀ ∈ Ioo (-1 : ℝ) 0,
      ENNReal.ofReal 1 ≤ curvatureRadius (h.limitRow hD i).S x ((h.limitRow hD i).T + s₀)

variable (E) in
/-- **Child (W): the `W₁` bound of the point against the pole kernel at `Tᵢ + s₀`** (row level;
Bamler I `Prop_Var_location_Ric_bound` and the monotonicity of `d_{W₁}` under the conjugate heat
flow).

For `Rd` and `s₀ ∈ (-1, 0)` there is `D₁` such that for rows satisfying (i)–(v) with windows
`D > 1`, every row index `i` and point `x` with `d_{Tᵢ}(pᵢ, x) ≤ Rd` and `|Rm| ≤ 1/100` on
`B_{Tᵢ}(x, 10) × [Tᵢ - 100, Tᵢ]`:
`∫ d_{Tᵢ+s₀}(x, z) dν_{pᵢ,Tᵢ; Tᵢ+s₀}(z) ≤ D₁`.

*Why true (route).* The integral is `d_{W₁}(δ_x, ν_{pᵢ,Tᵢ; Tᵢ+s₀})` (the only coupling with a
Dirac mass is the product), and
`d_{W₁}(δ_x, ν_{p}) ≤ d_{W₁}(δ_x, ν_{x,Tᵢ; Tᵢ+s₀}) + d_{W₁}(ν_{x,Tᵢ; Tᵢ+s₀}, ν_{p})`. The first
term is `≤ C(n, s₀)` by `kernel_worldline_wasserstein_le_on` (`IntervalKernelLocation.lean`) at
`r = √|s₀|`, with `|Ric| ≤ c(n)/100` from the curvature hypothesis; the second is
`≤ d_{Tᵢ}(x, pᵢ) ≤ Rd` by `IsEvolvingHeatKernel.wassersteinOne_two_poles_mono`. So
`D₁ = Rd + C(n, s₀)`.

*Refute verdict.* True as stated. `weakBckwdsDevDist` is the `toReal` of the extended distance,
finite on the connected closed rows, so the hypothesis is not a junk `0`. The kernel is read at
`Tᵢ + s₀ ∈ (Tᵢ - 1, Tᵢ)`, inside the kernel slab `[kernelStart, Tᵢ]` of length `≥ Dᵢ > 1`.
`D₁` may depend on `s₀` (and must not depend on `i`). -/
def WeakBckwdsDevAnchorKernelW1Statement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Rd s₀ : ℝ), s₀ ∈ Ioo (-1 : ℝ) 0 → ∃ D₁ : ℝ,
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
    WeakBckwdsRowHyps n Y X D ε y U ψ → (∀ i, 1 < D i) → ∀ (i : ℕ) (x : (X i).data.M),
    weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint x ≤ Rd →
    WeakBckwdsDevCurvSmall (X i) x (1 / 100) →
    ∫⁻ z, riemannianEDistOf ((X i).data.S.base.metric ((X i).time + s₀)) x z
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint ((X i).time + s₀) ≤ ENNReal.ofReal D₁

variable (E) in
/-- **Child (P): point compactness from a `W₁` bound** (Bamler II, Theorems 6.45 and 6.49 for
conjugate heat flows at bounded `W₁`-distance to the pole kernel, and `Thm_conv_parab_nbhd`,
Theorem 9.58).

For an `𝔽`-limit `(φ, R, C)` of limit rows with tolerances tending to `0`, a relative time
`s₀ ∈ (-1, 0)`, row points `x k` of a subsequence `κ` with `r_Rm(x k, T + s₀) ≥ r > 0` and
`∫ d_{T+s₀}(x k, ·) dν_{p,T; T+s₀} ≤ D₁`: along a further subsequence `κ'` the points converge
within `C`, at the relative time `s₀`, to a point `x∞ ∈ ℛ` with `𝔱x∞ = s₀`.

*Why true (route).* By monotonicity of `d_{W₁}` under the conjugate heat flow, the kernels
`ν_{x k, T + s₀; t}` stay within `W₁`-distance `D₁` of the pole kernels for `t ≤ T + s₀`;
Bamler II Section 6 (Theorem 6.45, compactness of conjugate heat flows at bounded distance to a
converging one) gives a further subsequence along which they converge within `C` to a conjugate
heat flow `μ` of `R` on `(-∞, s₀)` with `Var ≤ H_n (s₀ - t)`. The two-sided radius floor makes
the parabolic neighbourhoods `P(x k, T + s₀; r)` uniformly controlled, so (Theorem 9.58,
`Thm_conv_parab_nbhd`, applied at nearby good times and transported along the worldlines) `μ`
is the kernel of a point `x∞` of `R` at time `s₀` which lies in `ℛ`, with
`r_Rm(x∞) ≥ r`; the convergence of kernels is convergence of the points (Definition 6.10).
In the library: the atlas `limitRowAlongCaptureScalar` reads such a limit in a regular chart;
`LimitRowRegularScalePointLimitStatement'` is the potential-floor analogue, whose proof sketch
uses `f ≤ ρ⁻¹` exactly where the `W₁` bound is used here.

*Refute verdict.* Not vacuous (static flat rows; `x k` the basepoints). Without the `W₁` bound
it fails (points escaping to infinity, or into a region that `R` discards; Bamler II journal
Remark 6.21); without the radius floor the limit can be singular. The bound is read at
`T + s₀ ∈ (T - 1, T)`, inside every slab `[T - tolerance⁻¹, T]`. Risk: future continuity of `R`
at `s₀` is not assumed; it is supplied locally by the two-sided radius floor. Size estimate:
more than 400 lines; next split (P1) kernel subconvergence at bounded `W₁` (Section 6),
(P2) the limit flow is a point kernel at a regular point (Theorem 9.58). -/
def WeakBckwdsDevAnchorPointLimitStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
    ∀ (s₀ r D₁ : ℝ), s₀ ∈ Ioo (-1 : ℝ) 0 → 0 < r →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : ∀ k, (Z (φ (κ k))).M,
      (∀ k, ENNReal.ofReal r ≤
        curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T + s₀)) →
      (∀ k, ∫⁻ z, riemannianEDistOf ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s₀))
          (x k) z ∂conjugateKernelMeasure (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).K
            (Z (φ (κ k))).T (Z (φ (κ k))).p ((Z (φ (κ k))).T + s₀) ≤ ENNReal.ofReal D₁) →
      ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ xinf : R.flow.SpaceTime,
        xinf ∈ R.flow.regularPart ∧ (xinf.time : ℝ) = s₀ ∧
        LimitRowAlongPointsConverge C (κ ∘ κ') (fun _ => s₀) (fun k => x (κ' k)) xinf

variable (E) in
/-- **Child (U): upper bounds of the row pole kernels pass to `v^∞`** (Bamler II Theorem 9.31(c),
the convergence of the pole densities on `ℛ*`).

For an `𝔽`-limit `(φ, R, C)` of limit rows, row points `x k` of a subsequence `κ` converging
within `C`, at the relative time `s₀ < 0`, to `x∞ ∈ ℛ` with `𝔱x∞ = s₀`: if the pole kernels
`K(p, T; x k, T + s₀)` are eventually `≤ c`, then `v^∞(x∞) ≤ c`.

*Why true (route).* The mirror image of the proved `limitRowWindowDensityPass` (lower bounds):
on the window `(s₀ - 1, 0)` of a far tail, `x∞ ∈ ℛ*` by `limitRowRegularStar`; an atlas member
at `x∞` (`exists_atlas_point`) and `ConvergenceChart.density_tendsto_before` make the chart
values of the row pole kernels at the chart coordinates of `x k` converge to `v^∞(x∞)`
(continuity of `v^∞`, `RegularChart.continuousAt_pullFun_of_isChartDensityBefore`); then
`le_of_tendsto` in place of `ge_of_tendsto`. The move from `C` to the window is that of the
proof of `repointedMovingKernelTendsto`.

*Refute verdict.* True as stated, and not vacuous. `x∞ ∈ ℛ` is needed (on the singular set
`v^∞` is a junk `0` and the statement would still hold, but the pass would not be justified).
Only eventual bounds are read; `s₀ < 0` keeps the kernel off the pole time. -/
def WeakBckwdsDevAnchorUpperPassStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))) (hZ : IsLimitRowSlabLimit Z φ R C),
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (s₀ : ℝ) (x : ∀ k, (Z (φ (κ k))).M)
      (xinf : R.flow.SpaceTime), xinf ∈ R.flow.regularPart → (xinf.time : ℝ) = s₀ → s₀ < 0 →
      LimitRowAlongPointsConverge C κ (fun _ => s₀) x xinf →
      ∀ c : ℝ, (∀ᶠ k in atTop, (Z (φ (κ k))).K (Z (φ (κ k))).p (Z (φ (κ k))).T (x k)
          ((Z (φ (κ k))).T + s₀) ≤ c) →
        limitRowStarDensity R hZ.2.1 xinf ≤ c

/-! ## Positivity of `v^∞` on `ℛ` -/

/-- **`v^∞ > 0` at regular points of negative time** (strong maximum principle and full support,
`nonterminalDensity_pos_of_mem_regularPart`). -/
theorem limitRowStarDensity_pos_of_mem_regularPart (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hR : R.times = Iic 0) {x : R.flow.SpaceTime} (hx : x ∈ R.flow.regularPart)
    (hx0 : (x.time : ℝ) < 0) : 0 < limitRowStarDensity R hR x := by
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hI₀ : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hpos := nonterminalDensity_pos_of_mem_regularPart R hI₀ hx
    ⟨(x.time : ℝ) - 1, hmem _ (by linarith), by linarith⟩ ⟨0, hmem 0 le_rfl, hx0⟩
  have hJ : R.times ∩ Iio 0 = nonterminalTimes R.times := by
    ext t
    refine ⟨fun h => ⟨h.1, 0, hmem 0 le_rfl, h.2⟩, fun h => ⟨h.1, ?_⟩⟩
    obtain ⟨r, hr, htr⟩ := h.2
    have hr0 : r ≤ 0 := by rw [hR] at hr; exact hr
    exact lt_of_lt_of_le htr hr0
  have heq : limitRowStarDensity R hR = nonterminalDensity hI₀ R.conjugate :=
    regularPartConjugateDensity_congr_times R.conjugate hJ _ _ _ _
  rw [heq]
  exact hpos

/-! ## The closure -/

/-- **`WeakBckwdsDevAnchorDensityFloorStatement` (3a-D) over (R), (W), (P) and (U).** See the
module docstring. -/
theorem weakBckwdsDevAnchorDensityFloor_of_children
    (hR : WeakBckwdsDevAnchorRadiusFloorStatement.{u} E)
    (hW : WeakBckwdsDevAnchorKernelW1Statement.{u} E)
    (hP : WeakBckwdsDevAnchorPointLimitStatement.{u} E)
    (hU : WeakBckwdsDevAnchorUpperPassStatement.{u} E) :
    WeakBckwdsDevAnchorDensityFloorStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h Rd x' hdist hcurv s₀ hs₀
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨η, hη, hrad⟩ := hR n hdim h2n
  obtain ⟨D₁, hw1⟩ := hW n hdim h2n Rd s₀ hs₀
  by_contra hne
  -- the bad subsequence
  have hgood : ∀ᶠ i in atTop, 1 < D i ∧
      weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd ∧
      WeakBckwdsDevCurvSmall (X i) (x' i) (1 / 100) ∧ WeakBckwdsDevCurvSmall (X i) (x' i) η :=
    (h.window_tendsto.eventually_gt_atTop 1).and
      (hdist.and ((hcurv _ (by norm_num)).and (hcurv η hη)))
  have hfreq : ∀ k : ℕ, ∃ᶠ i in atTop,
      (X i).kernel (X i).data.basepoint (X i).time (x' i) ((X i).time + s₀) <
          1 / ((k : ℝ) + 1) ∧ (1 < D i ∧
        weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ Rd ∧
        WeakBckwdsDevCurvSmall (X i) (x' i) (1 / 100) ∧
        WeakBckwdsDevCurvSmall (X i) (x' i) η) := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have h1 : ¬ ∀ᶠ i in atTop, 1 / ((k : ℝ) + 1) ≤
        (X i).kernel (X i).data.basepoint (X i).time (x' i) ((X i).time + s₀) :=
      fun hev => hne ⟨_, hk, hev⟩
    rw [Filter.not_eventually] at h1
    exact (h1.mono fun i hi => not_le.mp hi).and_eventually hgood
  obtain ⟨κ, hκ, hκP⟩ := Filter.extraction_forall_of_frequently hfreq
  -- the rows along `κ` as limit rows, and an `𝔽`-limit
  have h' := h.comp hκ.tendsto_atTop
  have hD' : ∀ k, 1 < D (κ k) := fun k => (hκP k).2.1
  set Z := h'.limitRow hD' with hZdef
  have hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) := h'.limitRow_tolerance_tendsto hD'
  obtain ⟨φ, hφ, R, C, hZ⟩ := limitRowSubseqSlabLimit Y Z hlim id strictMono_id
  -- the point limit
  have hradk : ∀ k, ENNReal.ofReal 1 ≤ curvatureRadius (Z ((id ∘ φ) (id k))).S
      (x' (κ (φ k))) ((Z ((id ∘ φ) (id k))).T + s₀) := fun k =>
    hrad Y _ _ _ _ _ _ h' hD' (φ k) (x' (κ (φ k))) (hκP (φ k)).2.2.2.2 s₀ hs₀
  have hw1k : ∀ k, ∫⁻ z, riemannianEDistOf ((Z ((id ∘ φ) (id k))).S.base.metric
        ((Z ((id ∘ φ) (id k))).T + s₀)) (x' (κ (φ k))) z
        ∂conjugateKernelMeasure (Z ((id ∘ φ) (id k))).S.base.metric (Z ((id ∘ φ) (id k))).K
          (Z ((id ∘ φ) (id k))).T (Z ((id ∘ φ) (id k))).p ((Z ((id ∘ φ) (id k))).T + s₀) ≤
        ENNReal.ofReal D₁ := fun k =>
    hw1 Y _ _ _ _ _ _ h' hD' (φ k) (x' (κ (φ k))) (hκP (φ k)).2.2.1 (hκP (φ k)).2.2.2.1
  obtain ⟨κ', hκ', xinf, hreg, htime, hconv⟩ := hP Y Z hlim (id ∘ φ) R C hZ s₀ 1 D₁ hs₀
    one_pos id strictMono_id (fun k => x' (κ (φ k))) hradk hw1k
  -- the kernels along the limit tend to `0`
  have hpos := limitRowStarDensity_pos_of_mem_regularPart R hZ.2.1 hreg
    (by rw [htime]; exact hs₀.2)
  have hle : ∀ c : ℝ, 0 < c → limitRowStarDensity R hZ.2.1 xinf ≤ c := by
    intro c hc
    refine hU Y Z hlim (id ∘ φ) R C hZ (id ∘ κ') (strictMono_id.comp hκ') s₀
      (fun k => x' (κ (φ (κ' k)))) xinf hreg htime hs₀.2 hconv c ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hc
    filter_upwards [eventually_ge_atTop N] with k hk
    have hmono : k ≤ φ (κ' k) := (hφ.comp hκ').id_le k
    have hb := (hκP (φ (κ' k))).1
    have hkN : (N : ℝ) ≤ (φ (κ' k) : ℝ) := by exact_mod_cast hk.trans hmono
    have hdiv : 1 / ((φ (κ' k) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (hb.trans_le (hdiv.trans hN.le)).le
  linarith [hle _ (half_pos hpos)]

end RicciFlow.Bamler.Structure
