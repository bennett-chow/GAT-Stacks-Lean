/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialKernelDefectSliceTimeSplit
import RicciFlow.Bamler.Entropy.PointedPotentialEvolution

/-! # The kernel defect at the slice of a regular point over three pointwise limit identities

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2009.03244v2, Theorem 9.31.

* `LimitRow.radialKernelDefect_eq_split` (proved, every limit row, every slab time `u < 0`):
  with `τ = -u`, `f` the kernel potential at `T + u` and `W = 𝒩_{p,T}(1)`,
  `radialKernelDefect = -4 τR + 4 (τ(R + Δf) - n/2) - 4 (w - W)`, where `w` is Perelman's
  pointwise bracket `τ(2Δf - |∇f|² + R) + f - n`. The proof compares the derivative
  `hasDerivAt_radial_shift` (with no splitting functions) with the potential evolution
  `kernelPotential_earlier_hasDerivAt` (`∂_t f = -Δf + |∇f|² - R + n/(2τ)`).
* `WeakBckwdsDevRowSliceQuantitySmallStatement'`: a row quantity is small at `(p m, t(z))`, in the
  exact setting of `WeakBckwdsDevRowRadialKernelDefectSmallAtSliceStatement'`.
* Three named children, instances of it, one for each limit identity:
  `WeakBckwdsDevRowSliceScalarSmallStatement'` (`τR → 0`: static Ricci energy),
  `WeakBckwdsDevRowSliceTraceSmallStatement'` (`τ(R + Δf) - n/2 → 0`: trace of the tensor
  error), `WeakBckwdsDevRowSliceBracketSmallStatement'` (`w - W → 0`: `selfsimilarScalarError`
  anchored at `𝒩(T - r²)`, `r = 1`).
* `weakBckwdsDevRowRadialKernelDefectSmallAtSlice'_of_leaves` (proved over the three children):
  the frozen child `WeakBckwdsDevRowRadialKernelDefectSmallAtSliceStatement'`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is a binder of any
statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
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

namespace LimitRow

variable {Y : ℝ}

/-- The scaled scalar curvature `τR` at `(x, T + u)`, `τ = -u`. -/
def sliceScalarDefect (Z : LimitRow.{u} E Y) (x : Z.M) (u : ℝ) : ℝ :=
  (-u) * metricScalarAt (Z.S.base.metric (Z.T + u)) x

/-- The trace of the tensor error, `τ(R + Δf) - n/2`, at `(x, T + u)`, `τ = -u`, with `f` the
kernel potential of the pole. -/
def sliceTraceDefect (Z : LimitRow.{u} E Y) (x : Z.M) (u : ℝ) : ℝ :=
  (-u) * (metricScalarAt (Z.S.base.metric (Z.T + u)) x +
      sliceLaplacian Z.S.base.metric (Z.T + u)
        (kernelPotential Z.S.base.metric Z.K (Z.T + u) Z.T Z.p) x) -
    (Module.finrank ℝ E : ℝ) / 2

/-- The pointwise selfsimilar scalar defect `w - W` at `(x, T + u)`, `τ = -u`: Perelman's
bracket `τ(2Δf - |∇f|² + R) + f - n` minus the Nash entropy `𝒩_{p,T}(1)`. -/
def sliceBracketDefect (Z : LimitRow.{u} E Y) (x : Z.M) (u : ℝ) : ℝ :=
  perelmanDifferentialBracket (Z.S.base.metric (Z.T + u)) (-u)
      (kernelPotential Z.S.base.metric Z.K (Z.T + u) Z.T Z.p) x -
    pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p

/-- **The kernel defect splits into the three limit-identity defects**: at a slab time
`u < 0`, `radialKernelDefect = -4 τR + 4 (τ(R + Δf) - n/2) - 4 (w - W)`. -/
theorem radialKernelDefect_eq_split [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y)
    (x : Z.M) {σ : ℝ} (hlo : splittingStart Z.T Z.tolerance 1 < Z.T + σ) (hhi : σ < 0) :
    Z.radialKernelDefect x σ =
      -4 * Z.sliceScalarDefect x σ + 4 * Z.sliceTraceDefect x σ -
        4 * Z.sliceBracketDefect x σ := by
  have h1 := Z.hasDerivAt_radial_shift (k := 0) (fun i => Fin.elim0 i) x hlo hhi
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have hf := (kernelPotential_earlier_hasDerivAt Z.S Z.isSolutionOn Z.regularSlab
    Z.locallySmooth Z.heatKernel ⟨hlo, by linarith⟩ le_rfl Z.p x).comp_const_add Z.T σ
  have hT : HasDerivAt (fun w : ℝ => 4 * (Z.T - (Z.T + w))) (-4) σ := by
    have h := (((hasDerivAt_id σ).const_add Z.T).const_sub Z.T).const_mul (4 : ℝ)
    simpa using h
  have h3 := hT.mul (hf.sub_const (pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p))
  have h4 : HasDerivAt (fun w => Z.radial (fun i : Fin 0 => Fin.elim0 i) (Z.T + w) x)
      (-4 * (kernelPotential Z.S.base.metric Z.K (Z.T + σ) Z.T Z.p x -
          pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p) +
        4 * (Z.T - (Z.T + σ)) *
          (-sliceLaplacian Z.S.base.metric (Z.T + σ)
              (kernelPotential Z.S.base.metric Z.K (Z.T + σ) Z.T Z.p) x +
            normGradSqFun (Z.S.base.metric (Z.T + σ))
              (kernelPotential Z.S.base.metric Z.K (Z.T + σ) Z.T Z.p) x -
            metricScalarAt (Z.S.base.metric (Z.T + σ)) x +
            (Module.finrank ℝ E : ℝ) / (2 * (Z.T - (Z.T + σ))))) σ := by
    convert h3 using 1
    · funext w
      simp [radial]
  have he := h1.unique h4
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_zero] at he
  rw [he]
  unfold sliceScalarDefect sliceTraceDefect sliceBracketDefect perelmanDifferentialBracket
  unfold sliceLaplacian
  have e1 : Z.T - (Z.T + σ) = -σ := by ring
  rw [e1]
  have hσ0 : σ ≠ 0 := hhi.ne
  field_simp
  ring

end LimitRow

/-! ## The generic pointwise leaf and its three instances -/

variable (E) in
/-- **A row quantity is small at the slice of a regular point.** In the exact setting of
`WeakBckwdsDevRowRadialKernelDefectSmallAtSliceStatement'` (no band): for every `η > 0`,
eventually in `m`, `|Q (rows (φ (κ m))) (p m) t(z)| ≤ η`. The three instances below are the
limit identities; this definition only fixes the common setting. -/
def WeakBckwdsDevRowSliceQuantitySmallStatement'
    (Q : (Y : ℝ) → (Z : LimitRow.{u} E Y) → Z.M → ℝ → ℝ) : Prop :=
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
    ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
      (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
  ∀ η : ℝ, 0 < η →
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∀ᶠ m in atTop,
      |Q Y (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))) (p m)
        ((z : R.flow.SpaceTime).time : ℝ)| ≤ η

variable (E) in
/-- **The static limit identity `R∞ = 0`, at the row level** (Bamler III, l.5753; Bamler II
Theorem 9.31). In the setting of `WeakBckwdsDevRowRadialKernelDefectSmallAtSliceStatement'`,
`τR` at `(p m, Tⱼ + t(z))` tends to `0`.

*Why true (route).* The rows are `εⱼ`-static (`WeakBckwdsRowHyps.static`, `εⱼ → 0`): the
conjugate-weighted Ricci energy over the band tends to `0`. Near `z` the rows converge smoothly
in a `σ`-window around the slice `t(z)` (`SliceConvergence.chart_spacetime_data`), with a kernel
floor `c₀ > 0`, so the weight `dν` dominates `c₀ dvol` on chart images; the limit `R∞` is
continuous and its integral over the window vanishes, so `R∞ = 0` near `z`. The points `p m` are
captured in a chart image of a compact neighbourhood of `z` at the interior time `t(z)` (the
shared capture gap, `LimitRowSliceChartCaptureAtRegular.lean`), and `Rⱼ(p m) → R∞(z)` by
`C²` convergence. Sub-subsequence principle.

*Refute check.* Flat Gaussian and static flat cones: `R ≡ 0`. -/
def WeakBckwdsDevRowSliceScalarSmallStatement' : Prop :=
  WeakBckwdsDevRowSliceQuantitySmallStatement'.{u} E
    (fun _ Z x s => Z.sliceScalarDefect x s)

variable (E) in
/-- **The trace limit identity `τ(R∞ + Δf∞) = n/2`, at the row level** (Bamler III, l.5753;
Bamler II Theorem 9.31). In the setting of
`WeakBckwdsDevRowRadialKernelDefectSmallAtSliceStatement'`, `τ(R + Δf) - n/2` at
`(p m, Tⱼ + t(z))` tends to `0`.

*Why true (route).* The rows are `εⱼ`-selfsimilar (`WeakBckwdsRowHyps.selfsimilar`): the tensor
error `∫∫ τ|Ric + ∇²f - g/(2τ)|² dν dt` (`selfsimilarTensorError`) tends to `0`; its trace is
`(τ(R + Δf) - n/2)/τ`. Pass to the limit through the window and the kernel floor as for the
scalar child (`f = -log K - (n/2) log(4πτ)` with `K ≥ c₀`, so `fⱼ → f∞` in `C²` on chart images);
the limit trace vanishes near `z`, and capture gives the value at `p m`.

*Refute check.* Flat Gaussian: `f = |x|²/(4τ)`, `Δf = n/(2τ)`, `R = 0`; the defect is `0`. -/
def WeakBckwdsDevRowSliceTraceSmallStatement' : Prop :=
  WeakBckwdsDevRowSliceQuantitySmallStatement'.{u} E
    (fun _ Z x s => Z.sliceTraceDefect x s)

variable (E) in
/-- **The scalar selfsimilar identity `w∞ = W∞`, at the row level** (Bamler III, l.5753;
Bamler II Theorem 9.31). In the setting of
`WeakBckwdsDevRowRadialKernelDefectSmallAtSliceStatement'`, Perelman's bracket
`τ(2Δf - |∇f|² + R) + f - n` minus `𝒩_{p,T}(1)` at `(p m, Tⱼ + t(z))` tends to `0`.

*Why true (route).* `selfsimilarScalarError` with anchor `𝒩(T - r²)`, `r = 1`, is part of
`IsAlmostSelfsimilar` at `εⱼ → 0` for every time of the band; it is the `L¹(dν)` norm of exactly
this defect. Pass to the limit as for the other two children (the anchor is a constant along
the row, bounded by `-Y ≤ 𝒩 ≤ 0`, so it converges along a further subsequence); the limit defect
vanishes near `z`, and capture gives the value at `p m`.

*Refute check.* Flat Gaussian: `w = τ(n/τ - |x|²/(4τ²)) + |x|²/(4τ) - n = 0 = W`. Static flat
cone `C(S¹_L) × ℝⁿ⁻²`, pole at the vertex: `w = -log(2π/L) = W` off the axis. -/
def WeakBckwdsDevRowSliceBracketSmallStatement' : Prop :=
  WeakBckwdsDevRowSliceQuantitySmallStatement'.{u} E
    (fun _ Z x s => Z.sliceBracketDefect x s)

/-! ## The assembly -/

/-- **The kernel defect at the slice of a regular point over the three limit identities**, each
used at `η / 12`, through `LimitRow.radialKernelDefect_eq_split`. -/
theorem weakBckwdsDevRowRadialKernelDefectSmallAtSlice'_of_leaves
    (hs : WeakBckwdsDevRowSliceScalarSmallStatement'.{u} E)
    (htr : WeakBckwdsDevRowSliceTraceSmallStatement'.{u} E)
    (hb : WeakBckwdsDevRowSliceBracketSmallStatement'.{u} E) :
    WeakBckwdsDevRowRadialKernelDefectSmallAtSliceStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat η hη z hz κ
    p hκ hconv
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hw : ∀ᶠ j in atTop, (3 : ℝ) ≤ D (L.subsequence (ξ j)) :=
    (h.window_tendsto.comp hσ).eventually_ge_atTop 3
  have hη' : 0 < η / 12 := by positivity
  filter_upwards [(hlim.1.comp hκ).tendsto_atTop.eventually hw,
    hs n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat (η / 12) hη' z
      hz κ p hκ hconv,
    htr n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat (η / 12) hη' z
      hz κ p hκ hconv,
    hb n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat (η / 12) hη' z
      hz κ p hκ hconv] with m hm h1 h2 h3
  set i := L.subsequence (ξ (φ (κ m))) with hi
  have hk := h.kernel_start i
  have hm' : (3 : ℝ) ≤ D i := hm
  have hlo : splittingStart (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).tolerance 1 <
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + ((z : R.flow.SpaceTime).time : ℝ) := by
    change splittingStart (X i).time ((X i).time - (X i).kernelStart)⁻¹ 1 <
      (X i).time + ((z : R.flow.SpaceTime).time : ℝ)
    simp only [splittingStart, inv_inv, one_pow, mul_one]
    linarith [hz.1]
  rw [LimitRow.radialKernelDefect_eq_split _ (p m) hlo hz.2]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end RicciFlow.Bamler.Structure
