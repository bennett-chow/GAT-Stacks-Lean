/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialDriftAtRegularSplit

/-! # The time derivatives of the radial function and of `Σₖ yₖ²` along a row point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level.

Along a fixed row point `x`, at a slab time `u ∈ (-3, 0)` (so `τ = -u`), the radial function
`qⱼ = 4τ(fⱼ - W) - Σₖ yₖ²` and `Σₖ yₖ²` have the derivatives

* `∂_u qⱼ = -4(fⱼ - W) + 4u · (∂_u K)/K + 2n - 2 Σₖ yₖ Δyₖ`,
* `∂_u Σₖ yₖ² = 2 Σₖ yₖ Δyₖ`,

where `∂_u K = -ΔK - ½ tr(∂_t g) K` is the adjoint heat equation of the pole kernel
(`IsEvolvingHeatKernel.adjoint_hasDerivAt`) and `∂_u yₖ = Δyₖ` is the heat equation of the
splitting functions (`WeakBckwdsRowHyps.heat`). The first three terms form the *kernel defect*
`LimitRow.radialKernelDefect`; the last is `-2` times the *splitting pairing*
`LimitRow.splitLapPairing`. On a Ricci flow, `-½ tr(∂_t g) = R`, and the kernel defect equals
`-4τR + 4(τ(R + Δf) - n/2) - 4w` with `w` the pointwise Perelman defect; this rewriting is not
used here.

`weakBckwdsDevRowRadial_hasDerivAt` proves both identities, eventually along the slab rows of
`WeakBckwdsDevRowRadialDerivSmallAtRegularStatement'`, at every row point and every slab time in
`(-3, 0)`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is a binder here.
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

namespace LimitRow

variable {Y : ℝ}

/-- The earlier-time derivative of the pole kernel at `(x, T + u)`, read off the adjoint heat
equation: `-Δ K(p, T; ·, T + u)(x) - ½ tr(∂_t g)(x) · K(p, T; x, T + u)`. -/
def kernelRate (Z : LimitRow.{u} E Y) (x : Z.M) (u : ℝ) : ℝ :=
  -sliceLaplacian Z.S.base.metric (Z.T + u) (fun w => Z.K Z.p Z.T w (Z.T + u)) x -
    (1 / 2) * traceTimeDerivMetric 𝓘(ℝ, E) Z.S.base.metric (Z.T + u) x *
      Z.K Z.p Z.T x (Z.T + u)

/-- The kernel defect: the `u`-derivative of `4τ(f - W)` along a fixed point, at slab time `u`
(`τ = -u`), namely `-4(f - W) + 4u · (∂_u K)/K + 2n`. -/
def radialKernelDefect (Z : LimitRow.{u} E Y) (x : Z.M) (u : ℝ) : ℝ :=
  -4 * (kernelPotential Z.S.base.metric Z.K (Z.T + u) Z.T Z.p x -
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p) +
    4 * u * (Z.kernelRate x u / Z.K Z.p Z.T x (Z.T + u)) + 2 * (Module.finrank ℝ E : ℝ)

/-- The splitting pairing `Σₖ yₖ Δyₖ` at `(x, T + u)`. -/
def splitLapPairing (Z : LimitRow.{u} E Y) {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ) (x : Z.M)
    (u : ℝ) : ℝ :=
  ∑ i, y i (Z.T + u) x * sliceLaplacian Z.S.base.metric (Z.T + u) (y i (Z.T + u)) x

/-- **The time derivative of the radial function at a fixed point**: given derivatives `d i`
of the splitting functions, `∂_u q = (kernel defect) - 2 Σᵢ yᵢ dᵢ`. -/
theorem hasDerivAt_radial_shift [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y)
    {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ) (x : Z.M) {σ : ℝ}
    (hlo : splittingStart Z.T Z.tolerance 1 < Z.T + σ) (hhi : σ < 0) (d : Fin k → ℝ)
    (hy : ∀ i, HasDerivAt (fun w => y i (Z.T + w) x) (d i) σ) :
    HasDerivAt (fun w => Z.radial y (Z.T + w) x)
      (Z.radialKernelDefect x σ - 2 * ∑ i, y i (Z.T + σ) x * d i) σ := by
  have hK := Z.kernel _ _ Z.start_lt Z.window
  have hd : HasDerivAt (fun w => Z.K Z.p Z.T x (Z.T + w)) (Z.kernelRate x σ) σ :=
    (hK.adjoint_hasDerivAt (r := Z.T + σ) ⟨hlo, by linarith⟩ le_rfl Z.p x).comp_const_add
      Z.T σ
  have hpos : Z.K Z.p Z.T x (Z.T + σ) ≠ 0 :=
    (hK.positive _ _ hlo.le (by linarith) le_rfl Z.p x).ne'
  have hlin : HasDerivAt (fun w : ℝ => 4 * Real.pi * (Z.T - (Z.T + w))) (-(4 * Real.pi)) σ := by
    have h1 := (((hasDerivAt_id σ).const_add Z.T).const_sub Z.T).const_mul (4 * Real.pi)
    simpa using h1
  have hlin0 : 4 * Real.pi * (Z.T - (Z.T + σ)) ≠ 0 := by
    have : 0 < Z.T - (Z.T + σ) := by linarith
    positivity
  have hf := (hd.log hpos).neg.sub
    ((hlin.log hlin0).const_mul ((Module.finrank ℝ E : ℝ) / 2))
  have hT : HasDerivAt (fun w : ℝ => 4 * (Z.T - (Z.T + w))) (-4) σ := by
    have h1 := (((hasDerivAt_id σ).const_add Z.T).const_sub Z.T).const_mul (4 : ℝ)
    simpa using h1
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hy i).pow 2
  have hall := (hT.mul (hf.sub_const
    (pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p))).sub hsum
  unfold radial kernelPotential
  convert hall using 1
  have hs : ∑ i, ((2 : ℕ) : ℝ) * y i (Z.T + σ) x ^ (2 - 1) * d i =
      2 * ∑ i, y i (Z.T + σ) x * d i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_num
    ring
  rw [hs]
  simp only [Pi.sub_apply, Pi.neg_apply]
  unfold radialKernelDefect kernelPotential
  have hσ0 : σ ≠ 0 := hhi.ne
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e1 : Z.T - (Z.T + σ) = -σ := by ring
  rw [e1]
  field_simp
  ring

end LimitRow

/-- **The two derivative identities along the slab rows.** Eventually in `j`, at every row point
`x` and every slab time `u ∈ (-3, 0)`:
`∂_u qⱼ(x, Tⱼ + u) = (kernel defect) - 2 Σₖ yₖ Δyₖ` and `∂_u Σₖ yₖ² = 2 Σₖ yₖ Δyₖ`. -/
theorem weakBckwdsDevRowRadial_hasDerivAt [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M} (h : WeakBckwdsRowHyps n Y X D ε y U ψ)
    {t : ℕ → ℝ} (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) :
    ∀ᶠ j in atTop, ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (u : ℝ), u ∈ Ioo (-3 : ℝ) 0 →
      HasDerivAt (fun w => (weakBckwdsDevSlabRows h L hξ hD j).radial
        (y (L.subsequence (ξ j))) ((weakBckwdsDevSlabRows h L hξ hD j).T + w) x)
        ((weakBckwdsDevSlabRows h L hξ hD j).radialKernelDefect x u -
          2 * (weakBckwdsDevSlabRows h L hξ hD j).splitLapPairing (y (L.subsequence (ξ j))) x u)
        u ∧
      HasDerivAt (fun w => ∑ k, y (L.subsequence (ξ j)) k
        ((weakBckwdsDevSlabRows h L hξ hD j).T + w) x ^ 2)
        (2 * (weakBckwdsDevSlabRows h L hξ hD j).splitLapPairing (y (L.subsequence (ξ j))) x u)
        u := by
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  filter_upwards [(h.window_tendsto.comp hσ).eventually_ge_atTop 3] with j hj x u hu
  have hj' : (3 : ℝ) ≤ D (L.subsequence (ξ j)) := hj
  have hks := h.kernel_start (L.subsequence (ξ j))
  have hy : ∀ k, HasDerivAt (fun w => y (L.subsequence (ξ j)) k
      ((X (L.subsequence (ξ j))).time + w) x)
      (sliceLaplacian (X (L.subsequence (ξ j))).data.S.base.metric
        ((X (L.subsequence (ξ j))).time + u)
        (y (L.subsequence (ξ j)) k ((X (L.subsequence (ξ j))).time + u)) x) u := by
    intro k
    have hd := (h.heat (L.subsequence (ξ j)) k ((X (L.subsequence (ξ j))).time + u)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ x).hasDerivAt
      (Icc_mem_nhds (by linarith [hu.1]) (by linarith [hu.2]))
    exact hd.comp_const_add _ u
  have hstart : splittingStart (X (L.subsequence (ξ j))).time
      ((X (L.subsequence (ξ j))).time - (X (L.subsequence (ξ j))).kernelStart)⁻¹ 1 =
        (X (L.subsequence (ξ j))).kernelStart := by
    simp only [splittingStart, inv_inv, one_pow, mul_one]
    ring
  have hlo : splittingStart (weakBckwdsDevSlabRows h L hξ hD j).T
      (weakBckwdsDevSlabRows h L hξ hD j).tolerance 1 <
        (weakBckwdsDevSlabRows h L hξ hD j).T + u := by
    change splittingStart (X (L.subsequence (ξ j))).time
      ((X (L.subsequence (ξ j))).time - (X (L.subsequence (ξ j))).kernelStart)⁻¹ 1 <
        (X (L.subsequence (ξ j))).time + u
    rw [hstart]
    linarith [hu.1]
  refine ⟨(weakBckwdsDevSlabRows h L hξ hD j).hasDerivAt_radial_shift _ x hlo hu.2 _ hy, ?_⟩
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hy k).pow 2
  refine hsum.congr_deriv ?_
  unfold LimitRow.splitLapPairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply]
  norm_num
  ring

end RicciFlow.Bamler.Structure
