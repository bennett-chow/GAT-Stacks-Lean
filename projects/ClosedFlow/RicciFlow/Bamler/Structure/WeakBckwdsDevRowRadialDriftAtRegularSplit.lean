/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialDriftPrimeSplit

/-! # The pointwise drift at one regular point over the smallness of the derivatives

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753:
`∂_𝔱 q∞ = 0`); Bamler II, arXiv:2009.03244v2, Theorem 9.31.

`weakBckwdsDevRowRadialDriftAtRegular'_of_derivSmall` proves the child
`WeakBckwdsDevRowRadialDriftAtRegularStatement'` (`WeakBckwdsDevRowRadialDriftPrimeSplit.lean`)
over one child, the smallness of the time derivatives
(`WeakBckwdsDevRowRadialDerivSmallAtRegularStatement'`). The existence of the derivatives is
proved here (`weakBckwdsDevRowRadial_differentiableAt`): along a fixed row point the radial
function and `Σₖ yₖ²` are differentiable at every slab time in `(-3, 0)`, eventually, from the
adjoint heat equation of the pole kernel (`IsEvolvingHeatKernel.adjoint_hasDerivAt`) and the heat
equation of the splitting functions (`WeakBckwdsRowHyps.heat`).

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*`, the static-limit times clause, the all-band-point b1-i
nor a radial mass statement is a binder of any statement here.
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

/-- **The pole kernel is differentiable in the earlier time at a fixed point**, at every slab
time `σ < 0` after the splitting start. -/
theorem differentiableAt_kernel_shift [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y)
    (x : Z.M) {σ : ℝ} (hlo : splittingStart Z.T Z.tolerance 1 < Z.T + σ) (hhi : σ < 0) :
    DifferentiableAt ℝ (fun w => Z.K Z.p Z.T x (Z.T + w)) σ := by
  have hK := Z.kernel _ _ Z.start_lt Z.window
  have hd := hK.adjoint_hasDerivAt (r := Z.T + σ) ⟨hlo, by linarith⟩ le_rfl Z.p x
  exact (hd.comp_const_add Z.T σ).differentiableAt

/-- **The radial function is differentiable in time at a fixed point**, given the
differentiability of the splitting functions. -/
theorem differentiableAt_radial_shift [NeZero (Module.finrank ℝ E)] (Z : LimitRow.{u} E Y)
    {k : ℕ} (y : Fin k → ℝ → Z.M → ℝ) (x : Z.M) {σ : ℝ}
    (hlo : splittingStart Z.T Z.tolerance 1 < Z.T + σ) (hhi : σ < 0)
    (hy : ∀ i, DifferentiableAt ℝ (fun w => y i (Z.T + w) x) σ) :
    DifferentiableAt ℝ (fun w => Z.radial y (Z.T + w) x) σ := by
  have hK := Z.kernel _ _ Z.start_lt Z.window
  have hpos : Z.K Z.p Z.T x (Z.T + σ) ≠ 0 :=
    (hK.positive _ _ hlo.le (by linarith) le_rfl Z.p x).ne'
  have hlog : DifferentiableAt ℝ (fun w => Real.log (Z.K Z.p Z.T x (Z.T + w))) σ :=
    (Z.differentiableAt_kernel_shift x hlo hhi).log hpos
  have hlin : DifferentiableAt ℝ (fun w : ℝ => 4 * Real.pi * (Z.T - (Z.T + w))) σ := by
    fun_prop
  have hlin0 : 4 * Real.pi * (Z.T - (Z.T + σ)) ≠ 0 := by
    have : 0 < Z.T - (Z.T + σ) := by linarith
    positivity
  have hf : DifferentiableAt ℝ
      (fun w => kernelPotential Z.S.base.metric Z.K (Z.T + w) Z.T Z.p x) σ := by
    unfold kernelPotential
    exact hlog.neg.sub ((differentiableAt_const _).mul (hlin.log hlin0))
  have hsum : DifferentiableAt ℝ (fun w => ∑ i, y i (Z.T + w) x ^ 2) σ :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((hy i).pow 2).hasDerivAt).differentiableAt
  unfold radial
  have hT : DifferentiableAt ℝ (fun w : ℝ => 4 * (Z.T - (Z.T + w))) σ := by fun_prop
  exact (hT.mul (hf.sub (differentiableAt_const _))).sub hsum

end LimitRow

/-- **Along a fixed row point, the radial function and `Σₖ yₖ²` are differentiable in the slab
time on `(-3, 0)`, eventually.** Eventually `Dⱼ ≥ 3`; then the kernel start is `≤ Tⱼ - 3` and
`yⱼ` solves the heat equation on `[Tⱼ - Dⱼ, Tⱼ] ∋ Tⱼ + u` in its interior. -/
theorem weakBckwdsDevRowRadial_differentiableAt [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M} (h : WeakBckwdsRowHyps n Y X D ε y U ψ)
    {t : ℕ → ℝ} (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) :
    ∀ᶠ j in atTop, ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (u : ℝ), u ∈ Ioo (-3 : ℝ) 0 →
      DifferentiableAt ℝ (fun w => (weakBckwdsDevSlabRows h L hξ hD j).radial
        (y (L.subsequence (ξ j))) ((weakBckwdsDevSlabRows h L hξ hD j).T + w) x) u ∧
      DifferentiableAt ℝ (fun w => ∑ k, y (L.subsequence (ξ j)) k
        ((weakBckwdsDevSlabRows h L hξ hD j).T + w) x ^ 2) u := by
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  filter_upwards [(h.window_tendsto.comp hσ).eventually_ge_atTop 3] with j hj x u hu
  have hj' : (3 : ℝ) ≤ D (L.subsequence (ξ j)) := hj
  have hks := h.kernel_start (L.subsequence (ξ j))
  have hy : ∀ k, DifferentiableAt ℝ (fun w => y (L.subsequence (ξ j)) k
      ((X (L.subsequence (ξ j))).time + w) x) u := by
    intro k
    have hd := (h.heat (L.subsequence (ξ j)) k ((X (L.subsequence (ξ j))).time + u)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ x).hasDerivAt
      (Icc_mem_nhds (by linarith [hu.1]) (by linarith [hu.2]))
    exact (hd.comp_const_add _ u).differentiableAt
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
  refine ⟨(weakBckwdsDevSlabRows h L hξ hD j).differentiableAt_radial_shift _ x hlo hu.2 hy, ?_⟩
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((hy k).pow 2).hasDerivAt).differentiableAt

/-! ## The child: the time derivatives are small at one regular point -/

variable (E) in
/-- **The time derivatives of `qⱼ` and `|yⱼ|²` are small at families converging to one regular
point** (Bamler III, `eq_q_infty_idenitities`, l.5753, at the row level; Bamler II Theorem 9.31).
As `WeakBckwdsDevRowRadialDriftAtRegularStatement'`, with the derivatives read through `deriv`:
for every regular `z` with `t(z) ∈ [-2, 0)`, every family `p m` read at the constant slab time
`t(z)` converging within `C` to `z`, and all slab times `v m → t(z)`, eventually in `m`: if
`qⱼ(p m, Tⱼ + v m) ≥ q₁` and `fⱼ(p m, Tⱼ + v m) ≤ G₁`, then the derivatives at `v m` of
`u ↦ qⱼ(p m, Tⱼ + u)` and `u ↦ Σₖ yⱼ,ₖ(p m, Tⱼ + u)²` have size `≤ η`.

*Why true (route).* As for `WeakBckwdsDevRowRadialDriftAtRegularStatement'`: on a compact
parabolic neighbourhood `K` of `z` in `ℛ ⊆ ℛ*` the rows converge smoothly (Theorem 9.31), and
the points `(p m, Tⱼ + v m)` eventually lie in `ψ_m(K)`, where the metric, the kernel (with a
floor), `fⱼ` and `yⱼ` are uniformly smooth (`SliceConvergence.chart_spacetime_data`). There
`∂_u qⱼ = -4τR + 4(τ(R + Δfⱼ) - n/2) - 4wⱼ - 2Σ yⱼ Δyⱼ` (with `wⱼ` the pointwise Perelman
defect) and `∂_u |yⱼ|² = 2Σ yⱼ Δyⱼ`; the `εⱼ`-static, `εⱼ`-selfsimilar and strong splitting
bounds make these defects small in weighted `L¹`/`L²`, and uniform derivative bounds with the
kernel floor upgrade this to pointwise smallness. Equivalently, along subsequences, the
derivatives tend to `∂_𝔱 q∞ = 0` and `2 y∞ · ∂_𝔱 y∞ = 0` at `z` (l.5753).

*Refute verdict.* Survives. Static flat rows and static flat cone rows off the axis: both
derivatives vanish. A row bubble of scale `δ → 0` near `p m` is excluded because the points
converge into a compact part of `ℛ`. The `deriv` junk value `0` only makes the statement weaker;
the derivatives exist (`weakBckwdsDevRowRadial_differentiableAt`). -/
def WeakBckwdsDevRowRadialDerivSmallAtRegularStatement' : Prop :=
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
  ∀ q₁ G₁ η : ℝ, 0 < q₁ → 0 < η →
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∀ v : ℕ → ℝ, Tendsto v atTop (𝓝 ((z : R.flow.SpaceTime).time : ℝ)) →
    ∀ᶠ m in atTop,
      q₁ ≤ (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
        (y (L.subsequence (ξ (φ (κ m))))) ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v m)
        (p m) →
      kernelPotential (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).K
        ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + v m)
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).p (p m) ≤ G₁ →
      |deriv (fun w => (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
          (y (L.subsequence (ξ (φ (κ m)))))
          ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + w) (p m)) (v m)| ≤ η ∧
        |deriv (fun w => ∑ k, y (L.subsequence (ξ (φ (κ m)))) k
          ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + w) (p m) ^ 2) (v m)| ≤ η

/-! ## The assembly -/

/-- **The pointwise drift at one regular point over the smallness of the derivatives.**
Eventually `v m ∈ (-3, 0)` (as `v m → t(z) ∈ [-2, 0)`), and the row index `φ (κ m)` is large,
so both functions are differentiable at `v m` (`weakBckwdsDevRowRadial_differentiableAt`); their
derivatives are the `deriv` values bounded by the child. -/
theorem weakBckwdsDevRowRadialDriftAtRegular'_of_derivSmall
    (hsmall : WeakBckwdsDevRowRadialDerivSmallAtRegularStatement'.{u} E) :
    WeakBckwdsDevRowRadialDriftAtRegularStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat q₁ G₁ η
    hq₁ hη z hz κ p hκ hconv v hv
  have hvI : ∀ᶠ m in atTop, v m ∈ Ioo (-3 : ℝ) 0 :=
    hv.eventually (Ioo_mem_nhds (by linarith [hz.1]) hz.2)
  filter_upwards [hsmall n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat
      q₁ G₁ η hq₁ hη z hz κ p hκ hconv v hv,
    (hlim.1.comp hκ).tendsto_atTop.eventually (weakBckwdsDevRowRadial_differentiableAt h L hξ hD),
    hvI] with m h1 h2 h3
  intro hq hf
  obtain ⟨hd1, hd2⟩ := h2 (p m) (v m) h3
  exact ⟨_, _, hd1.hasDerivAt, hd2.hasDerivAt, (h1 hq hf).1, (h1 hq hf).2⟩

/-- **Drift′ over the smallness of the derivatives at one regular point.** -/
theorem weakBckwdsDevRowRadialDrift'_of_derivSmall
    (hsmall : WeakBckwdsDevRowRadialDerivSmallAtRegularStatement'.{u} E) :
    WeakBckwdsDevRowRadialDriftStatement'.{u} E :=
  weakBckwdsDevRowRadialDrift'_of_driftAtRegular
    (weakBckwdsDevRowRadialDriftAtRegular'_of_derivSmall hsmall)

end RicciFlow.Bamler.Structure
