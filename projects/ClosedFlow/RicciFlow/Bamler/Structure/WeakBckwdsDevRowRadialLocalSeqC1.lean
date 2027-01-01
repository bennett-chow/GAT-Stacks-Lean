/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialLocalSeqSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialDerivIdentity
import RicciFlow.Bamler.Structure.CentredLimitSplitGradBoundProof

/-! # The time and space children of (Sp-L-seq′) over one local `C¹` bound on `qⱼ`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound` (l.5827,
"locally smooth convergence `qᵢ → q∞`"); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`,
Theorem 9.31 (local smooth convergence on `ℛ`).

The two frozen children of `WeakBckwdsDevRowRadialLocalSeqSplit.lean`,

* `WeakBckwdsDevRowRadialLocalSeqTimeStatement'` (`weakBckwdsDevRowRadialLocalSeqTime'_of_C1`),
* `WeakBckwdsDevRowRadialLocalSeqSpaceStatement'` (`weakBckwdsDevRowRadialLocalSeqSpace'_of_C1`),

are proved here over one shared child, `WeakBckwdsDevRowRadialLocalC1Statement'` (**open**): a
uniform `C¹` bound on `qⱼ` on a backward parabolic neighbourhood of the family points. There
are `A ≥ 0` and `ρ > 0` such that eventually, for every slab time `σ ∈ [s m - ρ, s m]`,

* the time derivative `∂_σ qⱼ(p m, Tⱼ + σ) = (kernel defect) - 2 Σₖ yₖ Δyₖ`
  (`weakBckwdsDevRowRadial_hasDerivAt`) has size `≤ A` at the family point, and
* `|dqⱼ(Tⱼ + σ)|_{g(Tⱼ + σ)} ≤ A` on the time-`(Tⱼ + σ)` ball of radius `ρ` about `p m`.

Proved here, with no further input:

* `weakBckwdsDevRowRadial_slice_contMDiff`: `qⱼ(Tⱼ + u, ·)` is smooth for `u ∈ (-3, 0)` once
  `Dⱼ ≥ 3` (`almostRadialPotential_contMDiffOn` on the singleton time set);
* the time child: the mean value inequality on `[v m - Tⱼ, s m]`, where the derivative exists
  (`weakBckwdsDevRowRadial_hasDerivAt`) and is bounded by `A`, gives
  `|qⱼ(t₁, p m) - qⱼ(v m, p m)| ≤ A (t₁ - v m) → 0`; only a bound, not smallness, is used;
* the space child: `abs_sub_le_mul_of_gradBound_edistBall` on the `ρ`-ball at time `v m`
  gives `|qⱼ(v m, x m) - qⱼ(v m, p m)| ≤ A d_{g(v m)}(p m, x m) → 0`.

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

/-! ## The shared child -/

variable (E) in
/-- **Child (Sp-L-C1′): a uniform `C¹` bound on `qⱼ` near a regular point.** In the situation of
(Sp-L-seq′), along a family `(p m, s m)` converging within `C` to a regular `z` with
`t(z) ∈ (-3, t₂]`, there are `A ≥ 0` and `ρ > 0` such that eventually in `m`, for every slab time
`σ ∈ [s m - ρ, s m]`:

* `|(kernel defect) - 2 Σₖ yₖ Δyₖ| ≤ A` at `(p m, Tⱼ + σ)`: this is the time derivative of
  `σ ↦ qⱼ(p m, Tⱼ + σ)` (`weakBckwdsDevRowRadial_hasDerivAt`);
* `|dqⱼ(Tⱼ + σ)_x(w)| ≤ A |w|_{g(Tⱼ + σ)}` at every `x` with `d_{g(Tⱼ + σ)}(p m, x) < ρ`.

*Why true (route).* `z ∈ ℛ ⊆ ℛ*` (`limitRowRegularStar`, proved; `ℛ = ℛ*` is not assumed).
On a compact parabolic neighbourhood `Q ⊆ ℛ*` of `z` the rows
converge smoothly (Bamler II Theorem 9.31), so the metrics are uniformly equivalent to the chart
metrics and uniformly smooth, the curvature-radius floor `limitRowConvergentRadiusFloorAlong`
holds at `(p m, Tⱼ + s m)`, the pole kernel is uniformly `C²` with a positive floor and `yⱼ` is
uniformly `C²` (`SliceConvergence.chart_spacetime_data`; parabolic interior estimates for the
heat equation of `yⱼ`). For `ρ` small the backward neighbourhood
`{(x, Tⱼ + σ) : σ ∈ [s m - ρ, s m], d_{g(Tⱼ + σ)}(p m, x) < ρ}` lies eventually in the image of
`Q` (the curvature floor controls the metric distortion over the time interval). There
`∂_σ qⱼ = -4(fⱼ - W) + 4σ (∂_σ K)/K + 2n - 2 Σ yⱼ Δyⱼ` and `∇qⱼ = 4τ∇fⱼ - 2Σ yⱼ ∇yⱼ` are bounded,
since `W ∈ [-Y, 0]` and `fⱼ = -log K - (n/2) log(4πτ)` with `K` bounded above and below.

*Refute verdict.* Survives. Static flat cone rows off the axis: `qⱼ = d(·, axis)² + o(1)` has
`|∇q| = 2 d(·, axis)` and `∂_σ q = o(1)`, bounded near any fixed regular point. A curvature
bubble of scale `δ → 0` inside the neighbourhood would make `z` singular. The bound is only
claimed in the radius-`ρ` ball, not globally. -/
def WeakBckwdsDevRowRadialLocalC1Statement' : Prop :=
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
  ∀ t₂ : ℝ, t₂ < 0 →
  ∀ z : R.flow.SpaceTime, z ∈ R.flow.regularPart → (z.time : ℝ) ∈ Ioc (-3 : ℝ) t₂ →
    ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ → LimitRowPointsConvergeWithin C κ s p z →
      ∃ (A : ℝ≥0) (ρ : ℝ), 0 < ρ ∧ ∀ᶠ m in atTop, ∀ σ ∈ Icc (s m - ρ) (s m),
        |(weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radialKernelDefect (p m) σ -
            2 * (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).splitLapPairing
              (y (L.subsequence (ξ (φ (κ m))))) (p m) σ| ≤ A ∧
        ∀ x : (X (L.subsequence (ξ (φ (κ m))))).data.M,
          riemannianEDistOf ((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
            ((X (L.subsequence (ξ (φ (κ m))))).time + σ)) (p m) x < ENNReal.ofReal ρ →
          ∀ w : TangentSpace 𝓘(ℝ, E) x,
            |mvfderiv 𝓘(ℝ, E) (almostRadialPotential
              (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
              (X (L.subsequence (ξ (φ (κ m))))).kernel
              (X (L.subsequence (ξ (φ (κ m))))).time 1
              (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
              (y (L.subsequence (ξ (φ (κ m)))))
              ((X (L.subsequence (ξ (φ (κ m))))).time + σ)) x w| ≤
            A * Real.sqrt (((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
              ((X (L.subsequence (ξ (φ (κ m))))).time + σ)).inner x w w)

/-! ## Slice smoothness of `qⱼ` -/

/-- **`qⱼ` is smooth on each slab slice in `(-3, 0)`** once `Dⱼ ≥ 3`. -/
theorem weakBckwdsDevRowRadial_slice_contMDiff [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {D ε : ℕ → ℝ}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M} (h : WeakBckwdsRowHyps n Y X D ε y U ψ)
    {t : ℕ → ℝ} (L : SplitConeLimitGen n (n - 2) 1 X y t) {ξ : ℕ → ℕ} (hξ : StrictMono ξ)
    (hD : ∀ j, 1 < D (L.subsequence (ξ j))) (j : ℕ) (hj : 3 ≤ D (L.subsequence (ξ j)))
    {u : ℝ} (hu : u ∈ Ioo (-3 : ℝ) 0) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (almostRadialPotential
      (X (L.subsequence (ξ j))).data.S.base.metric (X (L.subsequence (ξ j))).kernel
      (X (L.subsequence (ξ j))).time 1 (X (L.subsequence (ξ j))).data.basepoint
      (y (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + u)) := by
  set Z := weakBckwdsDevSlabRows h L hξ hD j with hZ
  have hks := h.kernel_start (L.subsequence (ξ j))
  have hstart : splittingStart Z.T Z.tolerance 1 = (X (L.subsequence (ξ j))).kernelStart := by
    change splittingStart (X (L.subsequence (ξ j))).time
      ((X (L.subsequence (ξ j))).time - (X (L.subsequence (ξ j))).kernelStart)⁻¹ 1 = _
    simp only [splittingStart, inv_inv, one_pow, mul_one]
    ring
  have hZT : Z.T = (X (L.subsequence (ξ j))).time := rfl
  have hU : ({(X (L.subsequence (ξ j))).time + u} : Set ℝ) ⊆
      Ico (splittingStart Z.T Z.tolerance 1) Z.T := by
    rw [singleton_subset_iff, hstart, hZT]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y (L.subsequence (ξ j)) i))
      (({(X (L.subsequence (ξ j))).time + u} : Set ℝ) ×ˢ univ) := by
    intro i
    refine (h.smooth (L.subsequence (ξ j)) i).mono (prod_mono ?_ Subset.rfl)
    rw [singleton_subset_iff]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hq := almostRadialPotential_contMDiffOn Z.heatKernel le_rfl hU hy 1 Z.p
  exact hq.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨rfl, mem_univ _⟩)

/-! ## The time child -/

/-- **Child (Sp-L-seq-T′) over the local `C¹` bound.** The mean value inequality on
`[v m - Tⱼ, s m]` with the derivative bound `A` gives
`|qⱼ(t₁, p m) - qⱼ(v m, p m)| ≤ A (t₁ - v m) ≤ η` eventually. -/
theorem weakBckwdsDevRowRadialLocalSeqTime'_of_C1
    (hC : WeakBckwdsDevRowRadialLocalC1Statement'.{u} E) :
    WeakBckwdsDevRowRadialLocalSeqTimeStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS t₂ ht₂ z hz hzt κ s p hκ
    hconv v hvle hvt η hη
  obtain ⟨A, ρ, hρ, hev⟩ := hC n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS t₂ ht₂
    z hz hzt κ s p hκ hconv
  have hs : Tendsto s atTop (𝓝 (z.time : ℝ)) := hconv.tendsto_time
  have hδ : 0 < ((z.time : ℝ) + 3) / 2 := by linarith [hzt.1]
  have hA0 : (0 : ℝ) ≤ A := A.coe_nonneg
  have hr : 0 < min (min ρ (((z.time : ℝ) + 3) / 2)) (η / (A + 1)) := by positivity
  filter_upwards [hev, hvt.eventually (gt_mem_nhds hr),
    hs.eventually (lt_mem_nhds (show (-3 : ℝ) + ((z.time : ℝ) + 3) / 2 < z.time by
      linarith [hzt.1])),
    hs.eventually (gt_mem_nhds (show (z.time : ℝ) < 0 by linarith [hzt.2])),
    (hlim.1.comp hκ).tendsto_atTop.eventually (weakBckwdsDevRowRadial_hasDerivAt h L hξ hD)]
    with m hA hg hs1 hs2 hder
  have hg1 : (X (L.subsequence (ξ (φ (κ m))))).time + s m - v m < ρ :=
    lt_of_lt_of_le hg ((min_le_left _ _).trans (min_le_left _ _))
  have hg2 : (X (L.subsequence (ξ (φ (κ m))))).time + s m - v m < ((z.time : ℝ) + 3) / 2 :=
    lt_of_lt_of_le hg ((min_le_left _ _).trans (min_le_right _ _))
  have hg3 : (X (L.subsequence (ξ (φ (κ m))))).time + s m - v m < η / (A + 1) :=
    lt_of_lt_of_le hg (min_le_right _ _)
  have hvm := hvle m
  have hab : v m - (X (L.subsequence (ξ (φ (κ m))))).time ≤ s m := by linarith
  have hIcc : Icc (v m - (X (L.subsequence (ξ (φ (κ m))))).time) (s m) ⊆
      Icc (s m - ρ) (s m) := Icc_subset_Icc (by linarith) le_rfl
  have hIoo : Icc (v m - (X (L.subsequence (ξ (φ (κ m))))).time) (s m) ⊆ Ioo (-3 : ℝ) 0 :=
    fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hmvt := (convex_Icc (v m - (X (L.subsequence (ξ (φ (κ m))))).time)
    (s m)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
      (y (L.subsequence (ξ (φ (κ m)))))
      ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + w) (p m))
    (f' := fun σ => (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radialKernelDefect (p m) σ -
      2 * (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).splitLapPairing
        (y (L.subsequence (ξ (φ (κ m))))) (p m) σ)
    (C := (A : ℝ))
    (fun σ hσ => ((hder (p m) σ (hIoo hσ)).1).hasDerivWithinAt)
    (fun σ hσ => by rw [Real.norm_eq_abs]; exact (hA σ (hIcc hσ)).1)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  simp only [Real.norm_eq_abs] at hmvt
  have habs : |s m - (v m - (X (L.subsequence (ξ (φ (κ m))))).time)| =
      (X (L.subsequence (ξ (φ (κ m))))).time + s m - v m := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [habs] at hmvt
  have hAη : (A : ℝ) * ((X (L.subsequence (ξ (φ (κ m))))).time + s m - v m) ≤ η := by
    have h1 : (A : ℝ) * ((X (L.subsequence (ξ (φ (κ m))))).time + s m - v m) ≤
        A * (η / (A + 1)) := mul_le_mul_of_nonneg_left hg3.le hA0
    have h2 : (A : ℝ) * (η / (A + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have key : (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
        (y (L.subsequence (ξ (φ (κ m)))))
        ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + s m) (p m) - η ≤
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial (y (L.subsequence (ξ (φ (κ m)))))
        ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T +
          (v m - (X (L.subsequence (ξ (φ (κ m))))).time)) (p m) := by
    linarith [le_abs_self ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial
        (y (L.subsequence (ξ (φ (κ m)))))
        ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + s m) (p m) -
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).radial (y (L.subsequence (ξ (φ (κ m)))))
        ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T +
          (v m - (X (L.subsequence (ξ (φ (κ m))))).time)) (p m))]
  have e : (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T +
      (v m - (X (L.subsequence (ξ (φ (κ m))))).time) = v m := by
    change (X (L.subsequence (ξ (φ (κ m))))).time +
      (v m - (X (L.subsequence (ξ (φ (κ m))))).time) = v m
    ring
  rw [e, LimitRow.radial_eq_almostRadialPotential, LimitRow.radial_eq_almostRadialPotential]
    at key
  exact key

/-! ## The space child -/

/-- **Child (Sp-L-seq-X′) over the local `C¹` bound.** At the time `v m = Tⱼ + σ`,
`σ ∈ [s m - ρ, s m]`, the gradient bound on the `ρ`-ball about `p m` and the smoothness of
`qⱼ(v m, ·)` give `|qⱼ(v m, x m) - qⱼ(v m, p m)| ≤ A d_{g(v m)}(p m, x m) ≤ η` eventually
(`abs_sub_le_mul_of_gradBound_edistBall`). -/
theorem weakBckwdsDevRowRadialLocalSeqSpace'_of_C1
    (hC : WeakBckwdsDevRowRadialLocalC1Statement'.{u} E) :
    WeakBckwdsDevRowRadialLocalSeqSpaceStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS t₂ ht₂ z hz hzt κ s p hκ
    hconv v x hvle hvt hdist η hη
  obtain ⟨A, ρ, hρ, hev⟩ := hC n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS t₂ ht₂
    z hz hzt κ s p hκ hconv
  have hs : Tendsto s atTop (𝓝 (z.time : ℝ)) := hconv.tendsto_time
  have hδ : 0 < ((z.time : ℝ) + 3) / 2 := by linarith [hzt.1]
  have hA0 : (0 : ℝ) ≤ A := A.coe_nonneg
  have hr : 0 < min ρ (η / (A + 1)) := by positivity
  have hσ : Tendsto (fun m => L.subsequence (ξ (φ (κ m)))) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop.comp (hlim.1.comp hκ).tendsto_atTop
  filter_upwards [hev, hvt.eventually (gt_mem_nhds (lt_min hρ hδ)), hdist _ hr,
    hs.eventually (lt_mem_nhds (show (-3 : ℝ) + ((z.time : ℝ) + 3) / 2 < z.time by
      linarith [hzt.1])),
    hs.eventually (gt_mem_nhds (show (z.time : ℝ) < 0 by linarith [hzt.2])),
    (h.window_tendsto.comp hσ).eventually_ge_atTop 3] with m hA hg hd hs1 hs2 hD3
  have hD3' : (3 : ℝ) ≤ D (L.subsequence (ξ (φ (κ m)))) := hD3
  have hg1 : (X (L.subsequence (ξ (φ (κ m))))).time + s m - v m < ρ :=
    lt_of_lt_of_le hg (min_le_left _ _)
  have hg2 : (X (L.subsequence (ξ (φ (κ m))))).time + s m - v m < ((z.time : ℝ) + 3) / 2 :=
    lt_of_lt_of_le hg (min_le_right _ _)
  have hvm := hvle m
  have hσm : v m - (X (L.subsequence (ξ (φ (κ m))))).time ∈ Icc (s m - ρ) (s m) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨-, hgrad⟩ := hA _ hσm
  have e : (X (L.subsequence (ξ (φ (κ m))))).time +
      (v m - (X (L.subsequence (ξ (φ (κ m))))).time) = v m := by ring
  rw [e] at hgrad
  have hsmooth := weakBckwdsDevRowRadial_slice_contMDiff h L hξ hD (φ (κ m)) hD3'
    (u := v m - (X (L.subsequence (ξ (φ (κ m))))).time) ⟨by linarith, by linarith⟩
  rw [e] at hsmooth
  have hdρ : riemannianEDistOf ((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric (v m))
      (p m) (x m) < ENNReal.ofReal ρ :=
    hd.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have key := abs_sub_le_mul_of_gradBound_edistBall _ (hsmooth.of_le (by norm_num)) A hgrad hdρ
  have hdr : (riemannianEDistOf ((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric (v m))
      (p m) (x m)).toReal < η / (A + 1) :=
    (ENNReal.toReal_lt_of_lt_ofReal hd).trans_le (min_le_right _ _)
  have hAη : (A : ℝ) * (riemannianEDistOf
      ((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric (v m)) (p m) (x m)).toReal ≤ η := by
    have h1 : (A : ℝ) * (riemannianEDistOf
        ((X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric (v m)) (p m) (x m)).toReal ≤
        A * (η / (A + 1)) := mul_le_mul_of_nonneg_left hdr.le hA0
    have h2 : (A : ℝ) * (η / (A + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith [neg_abs_le (almostRadialPotential
      (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
      (X (L.subsequence (ξ (φ (κ m))))).kernel
      (X (L.subsequence (ξ (φ (κ m))))).time 1
      (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
      (y (L.subsequence (ξ (φ (κ m))))) (v m) (x m) -
    almostRadialPotential
      (X (L.subsequence (ξ (φ (κ m))))).data.S.base.metric
      (X (L.subsequence (ξ (φ (κ m))))).kernel
      (X (L.subsequence (ξ (φ (κ m))))).time 1
      (X (L.subsequence (ξ (φ (κ m))))).data.basepoint
      (y (L.subsequence (ξ (φ (κ m))))) (v m) (p m))]

/-! ## (Sp-L-seq′) and (Sp-L′) over the local `C¹` bound -/

/-- **(Sp-L-seq′) over the local `C¹` bound.** -/
theorem weakBckwdsDevRowRadialLocalSeq'_of_C1
    (hC : WeakBckwdsDevRowRadialLocalC1Statement'.{u} E) :
    WeakBckwdsDevRowRadialLocalSeqStatement'.{u} E :=
  weakBckwdsDevRowRadialLocalSeq'_of_children (weakBckwdsDevRowRadialLocalSeqTime'_of_C1 hC)
    (weakBckwdsDevRowRadialLocalSeqSpace'_of_C1 hC)

/-- **(Sp-L′) over the local `C¹` bound.** -/
theorem weakBckwdsDevRowRadialLocalLower'_of_C1
    (hC : WeakBckwdsDevRowRadialLocalC1Statement'.{u} E) :
    WeakBckwdsDevRowRadialLocalLowerStatement'.{u} E :=
  weakBckwdsDevRowRadialLocalLower'_of_timeSpace (weakBckwdsDevRowRadialLocalSeqTime'_of_C1 hC)
    (weakBckwdsDevRowRadialLocalSeqSpace'_of_C1 hC)

end RicciFlow.Bamler.Structure
