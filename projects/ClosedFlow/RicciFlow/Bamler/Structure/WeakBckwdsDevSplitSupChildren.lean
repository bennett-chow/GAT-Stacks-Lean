/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevAlongSplitSqEquicontProof
import RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhood

/-! # Child (E-y-i), the `C⁰` bound of the splitting maps, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_splitting_map_HE_control_beyond`
(l.6454, proof l.6476–6489), as used at l.7129 and l.7186–7199; the `P*`-parabolic
neighbourhoods of `subsec_parabo_nbhd` (l.1769).

`weakBckwdsDevSplitSup_of_children` proves the frozen `WeakBckwdsDevSplitSupStatement`
(`WeakBckwdsDevAlongSplitSqEquicontProof.lean`) over two named children:

* (P*) `WeakBckwdsDevSplitPStarRadiusStatement` (**open**, convergence): for a compact
  `S ⊆ ℛ*` there is one `Λ` with `(Dg.map m x, Tᵢ + t(x)) ∈ P*(pᵢ, Tᵢ; Λ, 3, 0)` (supplied kernel
  of the row `Xᵢ`, `i = L.subsequence (ξ (φ m))`) for all `x ∈ S`, eventually;
* (HE) `WeakBckwdsDevSplitHEControlStatement` (row level, no limit):
  `Lem_splitting_map_HE_control_beyond` on `P*(p, T; Λ, 3, 0)` of one row, `T` the row time:
  for every `A, Λ` there are `Cb` and `δ₀ > 0` such that every strong `(k, δ, 1)`-splitting map
  at `(p, T)`, `δ ≤ δ₀`, with `-A ≤ 𝒩_{p,T}(1)`, satisfies `|yⱼ| ≤ Cb` there.

The assembly takes `δ = δ₀`: eventually `εᵢ ≤ δ₀` (`IsStrongSplittingMap.mono`) and
`δ₀⁻¹ ≤ Dᵢ`, so that the slab `[Tᵢ - δ₀⁻¹, Tᵢ]` lies in the kernel slab and in the window of
the heat equation (`WeakBckwdsRowHyps.{regular, kernel_start, smooth, heat, entropy, split}`).

No `Box210NullEvery`, `Thm214Nash`, Nash- or radius-transfer, `Unif`, `StarCover`,
`Cor_RRstar_RR`, `CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*`, `CurvatureDecay`,
`CodimTwoWorldlineEndpointRadiusFloor` or `SurvivalFloorExit` input is a binder of any statement
here.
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

/-! ## The children -/

variable (E) in
/-- **Child (P*): a uniform `P*`-radius for compacta of `ℛ*` along the glued maps.**
Bamler III, `RF-30-arxiv-2.tex` l.7129 ("locally uniformly bounded on `P*`-parabolic
neighborhoods … due to `Lem_conv_P_star`"), with the `P*` neighbourhoods of l.1769. In the
setting of `WeakBckwdsDevSplitSupStatement`, for a compact `S ⊆ ℛ*` there is one `Λ` such that,
eventually in `m`, for all `x ∈ S` the row point `(Dg.map m x, Tᵢ + t(x))`,
`i = L.subsequence (ξ (φ m))`, lies in `P*(pᵢ, Tᵢ; Λ, 3, 0)` of the supplied kernel of `Xᵢ`
(base time `Tᵢ - 3`, the slab time `-3` of the window).

*Why true (route, as Lane A's proved `centredChartFamilyPStarRadius`).* The time clauses: the
times of `ℛ*` lie in `(-3, 0)` (`limitRowStar`), and `kernelStartᵢ < Tᵢ - 3` once `m ≥ M`
(`shiftStart < -3`). The distance clause: take `r ∈ (-3, t(S))` and the limit bound
`d_{W₁}^{r}(ν_o, ν_x) ≤ Λ₁` on `S`, `o` the point of the time-`0` slice
(`kernelProbability_wassersteinOnePrimal_bounded_of_isCompact`, `H_n`-concentration); the poles
`(pᵢ, 0)` converge within `C` to `o` (`centredRowPoleConverges`, generic in the rows) and
`(Dg.map m x, t(x)) → x` (`Dg.point_tendsto`), so the generic transfer
`limitToRowKernelWasserstein_le` at slab time `-3` gives `≤ Λ₁ + 1/2` eventually for each `x`;
local uniformity on `S` is the row-kernel local shift (`limitRowMapLocalDistance`, generic) and
a finite cover. The slab cost is the supplied Riemannian `W₁` since the limit row of
`weakBckwdsDevSlabRows` is `Xᵢ` on `[kernelStartᵢ, Tᵢ]` with its own kernel.

*Refute notes.* Not vacuous: static flat rows `ℝ² × T^{n-2}` of growing size, identity maps.
`W₁` is finite on compact rows, so `toReal` hides no `∞`. Only an eventual statement is made,
so the junk values of `Dg.map m x` before `S ⊆ Dg.domain m` do not matter. `Λ` depends on `S`,
not on `m` or `x`. -/
def WeakBckwdsDevSplitPStarRadiusStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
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
        (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
      (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
        hcompat id),
    ∀ (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat →
    ∃ Λ : ℝ≥0, ∀ᶠ m in atTop, ∀ x ∈ S,
      ((Dg.map m x : (X (L.subsequence (ξ (φ m)))).data.M),
        (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ)) ∈
        kernelParabolicNeighborhood (X (L.subsequence (ξ (φ m)))).isKernel
          ((X (L.subsequence (ξ (φ m)))).data.basepoint, (X (L.subsequence (ξ (φ m)))).time)
          Λ 3 0

variable (E) in
/-- **Child (HE): `Lem_splitting_map_HE_control_beyond` on one row, backward window `3`.**
Bamler III, `RF-30-arxiv-2.tex` l.6454 (proof l.6476–6489), with `Prop_inheriting_bounds`
(l.2586), `Prop_int_ealphaf` (l.2192) and `Prop_properties_splitting_map` (l.3824). For every
`A` and `Λ` there are `Cb` and `δ₀ > 0` such that: on one closed Ricci flow `X`, regular on
`[T - δ⁻¹, T]` (`T` the row time, `δ ≤ δ₀`) with the supplied kernel slab starting before
`T - δ⁻¹`, heat solutions `y` on `[T - δ⁻¹, T]` forming a strong `(k, δ, 1)`-splitting map at
`(p, T)` with `-A ≤ 𝒩_{p,T}(1)` satisfy `|yⱼ| ≤ Cb` on `P*(p, T; Λ, 3, 0)`.

*Why true (route, as Lane A's proved `abs_centredCoord_le_pstarLinear`).* For `w ∈ P*`, at the
comparison time `s = T - 3 - τ`, `τ = 12 κ(n) (1 + Λ)²`: the reproduction formula
`yⱼ(w) = ∫ yⱼ(s) dν_{w; s}`, the weighted comparison `dν_{w; s} ≤ C_w e^{f/4} dν_{p,T; s}`
(`weighted_kernel_measure_comparison_bound`; its entropy input `𝒩_{p,T}(3 + τ) ≥ -A - C(n, τ)`
from `pointedNashEntropy_two_scale` and the scalar lower bound), Young, the second moment
`∫ yⱼ(s)² dν_{p,T;s} ≤ 4 (T - s)` (`second_moment_bounds`, which uses `mean`) and
`∫ e^{f/2} ≤ eⁿ`. Only `k`-independent constants enter.

*Refute notes.* (1) Not vacuous: flat `ℝ² × T^{n-2}`, linear `y`, `|yⱼ| ≤ d ≤ Λ + O(1)`.
(2) Without `mean` it fails (`yⱼ + c`); `mean` is a field of `IsStrongSplittingMap`.
(3) `P*` is the clipped neighbourhood of the supplied kernel; `W₁` is finite on a compact row.
(4) `Λ = 0` gives the empty `P*`. -/
def WeakBckwdsDevSplitHEControlStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (A : ℝ) (Λ : ℝ≥0), ∃ Cb δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (X : ClosedUnitRicciSource.{u} E) {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ) (δ : ℝ),
    0 < δ → δ ≤ δ₀ →
    Icc (splittingStart X.time δ 1) X.time ⊆ X.domain.regular →
    X.kernelStart ≤ splittingStart X.time δ 1 →
    (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
      (Icc (splittingStart X.time δ 1) X.time ×ˢ univ)) →
    (∀ j, ∀ s ∈ Icc (splittingStart X.time δ 1) X.time, ∀ x,
      HasDerivWithinAt (fun s => y j s x) (sliceLaplacian X.data.S.base.metric s (y j s) x)
        (Icc (splittingStart X.time δ 1) X.time) s) →
    -A ≤ X.entropy →
    IsStrongSplittingMap X.data.S.base.metric X.kernel X.time δ 1 X.data.basepoint y →
    ∀ (j : Fin k) (w : X.data.M × ℝ),
      w ∈ kernelParabolicNeighborhood X.isKernel (X.data.basepoint, X.time) Λ 3 0 →
      |y j w.2 w.1| ≤ Cb

/-! ## The assembly -/

/-- **`WeakBckwdsDevSplitSupStatement` (E-y-i) over (P*) and (HE).** Take `Λ` from (P*) and
`Cb, δ₀` from (HE) at `A = Y`; eventually `εᵢ ≤ δ₀` and `δ₀⁻¹ ≤ Dᵢ` along
`i = L.subsequence (ξ (φ m)) → ∞`, and (HE) at `δ = δ₀` on the row `Xᵢ` gives `Cb`. -/
theorem weakBckwdsDevSplitSup_of_children
    (hP : WeakBckwdsDevSplitPStarRadiusStatement.{u} E)
    (hHE : WeakBckwdsDevSplitHEControlStatement.{u} E) :
    WeakBckwdsDevSplitSupStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t ht L ξ hξ hD φ R C hlim M hM hSet hI hIn hcompat Dg j S
    hSc hSsub
  obtain ⟨Λ, hΛ⟩ := hP n hn hn2 Y X D ε y U ψ h t ht L ξ hξ hD φ R C hlim M hM hSet hI hIn
    hcompat Dg S hSc hSsub
  obtain ⟨Cb, δ₀, hδ₀, hbd⟩ := hHE Y Λ
  refine ⟨Cb, ?_⟩
  have hι : Tendsto (fun m => L.subsequence (ξ (φ m))) atTop atTop :=
    ((L.strictMono.comp hξ).comp hlim.1).tendsto_atTop
  have hεv : ∀ᶠ m in atTop, ε (L.subsequence (ξ (φ m))) < δ₀ :=
    hι.eventually ((tendsto_order.1 h.tolerance_tendsto).2 δ₀ hδ₀)
  have hDv : ∀ᶠ m in atTop, δ₀⁻¹ ≤ D (L.subsequence (ξ (φ m))) :=
    hι.eventually (h.window_tendsto.eventually_ge_atTop δ₀⁻¹)
  filter_upwards [hΛ, hεv, hDv] with m hm hεm hDm x hx
  set i := L.subsequence (ξ (φ m)) with hi
  have hss : splittingStart (X i).time δ₀ 1 = (X i).time - δ₀⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hsub : Icc (splittingStart (X i).time δ₀ 1) (X i).time ⊆
      Icc ((X i).time - D i) (X i).time := Icc_subset_Icc (by rw [hss]; linarith) le_rfl
  have hks : (X i).kernelStart ≤ splittingStart (X i).time δ₀ 1 := by
    rw [hss]; linarith [h.kernel_start i]
  have hreg : Icc (splittingStart (X i).time δ₀ 1) (X i).time ⊆ (X i).domain.regular :=
    (Icc_subset_Icc hks le_rfl).trans (h.regular i)
  exact hbd (X i) (y i) δ₀ hδ₀ le_rfl hreg hks
    (fun j' => (h.smooth i j').mono (prod_mono hsub Subset.rfl))
    (fun j' s hs x' => (h.heat i j' s (hsub hs) x').mono hsub) (h.entropy i)
    ((h.split i).mono (h.tolerance_pos i) hεm.le) j _ (hm x hx)

end RicciFlow.Bamler.Structure
