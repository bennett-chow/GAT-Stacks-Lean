/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialLocalJetChildren
import RicciFlow.Bamler.Structure.WeakBckwdsDevSplitSupProof

/-! # (J-coord), the coordinate jet on compacta of `ℛ*`, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_splitting_map_HE_control_beyond`
(l.6454, proof l.6476–6489), l.7129 ("standard local derivative estimates"), the locally smooth
convergence `q_i → q_∞` of the Claim `eq_tdrrm_q_bound` (l.5827); Bamler II, arXiv v2
`synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

`weakBckwdsDevRowCoordJetOnCompact'_of_children` proves the frozen
`WeakBckwdsDevRowCoordJetOnCompactStatement'` (`WeakBckwdsDevRowRadialLocalJetChildren.lean`)
over two named children (both **open**):

* (P*′) `WeakBckwdsDevCoordPStarRadiusStatement` (row specific, convergence): for glued maps
  `Dg : LimitRowSpacetimeMapsAlong'` (**without** the point clause of Theorem 9.31(c)) and a
  compact `S ⊆ ℛ*`, one `Λ` with `(Dg.map m x, Tᵢ + t(x)) ∈ P*(pᵢ, Tᵢ; Λ, 3, 0)` eventually.
  The frozen statement binds `'` maps and no age clause on `t`, so neither the proved
  `weakBckwdsDevSplitPStarRadius` (`''` maps, `Tᵢ - tᵢ ∈ [1, 2]`) nor
  `weakBckwdsDevSplitSup` applies; the route here is through the kernel floor.
* (J-heat) `LimitRowHeatJetOnCompactStatement` (generic in the rows): heat solutions of the
  rows, smooth on `[Tₘ + a, Tₘ]` and bounded on compacta of `ℛ*` along `'` glued maps, have
  eventually bounded slice Laplacian and `g`-gradient at the glued points of a compact
  `Q ⊆ ℛ*`.

Proved here:

* `weakBckwdsDevCoordSup_of_pStar`: the `C⁰` bound on compacta of `ℛ*` (the intermediate
  `WeakBckwdsDevCoordSupStatement`) from (P*′) and the proved (HE)
  `weakBckwdsDevSplitHEControl`, as `weakBckwdsDevSplitSup_of_children`;
* `weakBckwdsDevRowCoordJetOnCompact'_of_children`: (J-coord) from the `C⁰` bound and
  (J-heat) applied to `uₘ = yⱼ` (heat equation and smoothness on `[Tₘ - 3, Tₘ]` once
  `Dₘ ≥ 3`, `WeakBckwdsRowHyps.{heat, smooth}`), with `B = Σⱼ (|C⁰ⱼ| + |Bⱼ|)`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, the point clause of Theorem 9.31(c), `SurvivalFloorExit*`,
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

/-! ## The children -/

variable (E) in
/-- **Child (P*′): a uniform `P*`-radius for compacta of `ℛ*` along `'` glued maps.** In the
setting of `WeakBckwdsDevRowCoordJetOnCompactStatement'`, for a compact `S ⊆ ℛ*` there is one
`Λ` such that, eventually in `m`, for all `x ∈ S` the row point `(Dg.map m x, Tᵢ + t(x))`,
`i = L.subsequence (ξ (φ m))`, lies in `P*(pᵢ, Tᵢ; Λ, 3, 0)` of the supplied kernel of `Xᵢ`.

*Why true (route, through the kernel floor; no point clause).* The time clauses: the times of
`ℛ*` lie in `(-3, 0)` (`limitRowStar`) and `kernelStartᵢ < Tᵢ - 3` once `m ≥ M`
(`shiftStart < -3`). The distance clause: on `S` the times are `≤ -δ < 0` (compactness) and
`K(pᵢ, Tᵢ; Dg.map m x, Tᵢ + t(x)) ≥ c₀ > 0` eventually (`Dg.density_lower` at shift `0`). The
Gaussian upper bound (`limitRowSlabGaussian`, proved: width `10`, prefactor `τ^{-n/2}` with
`τ = -t(x) ∈ [δ, 3]`, Nash entropy `𝒩_{pᵢ,Tᵢ}(τ) ≥ -Y - C(n)` from `-Y ≤ 𝒩_{pᵢ,Tᵢ}(1)` and
`pointedNashEntropy_two_scale`) turns the floor into
`d_{W₁}(ν_{pᵢ,Tᵢ; Tᵢ + t(x)}, δ_{Dg.map m x}) ≤ D₀(c₀, δ, Y, n)`; the `1`-Lipschitz property of
the conjugate heat kernels in `W₁` (Bamler I, Lemma 2.7) with the reproduction formula bounds
the `W₁` distance at the base time `Tᵢ - 3` by the same `D₀`; take `Λ = D₀ + 1`.

*Refute notes.* (1) Not vacuous: static flat rows `ℝ² × T^{n-2}` of growing size, identity
maps. (2) Without the kernel floor it fails (maps composed with far translations of flat rows),
but `density_lower` is a field of `LimitRowSpacetimeMapsAlong'`. (3) Only an eventual statement:
junk values of `Dg.map m x` before `S ⊆ Dg.domain m` do not matter. (4) `Λ` depends on `S`, not
on `m` or `x`. -/
def WeakBckwdsDevCoordPStarRadiusStatement : Prop :=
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
    (hcompat : RegularPartsCompatible (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
    (Dg : LimitRowSpacetimeMapsAlong' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
      hcompat id)
    (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat →
    ∃ Λ : ℝ≥0, ∀ᶠ m in atTop, ∀ x ∈ S,
      ((Dg.map m x : (X (L.subsequence (ξ (φ m)))).data.M),
        (weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ)) ∈
        kernelParabolicNeighborhood (X (L.subsequence (ξ (φ m)))).isKernel
          ((X (L.subsequence (ξ (φ m)))).data.basepoint, (X (L.subsequence (ξ (φ m)))).time)
          Λ 3 0

variable (E) in
/-- **Child (J-heat), generic: interior jet bounds for heat solutions along `'` glued maps**
(Bamler II Theorem 9.31; the "standard local derivative estimates" of Bamler III l.7129). For
limit rows `Z`, an `𝔽`-limit `(φ, R, C)`, the window `a < 0` and glued maps
`Dg : LimitRowSpacetimeMapsAlong'` along the whole sequence: if `uₘ` is eventually jointly
smooth on `[Tₘ + a, Tₘ] × M`, solves `∂ₜ u = Δ_{g(t)} u` there, and on every compact
`S ⊆ ℛ*` the reads `uₘ(Tₘ + t(x), Dg.map m x)` are eventually bounded uniformly in `m`, then for
a compact `Q ⊆ ℛ*` there is `B` with, eventually, for every `θ ∈ Q` at `x = Dg.map m θ` and
time `Tₘ + t(θ)`: `|Δ uₘ| ≤ B` and `|d_x uₘ(v)| ≤ B |v|_g`.

*Why true (route).* Cover `Q` by finitely many compact chart boxes `c(ch⁻¹ K, ·)` inside `ℛ*`
(every chart-window point at window times is in `ℛ*`, `lrhcg_mem_star`). In
`(x₁, s) ↦ uₘ(Tₘ + s, Dg.map m (c(ch⁻¹ x₁, s)))` the heat equation is the drift equation with
`A = G⁻¹`, `b = -G^{ab}Γ^k_ab + G^{km}τ_m` (`lrhcg_heatDrift`), coefficients eventually bounded
in every `C^r` and uniformly elliptic (`lrhcg_coeffBound`, `lrhcg_elliptic`); these lemmas are
stated for `''` maps but read only `'` fields. With the `C⁰` hypothesis,
`driftParabolicJetFromSup` (proved, every order `r`) bounds the chart derivatives of order
`≤ 2`. Intrinsically: the slice differential is invertible once `det G ≠ 0`, `v = dΨ(w)` with
`λ |w|² ≤ G(w, w) = |v|²_g`, so `|du(v)| ≤ |∂f| λ^{-1/2} |v|_g`; and
`Δu = G^{kl}(∂_k∂_l f - Γ^m_kl ∂_m f)` on the slice (`movingSliceLaplacian`), bounded by the
`C²` chart bound, the ellipticity and the `C¹` bound of `G`.

*Refute notes.* (1) Not vacuous: static flat rows, identity maps, `u` a linear coordinate
(`Δu = 0`, `|du| = 1`). (2) Without the `C⁰` hypothesis it fails (`uₘ = m ℓ`, `ℓ` linear on
flat rows). (3) Points of `ℛ*` have times in `(a, 0)`, interior to the smooth window, so the
one-sided heat equation at the ends never enters. (4) Junk: before `Q ⊆ Dg.domain m` the value
`Dg.map m θ` is arbitrary, but the bound is only claimed eventually. -/
def LimitRowHeatJetOnCompactStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ), a < 0 →
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
      (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
      (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
      (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
      (u : ∀ m, ℝ → (Z (φ m)).M → ℝ),
    (∀ᶠ m in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (u m))
      (Icc ((Z (φ m)).T + a) (Z (φ m)).T ×ˢ univ)) →
    (∀ᶠ m in atTop, ∀ s ∈ Icc ((Z (φ m)).T + a) (Z (φ m)).T, ∀ x,
      HasDerivWithinAt (fun s => u m s x) (sliceLaplacian (Z (φ m)).S.base.metric s (u m s) x)
        (Icc ((Z (φ m)).T + a) (Z (φ m)).T) s) →
    (∀ S : Set R.flow.SpaceTime, IsCompact S → S ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
      ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ S,
        |u m ((Z (φ m)).T + (x.time : ℝ)) (Dg.map m x)| ≤ Cb) →
    ∀ Q : Set R.flow.SpaceTime, IsCompact Q → Q ⊆ limitRowStar Z φ R C M a hI hIn hcompat →
    ∃ B : ℝ, ∀ᶠ m in atTop, ∀ θ ∈ Q,
      |sliceLaplacian (Z (φ m)).S.base.metric ((Z (φ m)).T + (θ.time : ℝ))
          (u m ((Z (φ m)).T + (θ.time : ℝ))) (Dg.map m θ)| ≤ B ∧
        ∀ v : TangentSpace 𝓘(ℝ, E) (Dg.map m θ),
          |mvfderiv 𝓘(ℝ, E) (u m ((Z (φ m)).T + (θ.time : ℝ))) (Dg.map m θ) v| ≤
          B * Real.sqrt (((Z (φ m)).S.base.metric ((Z (φ m)).T + (θ.time : ℝ))).inner
            (Dg.map m θ) v v)

/-! ## The `C⁰` bound over (P*′) and the proved (HE) -/

variable (E) in
/-- **The `C⁰` bound of the splitting maps on compacta of `ℛ*` along `'` glued maps**
(intermediate; Bamler III, `Lem_splitting_map_HE_control_beyond`, l.6454). In the setting of
`WeakBckwdsDevRowCoordJetOnCompactStatement'`, on every compact `S ⊆ ℛ*` each component `yⱼ`,
at the row time `Tₘ + t(x)` and read along `Dg.map m`, is eventually bounded uniformly in
`m`. -/
def WeakBckwdsDevCoordSupStatement : Prop :=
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
    (hcompat : RegularPartsCompatible (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3)))
    (Dg : LimitRowSpacetimeMapsAlong' (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn
      hcompat id),
    ∀ (j : Fin (n - 2)) (S : Set R.flow.SpaceTime), IsCompact S →
    S ⊆ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3) hI hIn hcompat →
    ∃ Cb : ℝ, ∀ᶠ m in atTop, ∀ x ∈ S,
      |y (L.subsequence (ξ (φ m))) j
        ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (x.time : ℝ)) (Dg.map m x)| ≤ Cb

/-- **The `C⁰` bound over (P*′) and the proved (HE).** Take `Λ` from (P*′) and `Cb, δ₀` from
`weakBckwdsDevSplitHEControl` at `A = Y`; eventually `εᵢ ≤ δ₀` and `δ₀⁻¹ ≤ Dᵢ` along
`i = L.subsequence (ξ (φ m)) → ∞`, and (HE) at `δ = δ₀` on the row `Xᵢ` gives `Cb`. -/
theorem weakBckwdsDevCoordSup_of_pStar (hP : WeakBckwdsDevCoordPStarRadiusStatement.{u} E) :
    WeakBckwdsDevCoordSupStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hM hSet hI hIn hcompat Dg j S
    hSc hSsub
  obtain ⟨Λ, hΛ⟩ := hP n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hM hSet hI hIn
    hcompat Dg S hSc hSsub
  obtain ⟨Cb, δ₀, hδ₀, hbd⟩ := weakBckwdsDevSplitHEControl (E := E) Y Λ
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

/-! ## The assembly -/

/-- **(J-coord) over (P*′) and (J-heat).** For each component `j`, the `C⁰` bound
(`weakBckwdsDevCoordSup_of_pStar`) on `Q` gives `C⁰ⱼ`, and (J-heat) with `uₘ = yⱼ` (smooth and
solving the heat equation on `[Tₘ - 3, Tₘ]` once `Dₘ ≥ 3`, `WeakBckwdsRowHyps.{smooth, heat}`;
the `C⁰` hypothesis is the same bound on every compact `S ⊆ ℛ*`) gives `Bⱼ`; take
`B = Σⱼ (|C⁰ⱼ| + |Bⱼ|)`. -/
theorem weakBckwdsDevRowCoordJetOnCompact'_of_children
    (hP : WeakBckwdsDevCoordPStarRadiusStatement.{u} E)
    (hJ : LimitRowHeatJetOnCompactStatement.{u} E) :
    WeakBckwdsDevRowCoordJetOnCompactStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ M hlt hS hI hIn hcompat Dg Q hQc hQs
  have hh := h.comp (L.strictMono.comp hξ).tendsto_atTop
  have hlim := hh.limitRow_tolerance_tendsto hD
  have hsup := weakBckwdsDevCoordSup_of_pStar hP n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hZ
    M hlt hS hI hIn hcompat Dg
  -- eventually the windows exceed `3`
  have hD3 : ∀ᶠ m in atTop, 3 ≤ D (L.subsequence (ξ (φ m))) :=
    (hh.window_tendsto.comp hZ.1.tendsto_atTop).eventually_ge_atTop 3
  have hj : ∀ j : Fin (n - 2), ∃ B : ℝ, ∀ᶠ m in atTop, ∀ θ ∈ Q,
      |y (L.subsequence (ξ (φ m))) j
          ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (θ.time : ℝ)) (Dg.map m θ)| ≤ B ∧
        |sliceLaplacian (weakBckwdsDevSlabRows h L hξ hD (φ m)).S.base.metric
          ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (θ.time : ℝ))
          (y (L.subsequence (ξ (φ m))) j
            ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (θ.time : ℝ))) (Dg.map m θ)| ≤ B ∧
        ∀ v : TangentSpace 𝓘(ℝ, E) (Dg.map m θ),
          |mvfderiv 𝓘(ℝ, E) (y (L.subsequence (ξ (φ m))) j
            ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (θ.time : ℝ))) (Dg.map m θ) v| ≤
          B * Real.sqrt (((weakBckwdsDevSlabRows h L hξ hD (φ m)).S.base.metric
            ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + (θ.time : ℝ))).inner
              (Dg.map m θ) v v) := by
    intro j
    have hsm : ∀ᶠ m in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (y (L.subsequence (ξ (φ m))) j))
        (Icc ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + -3)
          (weakBckwdsDevSlabRows h L hξ hD (φ m)).T ×ˢ univ) := by
      filter_upwards [hD3] with m hm
      refine (hh.smooth (φ m) j).mono (prod_mono (Icc_subset_Icc ?_ le_rfl) subset_rfl)
      change (X (L.subsequence (ξ (φ m)))).time - D (L.subsequence (ξ (φ m))) ≤
        (X (L.subsequence (ξ (φ m)))).time + -3
      linarith
    have hheat : ∀ᶠ m in atTop, ∀ s ∈ Icc ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + -3)
        (weakBckwdsDevSlabRows h L hξ hD (φ m)).T, ∀ x,
        HasDerivWithinAt (fun s => y (L.subsequence (ξ (φ m))) j s x)
          (sliceLaplacian (weakBckwdsDevSlabRows h L hξ hD (φ m)).S.base.metric s
            (y (L.subsequence (ξ (φ m))) j s) x)
          (Icc ((weakBckwdsDevSlabRows h L hξ hD (φ m)).T + -3)
            (weakBckwdsDevSlabRows h L hξ hD (φ m)).T) s := by
      filter_upwards [hD3] with m hm s hs x
      have hsub : Icc ((X (L.subsequence (ξ (φ m)))).time + -3)
          (X (L.subsequence (ξ (φ m)))).time ⊆
          Icc ((X (L.subsequence (ξ (φ m)))).time - D (L.subsequence (ξ (φ m))))
            (X (L.subsequence (ξ (φ m)))).time := Icc_subset_Icc (by linarith) le_rfl
      exact (hh.heat (φ m) j s (hsub hs) x).mono hsub
    obtain ⟨C₀, hC₀⟩ := hsup j Q hQc hQs
    obtain ⟨B₁, hB₁⟩ := hJ Y (weakBckwdsDevSlabRows h L hξ hD) hlim φ R C hZ (-3) M
      (by norm_num) hlt hS hI hIn hcompat Dg (fun m => y (L.subsequence (ξ (φ m))) j) hsm hheat
      (fun S hSc hSs => hsup j S hSc hSs) Q hQc hQs
    refine ⟨max C₀ B₁, ?_⟩
    filter_upwards [hC₀, hB₁] with m h0 h1 θ hθ
    obtain ⟨k1, k2⟩ := h1 θ hθ
    exact ⟨(h0 θ hθ).trans (le_max_left _ _), k1.trans (le_max_right _ _), fun v =>
      (k2 v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))⟩
  choose B hB using hj
  refine ⟨∑ j, |B j|, ?_⟩
  have hBle : ∀ j, B j ≤ ∑ j, |B j| := fun j =>
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (B i))
      (Finset.mem_univ j))
  filter_upwards [eventually_all.2 hB] with m hm θ hθ i
  obtain ⟨j1, j2, j3⟩ := hm i θ hθ
  exact ⟨j1.trans (hBle i), j2.trans (hBle i), fun v => (j3 v).trans
    (mul_le_mul_of_nonneg_right (hBle i) (Real.sqrt_nonneg _))⟩

end RicciFlow.Bamler.Structure
