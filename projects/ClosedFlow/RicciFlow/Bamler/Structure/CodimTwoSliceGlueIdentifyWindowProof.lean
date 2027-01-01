/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAgeCompatChildrenProof

/-! # The window case of the slice-glue identification, over two smaller children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5803–5838 (the identification of a
slice limit with `ℛ_{-a}` in the proof of `Thm_limit_from_almost_cone`); Bamler II,
`synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`, l.5430), parts (a), (c).

`codimTwoSliceGlueIdentifyWindow_of_children` proves the frozen
`CodimTwoSliceGlueIdentifyWindowStatementGen E n` (the case `w < -a`) over two children, split
at the two steps of the paper's argument:

* `CodimTwoSliceWindowLimitEmbedStatementGen E n` (**the limit embedding**, Theorem 9.31(c) with
  the capture): after a subsequence `ψ`, the maps `D.map_{ψ i}⁻¹ ∘ L'.chart_{ψ i}` converge to an
  injective isometric embedding `ι : N → ℛ*_{-a}`, reading smoothly through regular charts, with
  the capture of chart images and the transfer of function limits. It does not construct any
  slice convergence or glued maps.
* `CodimTwoSliceGluePullbackMetricStatementGen E` (**pullback of the metric convergence**,
  Theorem 9.31(a)): for any glued maps `D` and any isometric embedding `ι` of a Riemannian
  manifold into `ℛ*_t` that reads smoothly through regular charts, the pullbacks of the row
  metrics by `D.map_i ∘ ι` converge to `g` in every chart. It involves no `L'` and no limit.

**Proved here.** The slice convergence `L` with `L.chart i = D.map (ψ i) ∘ ι` on the domains
`ι⁻¹(D.domain (ψ i))`: continuity of `ι`, openness and exhaustion of the domains, smoothness
(composition of `D.slice_smooth` with the chart reading of `ι`), injectivity (`D.injOn` at the
common time `-a` and injectivity of `ι`), and the radius and density floors (from those of `D`
on the compact `ι(K) ⊆ ℛ*`); the glued maps are `D' = D.subseq hψ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **An isometric regular-chart patch of `ι : N → ℛ` at time `t` around `x`**: near `x`, `ι`
reads as `y ↦ c(c'⁻¹(θ y), t)` for a regular chart `c` with `t` interior to its times, an atlas
chart `c'` and a smooth `θ` into `c'.target`, and `ι` pulls back the slice metric `g'_t` of `c`
to `g`. -/
def IsRegularSliceIsometricPatch {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (t : ℝ)
    (ι : N → R.flow.SpaceTime) (x : N) : Prop :=
  ∃ (c : R.flow.RegularChart) (c' : OpenPartialHomeomorph c.Carrier
      (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧ t ∈ interior c.times ∧
    ∃ (W : Set N) (V : Set (EuclideanSpace ℝ (Fin c.dim)))
      (θ : N → EuclideanSpace ℝ (Fin c.dim)),
      IsOpen W ∧ x ∈ W ∧ IsOpen V ∧ V ⊆ c'.target ∧
      ContMDiffOn (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) ∞ θ W ∧ MapsTo θ W V ∧
      (∀ x' ∈ W, ∃ h : t ∈ c.times, ι x' = c.toSpaceTime (c'.symm (θ x'), ⟨t, h⟩)) ∧
      ∀ x' ∈ W, ∀ v v' : TangentSpace (𝓡 d) x',
        g.inner x' v v' = (c.metric t).inner (c'.symm (θ x'))
          (mfderiv (𝓡 d) (𝓡 c.dim) (fun z => c'.symm (θ z)) x' v)
          (mfderiv (𝓡 d) (𝓡 c.dim) (fun z => c'.symm (θ z)) x' v')

/-! ## The children -/

variable (E) in
/-- **Off-route (false as stated for constant `χ`; see
`Checks/ClaudeAGlueConstChi001`). Use the primed sibling
`CodimTwoSliceWindowLimitEmbedStatementGen'` (`CodimTwoSliceGlueIdentifyStrictProof.lean`) with
`StrictMono χ`.**

**Child (the limit embedding; Bamler II Theorem 9.31(c) and the capture; Bamler III
lines 5803–5838).** In the situation of `CodimTwoSliceGlueIdentifyWindowStatementGen` (window
time `w < -a`), after a subsequence `ψ` there is an injective `ι : N → ℛ*_{-a}` with isometric
regular-chart patches at `-a` everywhere, such that the chart images of compacta under `L'`
are captured by `D.map_{ψ i} ∘ ι` of compacta, and limits of row functions through
`D.map_{ψ i} ∘ ι` are limits through `L'`.

Why true. For `x ∈ N`, the density floor of `L'` and the Gaussian upper bound of the conjugate
heat kernel bound the `P*`-distance of `(L'.chart_i x, T_i - a)` from the basepoint, so after a
subsequence these points converge within `C` to a point of time `-a ∈ (w, 0)`, which lies in
`ℛ*` by the curvature-radius floor (Theorem 9.31). By 9.31(c) the points
`θ_i(x) := D.map_i⁻¹(L'.chart_i x)` are defined for large `i` and converge to that point; the
metric convergences of `L'` and of `D` give `C^∞_loc` bounds, so (Arzelà–Ascoli, diagonal
subsequence) `θ_i → ι` in `C^∞_loc` with `ι^* g^∞_{-a} = g`. Injectivity of `ι` follows from the
volume comparison of disjoint images. Since `ι(N)` is open in `ℛ_{-a}` (equal dimensions) and
`ι⁻¹ ∘ θ_i → id` in `C^∞_loc`, the capture and the transfer of function limits follow.

Strictly smaller than the target: it constructs neither the slice convergence `L` nor the glued
maps `D'` (its conclusion is about the single map `ι`). -/
def CodimTwoSliceWindowLimitEmbedStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ (w : ℝ) (M : ℕ), (∀ k, (X (φ (k + M))).toLimitRow.shiftStart < w) →
      Setting (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)
        (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C M w)
        (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow (fun i => (X i).toLimitRow) φ R M w o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow (fun i => (X i).toLimitRow) φ R M w)),
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
        [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
        (g : SmoothRiemannianMetric (𝓡 n) N)
        (L' : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ i)) (-a) g)
        (D : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat
          κ), w < -a →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ι : N → R.flow.SpaceTime,
          Function.Injective ι ∧
          (∀ x, ι x ∈ limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat) ∧
          (∀ x, IsRegularSliceIsometricPatch g R (-a) ι x) ∧
          (∀ K : Set N, IsCompact K → ∃ K' : Set N, IsCompact K' ∧
            ∀ᶠ i in atTop, L'.chart (ψ i) '' K ⊆ (fun x => D.map (ψ i) (ι x)) '' K') ∧
          ∀ (Q : ∀ i, (X i).M → ℝ) (χ : ℕ → ℕ) (q : N → ℝ),
            (ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q ∧
              ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N, MapCInfConvergenceOnCompacts c.target
                (fun i z => Q (φ (κ (ψ (χ i)))) (D.map (ψ (χ i)) (ι (c.symm z))))
                (fun z => q (c.symm z))) →
            L'.FunctionLimit Q (fun i => ψ (χ i)) q

variable (E) in
/-- **Child (pullback of the metric convergence; Bamler II Theorem 9.31(a)).** For glued maps
`D` along any subsequence and an isometric embedding `ι : (N, g) → ℛ*` with isometric
regular-chart patches at a time `t`, the row metrics at `T_i + t` pulled back by `D.map_i ∘ ι`
converge to `g` in `C^p` on compacta of every chart of `N`.

Why true. Cover a compact `K ⊆ c.target` by finitely many compact pieces, each inside one patch
`(c₁, c₁', W, θ)`. On such a piece `D.map_i ∘ ι ∘ c.symm = F_i ∘ Θ` with
`F_i = D.map_i ∘ c₁(c₁'⁻¹(·), t)` and `Θ = θ ∘ c.symm` smooth into `V ⊆ c₁'.target`, so by the chain
rule the coordinate metric of `D.map_i ∘ ι` at `(z, v, v')` is that of `F_i` at
`(Θ z, dΘ v, dΘ v')`. The latter converges in `C^p` to `sliceMetricCoord (c₁.metric t) c₁'` on the
compact `Θ(piece) × B × B` (`D.slice_metric`, after rescaling the bilinear form to unit balls;
the images lie in `ℛ*`), and composed with the fixed smooth `(z, v, v') ↦ (Θ z, dΘ v, dΘ v')` it
converges in `C^p`; by the isometry the limit is `sliceMetricCoord g c`.

Strictly smaller than the target: no slice convergence `L'` and no limit appear. -/
def CodimTwoSliceGluePullbackMetricStatementGen : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (w : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)) (κ : ℕ → ℕ)
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat κ) (t : ℝ) {d : ℕ}
    (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (g : SmoothRiemannianMetric (𝓡 d) N) (ι : N → R.flow.SpaceTime),
    (∀ x, ι x ∈ limitRowStar Z φ R C M w hI hIn hcompat) →
    (∀ x, IsRegularSliceIsometricPatch g R t ι x) →
    ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∀ K ⊆ c.target, IsCompact K →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) p
      (fun i => rowSliceMetricCoord ((Z (φ (κ i))).S.base.metric ((Z (φ (κ i))).T + t))
        (fun x => D.map i (ι x)) c)
      (sliceMetricCoord g c)

/-! ## Basic facts on patches -/

section Patch

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N] {g : SmoothRiemannianMetric (𝓡 d) N}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {t : ℝ} {ι : N → R.flow.SpaceTime}

/-- A map with patches everywhere has time `t`. -/
theorem IsRegularSliceIsometricPatch.time_eq {x : N}
    (h : IsRegularSliceIsometricPatch g R t ι x) : ((ι x).time : ℝ) = t := by
  obtain ⟨c, c', -, -, W, V, θ, -, hxW, -, -, -, -, he, -⟩ := h
  obtain ⟨h, hx⟩ := he x hxW
  rw [hx]
  rfl

/-- A map with patches everywhere is continuous. -/
theorem continuous_of_isRegularSliceIsometricPatch
    (h : ∀ x, IsRegularSliceIsometricPatch g R t ι x) : Continuous ι := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨c, c', -, hint, W, V, θ, hWo, hxW, -, hVt, hθ, hθV, he, -⟩ := h x
  have h₀ : t ∈ c.times := interior_subset hint
  have hon : ContinuousOn (fun x' => c.toSpaceTime (c'.symm (θ x'), ⟨t, h₀⟩)) W :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      ((c'.continuousOn_symm.comp hθ.continuousOn fun x' hx' => hVt (hθV hx')).prodMk
        continuousOn_const)
  have hon' : ContinuousOn ι W := hon.congr fun x' hx' => by
    obtain ⟨h', he'⟩ := he x' hx'
    exact he'
  exact hon'.continuousAt (hWo.mem_nhds hxW)

end Patch

/-! ## The window case -/

/-- **The window case of the slice-glue identification** over the limit-embedding and the
metric-pullback children: `L.chart i = D.map (ψ i) ∘ ι` on `ι⁻¹(D.domain (ψ i))`. -/
theorem codimTwoSliceGlueIdentifyWindow_of_children {n : ℕ}
    (hA : CodimTwoSliceWindowLimitEmbedStatementGen.{u} E n)
    (hB : CodimTwoSliceGluePullbackMetricStatementGen.{u} E) :
    CodimTwoSliceGlueIdentifyWindowStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
    N _ _ _ _ _ g L' D hwa
  obtain ⟨ψ, hψ, ι, hinj, hstar, hpatch, hcap, hfun⟩ :=
    hA hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
      N g L' D hwa
  have hιt : ∀ x, ((ι x).time : ℝ) = -a := fun x => (hpatch x).time_eq
  have hιc : Continuous ι := continuous_of_isRegularSliceIsometricPatch hpatch
  have himg : ∀ K : Set N, ι '' K ⊆
      limitRowStar (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat := by
    rintro K _ ⟨x, -, rfl⟩
    exact hstar x
  let D' := D.subseq hψ
  let L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ (ψ i))) (-a) g :=
    { domain := fun i => ι ⁻¹' D'.domain i
      domain_open := fun i => (D'.domain_open i).preimage hιc
      exhausts := fun K hK => (D'.exhausts (ι '' K) (hK.image hιc) (himg K)).mono
        fun i hi x hx => hi ⟨x, hx, rfl⟩
      chart := fun i x => D'.map i (ι x)
      chart_smooth := fun i => by
        refine contMDiffOn_of_locally_contMDiffOn fun x hx => ?_
        obtain ⟨c, c', hc', hint, W, V, θ, hWo, hxW, -, hVt, hθ, hθV, he, -⟩ := hpatch x
        have h₀ : -a ∈ c.times := interior_subset hint
        have hsymm : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
          contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
        have hG : ContMDiffOn (𝓡 n) (𝓡 c.dim) ∞ (fun x' => c'.symm (θ x')) W :=
          hsymm.comp hθ fun x' hx' => hVt (hθV hx')
        have heq : ∀ x' ∈ W, ι x' = c.toSpaceTime (c'.symm (θ x'), ⟨-a, h₀⟩) := by
          intro x' hx'
          obtain ⟨h', he'⟩ := he x' hx'
          exact he'
        have hF := D'.slice_smooth c i (-a) h₀
        refine ⟨W, hWo, hxW, ?_⟩
        refine (hF.comp (hG.mono inter_subset_right) fun x' hx' => ?_).congr fun x' hx' => ?_
        · change c.toSpaceTime (c'.symm (θ x'), ⟨-a, h₀⟩) ∈ D'.domain i
          rw [← heq x' hx'.2]
          exact hx'.1
        · change D'.map i (ι x') = D'.map i (c.toSpaceTime (c'.symm (θ x'), ⟨-a, h₀⟩))
          rw [heq x' hx'.2]
      chart_injOn := fun i x hx x' hx' h =>
        hinj (D'.injOn i _ hx _ hx' (by rw [hιt, hιt]) h)
      metric_converges := hB (fun i => (X i).toLimitRow) φ R C M w hI hIn hcompat _ D' (-a) N
        g ι hstar hpatch
      radius_lower := fun K hK => by
        obtain ⟨r, hr, h⟩ := D'.radius_lower (ι '' K) (hK.image hιc) (himg K)
        refine ⟨r, hr, h.mono fun i hi z hz => ?_⟩
        have := hi (ι z) ⟨z, hz, rfl⟩
        rwa [hιt] at this
      density_lower := fun K hK => by
        obtain ⟨η, hη, c, hc, h⟩ := D'.density_lower (ι '' K) (hK.image hιc) (himg K)
        refine ⟨η, hη, c, hc, h.mono fun i hi σ hσ z hz => ?_⟩
        have := hi σ hσ (ι z) ⟨z, hz, rfl⟩
        rwa [hιt] at this }
  refine ⟨ψ, hψ, D', ι, L, fun _ => rfl, fun i x => rfl, fun x => ?_, hcap,
    fun Q χ q h => hfun Q χ q h⟩
  obtain ⟨c, c', hc', hint, W, V, θ, h1, h2, h3, h4, h5, h6, h7, -⟩ := hpatch x
  exact ⟨c, c', hc', hint, W, V, θ, h1, h2, h3, h4, h5, h6, h7⟩

end RicciFlow.Bamler.Structure
