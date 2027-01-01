/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceReparamProof

/-! # The slice-glue identification transferring limits of smooth row functions

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5781, 5800–5838; Bamler II,
Theorem 9.31 (`Thm_smooth_convergence`).

## Why double-primed siblings

The transfer clause
`∀ Q χ q, StrictMono χ → L.FunctionLimit Q χ q → L'.FunctionLimit Q (fun i => ψ (χ i)) q`
of `CodimTwoSliceGlueIdentifyStatementGen'` and `CodimTwoSliceGlueIdentifyWindowStatementGen'`
quantifies over arbitrary row functions `Q`. `MapCInfConvergenceOnCompacts` is phrased with
Mathlib's `iteratedFDeriv`, whose junk value `0` at non-differentiability points is not
preserved by the near-identity reparametrization relating `L.chart` and `L'.chart`; the
counterexample in the docstring of `CodimTwoSliceReparamProof.lean` (a perturbation with a
jump and a nowhere differentiable derivative) breaks the primed clause. In the paper only smooth
row functions are transferred: the coordinates `y_i` and the radial functions `q_i` at the time
`T_i - a`. The siblings below add to the transfer clause the hypothesis
`∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Q i)` (the row functions are eventually smooth
on the whole row manifold). It is *eventually*, not for all `i`, because the time `T_i - a`
lies in the band of the strong splitting map only once the tolerance is `≤ 1/2`
(`eventually_coord_radial_contMDiff`); that is exactly what the consumer can discharge.

The hypothesis implies the smoothness hypothesis of `CodimTwoSliceWindowLimitEmbedStatementGen''`
in the window case: there `L.chart i = D.map (ψ i) ∘ ι` is smooth on `L.domain i`, and these
domains exhaust `N`, so `Q ∘ D.map ∘ ι` is smooth on a neighbourhood of each compact set
eventually.

## Contents

* `CodimTwoSliceGlueIdentifyStatementGen''`, `CodimTwoSliceGlueIdentifyWindowStatementGen''`;
* `codimTwoSliceGlueIdentifyWindow_of_children''` (over the smooth-transfer limit embedding and
  the proved metric pullback), `codimTwoSliceGlueIdentify_of_children''`;
* the consumers `codimTwoRegularSliceConeDataAtAgeCompat_of_children''`,
  `codimTwoConeRadialChartsAtAgeCompatGen_of_glue_children''`, and the composites over the
  capture and preimage-limit children.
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

/-! ## The double-primed statements -/

variable (E) in
/-- **`CodimTwoSliceGlueIdentifyStatementGen'` transferring smooth row functions.** Identical to
`CodimTwoSliceGlueIdentifyStatementGen'` except that the transfer clause also assumes that the
row functions are eventually smooth, `∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Q i)`.
Faithful: the paper transfers only limits of smooth row functions (the coordinates and the
radial functions at `T_i - a`, Bamler III l.5781, 5803–5838). The primed clause, with arbitrary
`Q`, fails by the junk-derivative counterexample (`CodimTwoSliceReparamProof.lean`). Why true:
`-a ≤ w` is the identity transfer; `w < -a` is `codimTwoSliceGlueIdentifyWindow_of_children''`.
-/
def CodimTwoSliceGlueIdentifyStatementGen'' (n : ℕ) : Prop :=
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
          κ),
        ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ,
        ∃ (D' : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn
            hcompat (fun i => κ (ψ i)))
          (ι : N → R.flow.SpaceTime)
          (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ (ψ i))) (-a) g),
          (-a ∈ Ioo w 0 → D' = D.subseq hψ) ∧
          (∀ i (x : N), L.chart i x = D'.map i (ι x)) ∧
          (∀ x : N, ∃ (c : R.flow.RegularChart) (c' : OpenPartialHomeomorph c.Carrier
              (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧ -a ∈ interior c.times ∧
            ∃ (W : Set N) (V : Set (EuclideanSpace ℝ (Fin c.dim)))
              (θ : N → EuclideanSpace ℝ (Fin c.dim)),
              IsOpen W ∧ x ∈ W ∧ IsOpen V ∧ V ⊆ c'.target ∧
              ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) ∞ θ W ∧ MapsTo θ W V ∧
              ∀ x' ∈ W, ∃ h : -a ∈ c.times, ι x' = c.toSpaceTime (c'.symm (θ x'), ⟨-a, h⟩)) ∧
          (∀ K : Set N, IsCompact K → ∃ K' : Set N, IsCompact K' ∧
            ∀ᶠ i in atTop, L'.chart (ψ i) '' K ⊆ L.chart i '' K') ∧
          ∀ (Q : ∀ i, (X i).M → ℝ) (χ : ℕ → ℕ) (q : N → ℝ),
            StrictMono χ → (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Q i)) →
            L.FunctionLimit Q χ q → L'.FunctionLimit Q (fun i => ψ (χ i)) q

variable (E) in
/-- **`CodimTwoSliceGlueIdentifyWindowStatementGen'` transferring smooth row functions.** The
case `w < -a` of `CodimTwoSliceGlueIdentifyStatementGen''`; identical to the primed window
statement except that the transfer clause also assumes the row functions eventually smooth.
Faithful for the same reason (only smooth row functions are transferred in the paper; the
primed clause fails for non-smooth `Q`). -/
def CodimTwoSliceGlueIdentifyWindowStatementGen'' (n : ℕ) : Prop :=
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
        ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ,
        ∃ (D' : LimitRowSpacetimeMapsAlong' (fun i => (X i).toLimitRow) φ R C M w hI hIn
            hcompat (fun i => κ (ψ i)))
          (ι : N → R.flow.SpaceTime)
          (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (κ (ψ i))) (-a) g),
          (-a ∈ Ioo w 0 → D' = D.subseq hψ) ∧
          (∀ i (x : N), L.chart i x = D'.map i (ι x)) ∧
          (∀ x : N, ∃ (c : R.flow.RegularChart) (c' : OpenPartialHomeomorph c.Carrier
              (EuclideanSpace ℝ (Fin c.dim))),
            c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier ∧ -a ∈ interior c.times ∧
            ∃ (W : Set N) (V : Set (EuclideanSpace ℝ (Fin c.dim)))
              (θ : N → EuclideanSpace ℝ (Fin c.dim)),
              IsOpen W ∧ x ∈ W ∧ IsOpen V ∧ V ⊆ c'.target ∧
              ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) ∞ θ W ∧ MapsTo θ W V ∧
              ∀ x' ∈ W, ∃ h : -a ∈ c.times, ι x' = c.toSpaceTime (c'.symm (θ x'), ⟨-a, h⟩)) ∧
          (∀ K : Set N, IsCompact K → ∃ K' : Set N, IsCompact K' ∧
            ∀ᶠ i in atTop, L'.chart (ψ i) '' K ⊆ L.chart i '' K') ∧
          ∀ (Q : ∀ i, (X i).M → ℝ) (χ : ℕ → ℕ) (q : N → ℝ),
            StrictMono χ → (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Q i)) →
            L.FunctionLimit Q χ q → L'.FunctionLimit Q (fun i => ψ (χ i)) q

/-! ## The window case over the smooth-transfer limit embedding -/

/-- **The smooth-transfer window case** over the smooth-transfer limit embedding and the
metric-pullback child: `L.chart i = D.map (ψ i) ∘ ι` on `ι⁻¹(D.domain (ψ i))`. Eventual
smoothness of the row functions gives the smoothness of `Q ∘ D.map ∘ ι` near each compact set
asked by `CodimTwoSliceWindowLimitEmbedStatementGen''`, since `L.chart` is smooth on `L.domain`
and the domains exhaust `N`. -/
theorem codimTwoSliceGlueIdentifyWindow_of_children'' {n : ℕ}
    (hA : CodimTwoSliceWindowLimitEmbedStatementGen''.{u} E n)
    (hB : CodimTwoSliceGluePullbackMetricStatementGen.{u} E) :
    CodimTwoSliceGlueIdentifyWindowStatementGen''.{u} E n := by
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
    fun Q χ q hχ hQ h => hfun Q χ q hχ (fun K hK => ?_) h⟩
  · obtain ⟨c, c', hc', hint, W, V, θ, h1, h2, h3, h4, h5, h6, h7, -⟩ := hpatch x
    exact ⟨c, c', hc', hint, W, V, θ, h1, h2, h3, h4, h5, h6, h7⟩
  · have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
    obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
    have hidx : Tendsto (fun i => φ (κ (ψ (χ i)))) atTop atTop :=
      (hRC.1.comp (hκ.comp (hψ.comp hχ))).tendsto_atTop
    refine ⟨interior K', isOpen_interior, hKK', ?_⟩
    filter_upwards [hidx.eventually hQ, hχ.tendsto_atTop.eventually (L.exhausts K' hK')]
      with i hi hdom
    exact (hi.comp_contMDiffOn (L.chart_smooth (χ i))).mono (interior_subset.trans hdom)

/-- **The smooth-transfer window case over the limit embedding alone**, with the proved
metric-pullback child `codimTwoSliceGluePullbackMetric`. -/
theorem codimTwoSliceGlueIdentifyWindow_of_limitEmbed'' {n : ℕ}
    (hA : CodimTwoSliceWindowLimitEmbedStatementGen''.{u} E n) :
    CodimTwoSliceGlueIdentifyWindowStatementGen''.{u} E n :=
  codimTwoSliceGlueIdentifyWindow_of_children'' hA codimTwoSliceGluePullbackMetric

/-! ## The identification over the window case -/

/-- **The smooth-transfer identification** over the window case and the embedding child. Off
the window (`-a ≤ w`) the glued maps are redefined at time `-a` (`redefineAt`), `ψ = id`,
`L = L'`, and the transfer is the identity. -/
theorem codimTwoSliceGlueIdentify_of_children'' {n : ℕ}
    (hW : CodimTwoSliceGlueIdentifyWindowStatementGen''.{u} E n)
    (hEm : CodimTwoSliceRegularEmbedStatementGen.{u} E n) :
    CodimTwoSliceGlueIdentifyStatementGen''.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
    N _ _ _ _ _ g L' D
  by_cases hwa : w < -a
  · exact hW hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
      N g L' D hwa
  have hwa' : -a ≤ w := not_lt.mp hwa
  obtain ⟨ι, hinj, hpatch⟩ := hEm hE Y X y δ htol hδ hsplit hst hss φ R C hRC κ hκ a ha N g L'
  have hιt : ∀ x, ((ι x).time : ℝ) = -a := fun x => by
    obtain ⟨c, c', -, -, W, V, θ, -, hxW, -, -, -, -, he⟩ := hpatch x
    obtain ⟨h, hx⟩ := he x hxW
    rw [hx]
    rfl
  classical
  let map' := fun (k : ℕ) (z : R.flow.SpaceTime) =>
    if h : ∃ x, ι x = z then L'.chart k h.choose else D.map k z
  have hagree : ∀ k z, (z.time : ℝ) ≠ -a → map' k z = D.map k z := fun k z hz =>
    dite_eq_right fun ⟨x, hx⟩ => hz (hx ▸ hιt x)
  refine ⟨id, strictMono_id, D.redefineAt hwa' map' hagree, ι, L',
    fun h => absurd h.1 hwa, fun i x => ?_, hpatch,
    fun K hK => ⟨K, hK, Eventually.of_forall fun i => fun _ hz => hz⟩, fun Q χ q _ _ h => h⟩
  have h : ∃ x', ι x' = ι x := ⟨x, rfl⟩
  change L'.chart i x = map' i (ι x)
  rw [show map' i (ι x) = L'.chart i h.choose from dite_eq_left h, hinj h.choose_spec]

/-! ## The consumer over the smooth-transfer identification -/

/-- **The regular slice at one age as a slice of glued maps**, over the smooth-transfer
identification child. The transfer is applied only to the coordinates `y_i j (T_i - a)` and the
radial functions `q_i(T_i - a)`, which are smooth on the row once `T_i - a` lies in the band of
the strong splitting map (`eventually_coord_radial_contMDiff`). -/
theorem codimTwoRegularSliceConeDataAtAgeCompat_of_children'' {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hId : CodimTwoSliceGlueIdentifyStatementGen''.{u} E n)
    (hExt : CodimTwoRegularChartStaticExtendStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeCompatStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat s hs a ha
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨ψ₁, hψ₁, N, _, _, _, _, _, g, L₁, hNe, hcap, hdata⟩ :=
    hData hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  obtain ⟨ns, hns, ⟨D₀⟩⟩ := hG Y (fun i => (X i).toLimitRow) htol φ R C hZ w M hlt hS hI hIn
    hcompat (fun i => s (ψ₁ i)) (hs.comp hψ₁)
  obtain ⟨ψ₂, hψ₂, D, ι, L, -, hchart, hread, hcapT, hlimT⟩ :=
    hId hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat
      (fun i => s (ψ₁ (ns i))) ((hs.comp hψ₁).comp hns) a ha N g (L₁.subseq hns) D₀
  have P : CodimTwoSliceGlueCompat L D :=
    { incl := ι
      chart_eq := hchart
      patch := fun x => by
        obtain ⟨c, c', hc', hint, W, V, θ, hW, hxW, hV, hVt, hθs, hθV, hθe⟩ := hread x
        obtain ⟨h0, -⟩ := hθe x hxW
        obtain ⟨c₂, c₂', hc₂', hI2, V₀, V₂, τ, hV₀, hv₀, -, hV₂, hV₂t, hτ, hτV, hτe⟩ :=
          hExt hE Y X y δ htol hδ hsplit hst hss φ R C hRC a ha c c' hc' h0 hint (θ x)
            (hVt (hθV hxW))
        refine ⟨c₂, c₂', hc₂', hI2, W ∩ θ ⁻¹' V₀, V₂, τ ∘ θ,
          hθs.continuousOn.isOpen_inter_preimage hW hV₀, ⟨hxW, hv₀⟩, hV₂, hV₂t, ?_,
          fun x' hx' => hτV hx'.2, fun x' hx' => ?_⟩
        · exact (contMDiffOn_iff_contDiffOn.mpr hτ).comp (hθs.mono inter_subset_left)
            fun x' hx' => hx'.2
        · obtain ⟨_, he⟩ := hθe x' hx'.1
          obtain ⟨h₂, he₂⟩ := hτe (θ x') hx'.2
          exact ⟨h₂, he.trans he₂⟩ }
  refine ⟨fun i => ψ₁ (ns (ψ₂ i)), (hψ₁.comp hns).comp hψ₂, N, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, g, L, D, ⟨P⟩, hNe, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨K, hK, hev⟩ := hcap ρ hρ
    obtain ⟨K', hK', hev'⟩ := hcapT K hK
    refine ⟨K', hK', ?_⟩
    have hmono : StrictMono fun i => ns (ψ₂ i) := hns.comp hψ₂
    filter_upwards [hmono.tendsto_atTop.eventually hev, hev'] with i hi hi'
    exact hi.trans hi'
  · intro χ hχ yinf q hy hq
    have hsm := eventually_coord_radial_contMDiff (σ := fun i => i) strictMono_id htol hsplit ha
    have hsmy : ∀ j, ∀ᶠ i in atTop,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i j ((X i).T + -a)) := fun j =>
      hsm.mono fun i hi => by rw [← sub_eq_add_neg]; exact hi.1 j
    have hsmq : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        ((X i).toLimitRow.radial (y i) ((X i).T + -a)) :=
      hsm.mono fun i hi => by rw [← sub_eq_add_neg]; exact hi.2
    have hχ' : StrictMono fun i => ns (ψ₂ (χ i)) := (hns.comp hψ₂).comp hχ
    have hq' := hlimT (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q hχ hsmq hq
    refine hdata (fun i => ns (ψ₂ (χ i))) hχ' yinf q ⟨hy.1, fun j c hc => ?_⟩ hq'
    have hf : L.FunctionLimit (fun i => y i j ((X i).T + -a)) χ (yinf j) := ⟨hy.1 j, hy.2 j⟩
    exact (hlimT (fun i => y i j ((X i).T + -a)) χ (yinf j) hχ (hsmy j) hf).2 c hc

/-- **Limit-compatible radial cone charts at one age** over the smooth-transfer identification
child. -/
theorem codimTwoConeRadialChartsAtAgeCompatGen_of_glue_children'' {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hId : CodimTwoSliceGlueIdentifyStatementGen''.{u} E n)
    (hExt : CodimTwoRegularChartStaticExtendStatementGen.{u} E n)
    (hB : SplitRadialConeStructureStatement.{u} n) :
    CodimTwoConeRadialChartsAtAgeCompatStatementGen.{u} E n :=
  codimTwoConeRadialChartsAtAgeCompatGen_of_children
    (codimTwoRegularSliceConeDataAtAgeCompat_of_children'' hData hG hId hExt) hB

/-! ## The composites over the reparametrization children -/

/-- **The regular slice at one age as a slice of glued maps**, over the data and gluing
children, the capture and preimage-limit children of the reparametrization, the
regular-embedding child and the static extension child (the analytic transfer is proved). -/
theorem codimTwoRegularSliceConeDataAtAgeCompat_of_reparam_children'' {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hCap : CodimTwoSliceWindowCaptureStatementGen.{u} E n)
    (hPre : CodimTwoSliceWindowPreimageLimitStatementGen.{u} E n)
    (hEm : CodimTwoSliceRegularEmbedStatementGen.{u} E n)
    (hExt : CodimTwoRegularChartStaticExtendStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeCompatStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAgeCompat_of_children'' hData hG
    (codimTwoSliceGlueIdentify_of_children''
      (codimTwoSliceGlueIdentifyWindow_of_limitEmbed''
        (codimTwoSliceWindowLimitEmbed_of_reparam_children'' hCap hPre)) hEm) hExt

/-- **Limit-compatible radial cone charts at one age** over the same children and the split
radial cone structure child. -/
theorem codimTwoConeRadialChartsAtAgeCompatGen_of_reparam_children'' {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hCap : CodimTwoSliceWindowCaptureStatementGen.{u} E n)
    (hPre : CodimTwoSliceWindowPreimageLimitStatementGen.{u} E n)
    (hEm : CodimTwoSliceRegularEmbedStatementGen.{u} E n)
    (hExt : CodimTwoRegularChartStaticExtendStatementGen.{u} E n)
    (hB : SplitRadialConeStructureStatement.{u} n) :
    CodimTwoConeRadialChartsAtAgeCompatStatementGen.{u} E n :=
  codimTwoConeRadialChartsAtAgeCompatGen_of_children
    (codimTwoRegularSliceConeDataAtAgeCompat_of_reparam_children'' hData hG hCap hPre hEm hExt)
    hB

end RicciFlow.Bamler.Structure
