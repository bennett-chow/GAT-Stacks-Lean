/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceWindowChildrenProof

/-! # The slice-glue identification with function-limit transfer along subsequences

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5800–5838 (proof of
`Thm_limit_from_almost_cone`: points `(x'_i, t'_i) → x'_∞` within `𝒞`, l.5815, and
`Lem_nu_Pstar_bound`, l.5816); Bamler II, Theorem 9.31 (`Thm_smooth_convergence`).

## Why primed siblings

The three statements `CodimTwoSliceGlueIdentifyStatementGen`,
`CodimTwoSliceGlueIdentifyWindowStatementGen` and `CodimTwoSliceWindowLimitEmbedStatementGen`
end with a transfer of function limits quantified over **every** `χ : ℕ → ℕ`. For constant
`χ ≡ k` a function limit is the exact identity `Q_{φ k} ∘ L.chart k = q` on all of `N`
(`SliceConvergence.functionLimit_const_eq`), so the clause demands an exact identity at one
index, including at points off the chart domains, where a slice convergence is unconstrained:
the clause is false as stated (see `Checks/ClaudeAGlueConstChi001`). In the paper a
function limit `Q_i ∘ chart_i → q` is a limit along a **subsequence**, and the only consumer
(`codimTwoRegularSliceConeDataAtAgeCompat_of_children`) uses the clause only with
`StrictMono χ`. The primed siblings below are identical except that the transfer clause
takes `StrictMono χ →` before its function-limit hypothesis; this is the faithful reading.

## Contents

* the primed statements and the re-proved consumers
  (`codimTwoRegularSliceConeDataAtAgeCompat_of_children'`,
  `codimTwoConeRadialChartsAtAgeCompatGen_of_glue_children'`,
  `codimTwoSliceGlueIdentify_of_children'`, `codimTwoSliceGlueIdentifyWindow_of_children'`);
* the primed limit embedding split into two strictly smaller children
  (`codimTwoSliceWindowLimitEmbed_of_children'`): the geometric reparametrization
  `CodimTwoSliceWindowReparamStatementGen` and the analytic transfer
  `ManifoldReparamFunctionLimitStatement`.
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

/-! ## The primed statements -/

variable (E) in
/-- **`CodimTwoSliceGlueIdentifyStatementGen` with transfer along subsequences.** Identical to
`CodimTwoSliceGlueIdentifyStatementGen` except that the final transfer of function limits is
asserted only for `StrictMono χ`. Faithful: the paper's function limits are limits along
subsequences (Bamler III l.5781, 5803–5838); the unprimed form is false for constant `χ`, where
it demands the exact identity `Q ∘ L'.chart (ψ k) = Q ∘ L.chart k` on all of `N`. Why true:
see the unprimed docstring; for `StrictMono χ` the transfer follows from `Φ_i⁻¹ ∘ ι → id` in
`C^∞_loc` composed along the subsequence `χ`.

Off-route (false for non-smooth `Q`, by the junk-derivative counterexample of
`CodimTwoSliceReparamProof.lean`; use `CodimTwoSliceGlueIdentifyStatementGen''`). -/
def CodimTwoSliceGlueIdentifyStatementGen' (n : ℕ) : Prop :=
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
            StrictMono χ → L.FunctionLimit Q χ q → L'.FunctionLimit Q (fun i => ψ (χ i)) q
variable (E) in
/-- **`CodimTwoSliceGlueIdentifyWindowStatementGen` with transfer along subsequences.** The case
`w < -a` of `CodimTwoSliceGlueIdentifyStatementGen'`; identical to the unprimed window statement
except that the transfer clause takes `StrictMono χ`. Faithful for the same reason: function
limits in the paper are along subsequences, and the unprimed clause is false for constant `χ`.

Off-route (false for non-smooth `Q`, by the junk-derivative counterexample of
`CodimTwoSliceReparamProof.lean`; use `CodimTwoSliceGlueIdentifyWindowStatementGen''`). -/
def CodimTwoSliceGlueIdentifyWindowStatementGen' (n : ℕ) : Prop :=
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
            StrictMono χ → L.FunctionLimit Q χ q → L'.FunctionLimit Q (fun i => ψ (χ i)) q
variable (E) in
/-- **`CodimTwoSliceWindowLimitEmbedStatementGen` with transfer along subsequences.** Identical
to `CodimTwoSliceWindowLimitEmbedStatementGen` except that the transfer clause takes
`StrictMono χ`. Faithful: the paper transfers `C^∞_loc` limits along subsequences; for constant
`χ` the unprimed clause demands `Q ∘ L'.chart (ψ k) = Q ∘ D.map (ψ k) ∘ ι` exactly on `N`, which
fails when `L'.chart` is changed off its domain. Why true: see the unprimed docstring and the
split `codimTwoSliceWindowLimitEmbed_of_children'` below.

Off-route (false for non-smooth `Q`, by the junk-derivative counterexample of
`CodimTwoSliceReparamProof.lean`; use `CodimTwoSliceWindowLimitEmbedStatementGen''`). -/
def CodimTwoSliceWindowLimitEmbedStatementGen' (n : ℕ) : Prop :=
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
            StrictMono χ → (ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q ∧
              ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N, MapCInfConvergenceOnCompacts c.target
                (fun i z => Q (φ (κ (ψ (χ i)))) (D.map (ψ (χ i)) (ι (c.symm z))))
                (fun z => q (c.symm z))) →
            L'.FunctionLimit Q (fun i => ψ (χ i)) q
/-! ## The consumer, re-proved over the primed identification -/

/-- **The regular slice at one age as a slice of glued maps**, over the primed identification
child (transfer along subsequences); the proof of
`codimTwoRegularSliceConeDataAtAgeCompat_of_children` uses the transfer only along the
`StrictMono χ` it is given. -/
theorem codimTwoRegularSliceConeDataAtAgeCompat_of_children' {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hId : CodimTwoSliceGlueIdentifyStatementGen'.{u} E n)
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
    have hχ' : StrictMono fun i => ns (ψ₂ (χ i)) := (hns.comp hψ₂).comp hχ
    have hq' := hlimT (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q hχ hq
    refine hdata (fun i => ns (ψ₂ (χ i))) hχ' yinf q ⟨hy.1, fun j c hc => ?_⟩ hq'
    have hf : L.FunctionLimit (fun i => y i j ((X i).T + -a)) χ (yinf j) := ⟨hy.1 j, hy.2 j⟩
    exact (hlimT (fun i => y i j ((X i).T + -a)) χ (yinf j) hχ hf).2 c hc

/-- **Limit-compatible radial cone charts at one age** over the primed identification child. -/
theorem codimTwoConeRadialChartsAtAgeCompatGen_of_glue_children' {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hId : CodimTwoSliceGlueIdentifyStatementGen'.{u} E n)
    (hExt : CodimTwoRegularChartStaticExtendStatementGen.{u} E n)
    (hB : SplitRadialConeStructureStatement.{u} n) :
    CodimTwoConeRadialChartsAtAgeCompatStatementGen.{u} E n :=
  codimTwoConeRadialChartsAtAgeCompatGen_of_children
    (codimTwoRegularSliceConeDataAtAgeCompat_of_children' hData hG hId hExt) hB

/-! ## The identification, re-proved over the primed window case -/

/-- **The primed identification** over the primed window case and the embedding child. Off the
window (`-a ≤ w`) the glued maps are redefined at time `-a` (`redefineAt`), `ψ = id`, `L = L'`,
and the transfer is the identity. -/
theorem codimTwoSliceGlueIdentify_of_children' {n : ℕ}
    (hW : CodimTwoSliceGlueIdentifyWindowStatementGen'.{u} E n)
    (hEm : CodimTwoSliceRegularEmbedStatementGen.{u} E n) :
    CodimTwoSliceGlueIdentifyStatementGen'.{u} E n := by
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
    fun K hK => ⟨K, hK, Eventually.of_forall fun i => fun _ hz => hz⟩, fun Q χ q _ h => h⟩
  have h : ∃ x', ι x' = ι x := ⟨x, rfl⟩
  change L'.chart i x = map' i (ι x)
  rw [show map' i (ι x) = L'.chart i h.choose from dite_eq_left h, hinj h.choose_spec]

/-! ## The window case, re-proved over the primed limit embedding -/

/-- **The primed window case** over the primed limit embedding and the metric-pullback child:
`L.chart i = D.map (ψ i) ∘ ι` on `ι⁻¹(D.domain (ψ i))`. -/
theorem codimTwoSliceGlueIdentifyWindow_of_children' {n : ℕ}
    (hA : CodimTwoSliceWindowLimitEmbedStatementGen'.{u} E n)
    (hB : CodimTwoSliceGluePullbackMetricStatementGen.{u} E) :
    CodimTwoSliceGlueIdentifyWindowStatementGen'.{u} E n := by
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
    fun Q χ q hχ h => hfun Q χ q hχ h⟩
  obtain ⟨c, c', hc', hint, W, V, θ, h1, h2, h3, h4, h5, h6, h7, -⟩ := hpatch x
  exact ⟨c, c', hc', hint, W, V, θ, h1, h2, h3, h4, h5, h6, h7⟩

/-- **The primed window case over the primed limit embedding alone**, with the proved
metric-pullback child `codimTwoSliceGluePullbackMetric`. -/
theorem codimTwoSliceGlueIdentifyWindow_of_limitEmbed' {n : ℕ}
    (hA : CodimTwoSliceWindowLimitEmbedStatementGen'.{u} E n) :
    CodimTwoSliceGlueIdentifyWindowStatementGen'.{u} E n :=
  codimTwoSliceGlueIdentifyWindow_of_children' hA codimTwoSliceGluePullbackMetric

/-! ## The primed limit embedding, split at the paper's steps -/

variable (E) in
/-- **Child (the reparametrization; Bamler III l.5815–5816 with Bamler II Theorem 9.31(c),
Lemma `Lem_nu_Pstar_bound`).** In the situation of `CodimTwoSliceWindowLimitEmbedStatementGen'`
(window time `w < -a`), after a subsequence `ψ` there are an injective `ι : N → ℛ*_{-a}` with
isometric regular-chart patches and maps `h_j : N → N` with `L'.chart (ψ j) = D.map (ψ j) ∘ ι ∘
h_j` on each compact set eventually, `h_j` mapping each compact set into a fixed compact set,
smooth near each compact set eventually, and `h_j → id` in `C^∞` in every chart.

Why true (paper steps). (1) *Density floor ⇒ convergence within `𝒞`*: for `x ∈ N` the density
floor of `L'` and `Lem_nu_Pstar_bound` put `(L'.chart_j x, T_j - a)` in a fixed `P*`-ball, so
after a subsequence these points converge within `𝒞` (l.5815–5816). (2) *The limit lies in
`ℛ*`*: the curvature-radius floor of `L'` and Theorem 9.31 put the limit in `ℛ*_{-a}` (time
`-a ∈ (w, 0)`), and 9.31(c) gives `θ_j(x) = D.map_j⁻¹(L'.chart_j x)` for large `j`.
(3) *Arzelà–Ascoli*: the metric convergences of `L'` and `D` give `C^∞_loc` bounds on `θ_j`,
so along a diagonal subsequence `θ_j → ι` with `ι^* g^∞_{-a} = g`; `ι` is injective (the
charts are injective almost isometries on balls of fixed size) and open in `ℛ_{-a}` (equal
dimensions). Put `h_j = ι⁻¹ ∘ θ_j` where defined (and `id` elsewhere); `h_j → id` in `C^∞_loc`.

Strictly smaller than `CodimTwoSliceWindowLimitEmbedStatementGen'`: it has no function-limit
transfer and no capture clause (both derived from it below with the analytic child). -/
def CodimTwoSliceWindowReparamStatementGen (n : ℕ) : Prop :=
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
          ∃ h : ℕ → N → N,
            (∀ K : Set N, IsCompact K → ∃ K' : Set N, IsCompact K' ∧ ∀ᶠ j in atTop,
              MapsTo (h j) K K' ∧ ∀ x ∈ K, L'.chart (ψ j) x = D.map (ψ j) (ι (h j x))) ∧
            (∀ K : Set N, IsCompact K → ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧
              ∀ᶠ j in atTop, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (h j) U) ∧
            (∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N, ∀ K ⊆ c.target, IsCompact K →
              ∀ᶠ j in atTop, ∀ z ∈ K, h j (c.symm z) ∈ c.source) ∧
            ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N,
              MapCInfConvergenceOnCompacts c.target (fun j z => c (h j (c.symm z))) id

/-- **Child (transfer of `C^∞_loc` function limits under near-identity reparametrizations;
the analytic step of Bamler II Theorem 9.31 used in Bamler III l.5781, 5803–5838).** On a
manifold `N`, if `f_j → q` in `C^∞` in every chart, the maps `h_j : N → N` are smooth near each
compact set eventually, map chart compacta into the chart source eventually and converge to
`id` in `C^∞` in every chart, and `G_j = f_j ∘ h_j` on each compact set eventually, then
`G_j → q` in `C^∞` in every chart.

Why true. Fix a chart `c` and a compact `K ⊆ c.target`; take a compact neighbourhood
`K₁ ⊆ c.target` of `K`. Eventually `G_j ∘ c⁻¹ = (f_j ∘ c⁻¹) ∘ H_j` on `K₁` with
`H_j = c ∘ h_j ∘ c⁻¹` smooth, `H_j → id` in `C^∞` on `K₁`, `H_j(K₁)` in a compact subset of
`c.target`; by Faà di Bruno each derivative of `(f_j ∘ c⁻¹) ∘ H_j - q ∘ c⁻¹` at `K` is a
polynomial in derivatives of `f_j ∘ c⁻¹ - q ∘ c⁻¹` at `H_j(K)` (small), of `q ∘ c⁻¹` at
`H_j z` versus `z` (small, `q` smooth, `H_j → id` uniformly) and of `H_j - id` (small). The
`H_j` are local diffeomorphisms near `K` for large `j`, so this also holds with Mathlib's
convention `fderiv = 0` at points where `f_j` is not differentiable: `f_j ∘ c⁻¹ ∘ H_j` is
differentiable at `z` exactly when `f_j ∘ c⁻¹` is at `H_j z`.

Strictly smaller than `CodimTwoSliceWindowLimitEmbedStatementGen'`: a statement about a single
manifold, with no rows, limit flow, slice convergence or glued maps. -/
def ManifoldReparamFunctionLimitStatement : Prop :=
  ∀ {d : ℕ} (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (f G : ℕ → N → ℝ) (h : ℕ → N → N) (q : N → ℝ),
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ q →
    (∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
      (fun j z => f j (c.symm z)) (fun z => q (c.symm z))) →
    (∀ K : Set N, IsCompact K → ∃ U : Set N, IsOpen U ∧ K ⊆ U ∧
      ∀ᶠ j in atTop, ContMDiffOn (𝓡 d) (𝓡 d) ∞ (h j) U) →
    (∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∀ K ⊆ c.target, IsCompact K →
      ∀ᶠ j in atTop, ∀ z ∈ K, h j (c.symm z) ∈ c.source) →
    (∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N,
      MapCInfConvergenceOnCompacts c.target (fun j z => c (h j (c.symm z))) id) →
    (∀ K : Set N, IsCompact K → ∀ᶠ j in atTop, ∀ x ∈ K, G j x = f j (h j x)) →
    ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
      (fun j z => G j (c.symm z)) (fun z => q (c.symm z))

/-- **The primed limit embedding** over the reparametrization and the analytic transfer. The
capture is read off from `L'.chart (ψ j) = D.map (ψ j) ∘ ι ∘ h_j`; the transfer passes the
reparametrization data along the `StrictMono χ` (this is where `StrictMono χ` is used). -/
theorem codimTwoSliceWindowLimitEmbed_of_children' {n : ℕ}
    (hRe : CodimTwoSliceWindowReparamStatementGen.{u} E n)
    (hT : ManifoldReparamFunctionLimitStatement.{u}) :
    CodimTwoSliceWindowLimitEmbedStatementGen'.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
    N _ _ _ _ _ g L' D hwa
  obtain ⟨ψ, hψ, ι, hinj, hstar, hpatch, h, hcapH, hsm, hsrc, hconv⟩ :=
    hRe hE Y X y δ htol hδ hsplit hst hss φ R C hRC w M hlt hS hI hIn hcompat κ hκ a ha
      N g L' D hwa
  refine ⟨ψ, hψ, ι, hinj, hstar, hpatch, fun K hK => ?_, ?_⟩
  · obtain ⟨K', hK', hev⟩ := hcapH K hK
    refine ⟨K', hK', hev.mono fun j hj => ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨h j x, hj.1 hx, (hj.2 x hx).symm⟩
  · intro Q χ q hχ hQ
    have hev : Tendsto χ atTop atTop := hχ.tendsto_atTop
    refine ⟨hQ.1, hT N (fun i x => Q (φ (κ (ψ (χ i)))) (D.map (ψ (χ i)) (ι x)))
      (fun i x => Q (φ (κ (ψ (χ i)))) (L'.chart (ψ (χ i)) x)) (fun i => h (χ i)) q hQ.1
      hQ.2 (fun K hK => ?_) (fun c hc K hKt hK => hev.eventually (hsrc c hc K hKt hK))
      (fun c hc => (hconv c hc).comp_subseq hχ) (fun K hK => ?_)⟩
    · obtain ⟨U, hU, hKU, hU'⟩ := hsm K hK
      exact ⟨U, hU, hKU, hev.eventually hU'⟩
    · obtain ⟨K', -, hK'⟩ := hcapH K hK
      refine (hev.eventually hK').mono fun i hi x hx => ?_
      rw [hi.2 x hx]

/-! ## The composite -/

/-- **The regular slice at one age as a slice of glued maps**, over the data and gluing
children, the reparametrization and analytic transfer children, the regular-embedding child
and the static extension child (every transfer along subsequences). -/
theorem codimTwoRegularSliceConeDataAtAgeCompat_of_strict_children {n : ℕ}
    (hData : CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n)
    (hG : LimitRowSpacetimeGlueAlongStatement.{u} E)
    (hRe : CodimTwoSliceWindowReparamStatementGen.{u} E n)
    (hT : ManifoldReparamFunctionLimitStatement.{u})
    (hEm : CodimTwoSliceRegularEmbedStatementGen.{u} E n)
    (hExt : CodimTwoRegularChartStaticExtendStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeCompatStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAgeCompat_of_children' hData hG
    (codimTwoSliceGlueIdentify_of_children'
      (codimTwoSliceGlueIdentifyWindow_of_limitEmbed'
        (codimTwoSliceWindowLimitEmbed_of_children' hRe hT)) hEm) hExt

end RicciFlow.Bamler.Structure
