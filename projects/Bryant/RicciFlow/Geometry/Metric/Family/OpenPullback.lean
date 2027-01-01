/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Geometry.Metric.Family.ClosedSlabLocalExtension
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-!
# Smoothness of metric families that are local pullbacks

DifferentialGeometry's `chartGramMatrix_joint_contMDiffOn_of_parametric_pullback` and the
repository's `jointContMDiffOn_of_pullback_inner` and `locallySmoothOn_of_pullback_inner` pull joint
smoothness of a metric family back along a **global** smooth map. This file proves the local
version: if, near a point `(s, y)` and for times near `s` in a set `B`, a family `G` on `N` is the
pullback of a jointly smooth family `g` on `M` by a map `f : N → M` that is only smooth **at**
`y`, then the chart Gram coefficients of `G` are smooth within `B × U` at `(s, y)`. Since joint
smoothness within a closed slab is read off chart Gram coefficients pointwise, and the repository
already turns joint smoothness within a closed slab into local smooth extensions, this gives
`MetricFamilyLocallySmoothOn` for families that are only locally pullbacks (lane FB-5b of the
flow-box plan, where the local form `Φ_r = ι_ψ ∘ θ` holds with `θ` smooth only on an open set).

## Main results

- `chartGramMatrix_contMDiffWithinAt_of_eventually_pullback_inner`: the chart Gram coefficients
  of a local pullback are smooth within `B × U` at the point.
- `metricFamilyLocallySmoothOn_self`: every metric family is locally smoothly extendible on a
  degenerate slab `[c, c]` (the extension is `g_c`, constant in time).
- `metricFamilyLocallySmoothOn_of_chartGramMatrix`: smoothness of the chart Gram coefficients
  within `[c, d] × U` for every chart frame gives `MetricFamilyLocallySmoothOn g c d`, through
  DG's `metricCLMSection_jointContMDiffOn_of_chartGram_on` and the repository's
  `locallySmoothOn_of_jointContMDiffOn_closed`.

The first two results are generic (candidates for the DG / metric-family exchange, decision D5 of
the flow-box plan); DG and the repository have only the global-map versions.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory):
`chartGramMatrix_contMDiffWithinAt_of_eventually_pullback_inner` from
`chartGramMatrix_joint_contMDiffOn_of_parametric_pullback` in
`Geometry/Metric/Family/JointSmoothness.lean`. Changes: a map smooth at one point in place of a
smooth map, the pullback identity holding only eventually, and the conclusion `ContMDiffWithinAt` in
place of `ContMDiffOn`.
-/

noncomputable section

open Bundle Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Metric.Family

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] in
/-- **Chart Gram coefficients of a local pullback.** Let `g` be jointly smooth within `A × M`, let
`f : N → M` be smooth at `p.2`, and suppose that for `q` near `p` with `q.1 ∈ B` the metric
`G_{q.1}` at `q.2` is the pullback of `g_{q.1}` at `f q.2` by `df`, and that times of `B` near
`p.1` lie in `A`. Then each chart Gram coefficient `(r, x) ↦ G_r(x)(e_i(x), e_j(x))` of the chart
frame at `x₀` is smooth within `B × U_{x₀}` at `p`, for `p.2 ∈ U_{x₀}`. This is DG's
`chartGramMatrix_joint_contMDiffOn_of_parametric_pullback` with a map smooth at one point and the
pullback identity holding only eventually. -/
theorem chartGramMatrix_contMDiffWithinAt_of_eventually_pullback_inner
    (g : ℝ → SmoothRiemannianMetric I M) (A : Set ℝ)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (A ×ˢ univ))
    (G : ℝ → SmoothRiemannianMetric J N) (B : Set ℝ) {f : N → M} {p : ℝ × N}
    (hf : ContMDiffAt J I ∞ f p.2) (hpB : p.1 ∈ B) (hBA : ∀ᶠ r in 𝓝[B] p.1, r ∈ A)
    (hinner : ∀ᶠ q in 𝓝[B ×ˢ univ] p, ∀ v w : TangentSpace J q.2,
      (G q.1).inner q.2 v w =
        (g q.1).inner (f q.2) (mfderiv J I f q.2 v) (mfderiv J I f q.2 w))
    (x₀ : N) (i j : Fin (Module.finrank ℝ F))
    (hx₀ : p.2 ∈ (trivializationAt F (TangentSpace J) x₀).baseSet) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞
      (fun q : ℝ × N => chartGramMatrix (I := J) (G q.1) x₀ q.2 i j)
      (B ×ˢ (trivializationAt F (TangentSpace J) x₀).baseSet) p := by
  set T := B ×ˢ (trivializationAt F (TangentSpace J) x₀).baseSet with hT
  have hAT : ∀ᶠ q in 𝓝[T] p, q.1 ∈ A :=
    (continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun q hq => hq.1).eventually hBA
  have hpA : p.1 ∈ A := hBA.self_of_nhdsWithin hpB
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × N => (q.1, f q.2)) p :=
    contMDiffAt_fst.prodMk (hf.comp p contMDiffAt_snd)
  have hmaps : MapsTo (fun q : ℝ × N => (q.1, f q.2)) (T ∩ {q | q.1 ∈ A}) (A ×ˢ univ) :=
    fun _ hq => ⟨hq.2, mem_univ _⟩
  have hmetric : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod J) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × N => (⟨f q.2, (g q.1).inner (f q.2)⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (T ∩ {q | q.1 ∈ A}) p :=
    (hg (p.1, f p.2) ⟨hpA, mem_univ _⟩).comp p hmap.contMDiffWithinAt hmaps
  have hvec (k : Fin (Module.finrank ℝ F)) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod J) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × N => TotalSpace.mk' E (E := TangentSpace I)
          (f q.2) (mfderiv J I f q.2 (chartBasisVecFiber (I := J) x₀ k q.2))) p := by
    have hv := (chartBasisVec_contMDiffOn (I := J) x₀ k).contMDiffAt
      ((trivializationAt F (TangentSpace J) x₀).open_baseSet.mem_nhds hx₀)
    exact ContMDiffAt.partial_mfderiv_apply (Φ := fun _ : ℝ => f) (hf.comp p contMDiffAt_snd)
      (hv.comp p contMDiffAt_snd) (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by norm_num)
  have happ := ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (E₃ := Bundle.Trivial M ℝ) (b := fun q : ℝ × N => f q.2)
    hmetric (hvec i).contMDiffWithinAt (hvec j).contMDiffWithinAt
  rw [Bundle.contMDiffWithinAt_totalSpace] at happ
  have hs := (contMDiffWithinAt_inter' hAT).1 happ.2
  refine hs.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_mono _ (prod_mono subset_rfl (subset_univ _)) hinner] with q hq
    exact hq _ _
  · exact hinner.self_of_nhdsWithin ⟨hpB, mem_univ _⟩ _ _

omit [FiniteDimensional ℝ E] in
/-- **The degenerate slab.** Every metric family is locally smoothly extendible on `[c, c]`: the
extension `(r, x) ↦ g_c(x)`, constant in time, is smooth and agrees with `g` at time `c`. -/
theorem metricFamilyLocallySmoothOn_self (g : ℝ → SmoothRiemannianMetric I M) (c : ℝ) :
    MetricFamilyLocallySmoothOn g c c := by
  intro _ _
  refine ⟨univ, univ_mem, fun z => (g c).inner z.2,
    ((g c).contMDiff.comp contMDiff_snd).contMDiffOn, ?_⟩
  rintro z - ⟨hz, -⟩
  rw [show z.1 = c from le_antisymm hz.2 hz.1]

variable [I.Boundaryless]

/-- **Local smooth extendibility from the chart Gram coefficients.** If, for every chart frame,
the chart Gram coefficients `(r, x) ↦ g_r(x)(e_i(x), e_j(x))` are smooth within
`[c, d] × U_{x₀}`, then `g` is locally smoothly extendible on `[c, d]`. For `c < d` this is DG's
`metricCLMSection_jointContMDiffOn_of_chartGram_on` followed by the repository's interval
extension `locallySmoothOn_of_jointContMDiffOn_closed`; for `c = d` it is
`metricFamilyLocallySmoothOn_self`. -/
theorem metricFamilyLocallySmoothOn_of_chartGramMatrix (g : ℝ → SmoothRiemannianMetric I M)
    {c d : ℝ} (hcd : c ≤ d)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Icc c d ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    MetricFamilyLocallySmoothOn g c d := by
  rcases hcd.lt_or_eq with hlt | rfl
  · exact locallySmoothOn_of_jointContMDiffOn_closed g hlt
      (metricCLMSection_jointContMDiffOn_of_chartGram_on g (Icc c d) hgram)
  · exact metricFamilyLocallySmoothOn_self g c

end RicciFlow.Geometry.Metric.Family

end
