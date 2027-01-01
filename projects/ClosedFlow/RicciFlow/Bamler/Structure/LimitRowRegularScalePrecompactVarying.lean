/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSliceVarying

/-! # The varying-age regular-scale limits are relatively compact in `ℛ_{-a}`, import-clean

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 6.20 (compactness of points) and
Theorem 9.31(a) (`Thm_smooth_convergence`); journal Definition 3.32 (natural topology).

* `limitRowRegularScaleLimitPrecompact'_of_children`: `LimitRowRegularScaleLimitPrecompact
  Statement' E` from the subconvergence statement `LimitRowRegularScaleSubconvergeStatement' E`,
  the proved `limitRowRegularScaleLimitSlice'` and the child
  `LimitRowRegularScaleDiagonalStatement' E` (diagonal approximation of limits).
* `limitRowRegularScaleLimitCompact'_of_children`: the compact capture
  `LimitRowRegularScaleLimitCompactStatement' E` from the same two inputs.

The slice manifold carries the subspace topology of the natural topology, so a sequence of
limits converges in `SliceManifold R.flow (-a) n` as soon as it converges in the natural
topology to a point of the slice manifold; no slice metric is used. The set `L` of limits is
sequentially compact: choose row points approximating `z j` (diagonal child), extract a further
subsequence converging within `C` to some `p` (subconvergence), so `z j → p` (diagonal child),
and `p` is itself a limit with the floors, a point of `L` (`limitRowRegularScaleLimitSlice'`).
The slice manifold is metrizable (Hausdorff, locally compact, second countable), so `L` is
compact, hence closed, and `closure L = L`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The inclusion of the slice manifold is a topological embedding. -/
theorem isEmbedding_sliceManifoldInclusion' {I : Set ℝ} (F : MetricFlow.{u} I) (t : ℝ)
    (n : ℕ) : Topology.IsEmbedding (sliceManifoldInclusion' F t n) :=
  Topology.IsEmbedding.subtypeVal.comp MetricFlow.SliceManifold.isEmbedding_val

variable (E) in
/-- **Child (diagonal approximation of within-`C` limits, varying ages).** Along an `𝔽`-limit
`(φ, R, C)` of limit rows, let the row points `x j k` of the rows `φ (κ j k)` at the relative
times `-sa j k`, `sa j k → a` as `k → ∞`, converge within `C` (reindexed along `κ j`) to the
point `z j` of the limit, for every `j`. Then there are indices `k j` with `κ j (k j)` strictly
increasing and `sa j (k j) → a` such that, along every subsequence `ξ`, if the chosen row points
converge within `C` to a point `p` of the limit, then `z (ξ j) → p` in the natural topology.

Why true (checked by hand). Exhaust `Iio (-a)` by compact windows `[a_j, b_j]`. For each `j`,
convergence within `C` along `κ j` gives (`eventually_kernelWindowGood_of_pointConvergesWithin`)
an index `k j`, as large as needed for strict monotonicity and `|sa j (k j) - a| < 1/j`, at which
the embedded backward kernels of `x j (k j)` and `z j` are `1/j`-close in `W₁` at every time of
`[a_j, b_j]` off a set of measure `≤ 1/j`. If the chosen points converge within `C` to `p` along
`ξ` (then `t(p) = -a = t(z j)`), the embedded kernels of the chosen points and of `p` are
`ε_j`-close, `ε_j → 0`, off a small set of each window; by the triangle inequality in `Z_t` and
isometry of the limit embedding, `d_{W₁}(ν_{z (ξ j); t}, ν_{p; t}) → 0` for a time `t` of
`(-a - r², -a)` outside both exceptional sets. Monotonicity of `d_{W₁}(ν_{·; t}, ν_{·; t})` in
`t` gives the bound at `-a - r²`, i.e. `z (ξ j) ∈ P(p, r)` eventually; parabolic balls form a
neighbourhood basis of the natural topology. -/
def LimitRowRegularScaleDiagonalStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ,
    ∀ (z : ℕ → R.flow.SpaceTime) (κ : ℕ → ℕ → ℕ) (sa : ℕ → ℕ → ℝ),
    (∀ j, StrictMono (κ j)) → (∀ j, Tendsto (sa j) atTop (𝓝 a)) →
    ∀ x : ∀ j k, (Z (φ (κ j k))).M,
      (∀ j, LimitRowAlongPointsConverge C (κ j) (fun k => -sa j k) (x j) (z j)) →
      ∃ k : ℕ → ℕ, StrictMono (fun j => κ j (k j)) ∧
        Tendsto (fun j => sa j (k j)) atTop (𝓝 a) ∧
        ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ p : R.flow.SpaceTime,
          LimitRowAlongPointsConverge C (fun j => κ (ξ j) (k (ξ j)))
            (fun j => -sa (ξ j) (k (ξ j))) (fun j => x (ξ j) (k (ξ j))) p →
          Tendsto (fun j => z (ξ j)) atTop (𝓝 p)

/-- **The varying-age regular-scale limits are sequentially compact** in the slice manifold. -/
theorem limitRowRegularScaleLimits'_isSeqCompact
    (hsub : LimitRowRegularScaleSubconvergeStatement'.{u} E)
    (hdiag : LimitRowRegularScaleDiagonalStatement'.{u} E) [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} (ha : 0 < a) {ρ : ℝ}
    (hρ : 0 < ρ) :
    IsSeqCompact (limitRowRegularScaleLimits' Z φ R C a ρ (Module.finrank ℝ E)) := by
  intro w hw
  choose κ hκ sa hsa x hx hconv using hw
  obtain ⟨k, hk, hsk, hlimit⟩ := hdiag Y Z φ R C hZ a
    (fun j => sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) (w j)) κ sa hκ hsa x
    hconv
  obtain ⟨ξ, hξ, p, hp⟩ := hsub Y Z hlim φ R C hZ a ha ρ hρ (fun j => κ j (k j)) hk
    (fun j => sa j (k j)) hsk (fun j => x j (k j)) (fun j => hx j (k j))
  have hz := hlimit ξ hξ p hp
  obtain ⟨z₀, rfl⟩ := limitRowRegularScaleLimitSlice' Y Z hlim φ R C hZ a ha ρ hρ _
    (hk.comp hξ) _ (hsk.comp hξ.tendsto_atTop) _ (fun j => hx (ξ j) (k (ξ j))) p hp
  refine ⟨z₀, ⟨_, hk.comp hξ, _, hsk.comp hξ.tendsto_atTop, _,
    fun j => hx (ξ j) (k (ξ j)), hp⟩, ξ, hξ, ?_⟩
  exact (isEmbedding_sliceManifoldInclusion' R.flow (-a) _).tendsto_nhds_iff.2 hz

/-- **The varying-age regular-scale limits are relatively compact in `ℛ_{-a}`** over the
subconvergence statement and the diagonal child. -/
theorem limitRowRegularScaleLimitPrecompact'_of_children
    (hsub : LimitRowRegularScaleSubconvergeStatement'.{u} E)
    (hdiag : LimitRowRegularScaleDiagonalStatement'.{u} E) :
    LimitRowRegularScaleLimitPrecompactStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ
  have hR : R.times = Iic 0 := hZ.2.1
  have := MetricFlow.SliceManifold.secondCountableTopology
    (F := R.flow) (t := -a) (n := Module.finrank ℝ E) (by rw [hR]; exact ordConnected_Iic)
    (by rw [hR]; exact ⟨-1, by norm_num, 0, mem_Iic.2 le_rfl, by norm_num⟩)
  have : TopologicalSpace.MetrizableSpace
      (MetricFlow.SliceManifold R.flow (-a) (Module.finrank ℝ E)) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have hK := (limitRowRegularScaleLimits'_isSeqCompact hsub hdiag hlim hZ ha hρ).isCompact
  rw [hK.isClosed.closure_eq]
  exact hK

/-- **Varying-age compact capture over the limit-slice and precompactness statements**: `K` is
the closure of the set of limits. -/
theorem limitRowRegularScaleLimitCompact'_of_slice_precompact
    (hslice : LimitRowRegularScaleLimitSliceStatement'.{u} E)
    (hpre : LimitRowRegularScaleLimitPrecompactStatement'.{u} E) :
    LimitRowRegularScaleLimitCompactStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ
  refine ⟨_, hpre Y Z hlim φ R C hZ a ha ρ hρ, fun κ hκ s hs x hx p hp => ?_⟩
  obtain ⟨z, rfl⟩ := hslice Y Z hlim φ R C hZ a ha ρ hρ κ hκ s hs x hx p hp
  exact ⟨z, subset_closure ⟨κ, hκ, s, hs, x, hx, hp⟩, rfl⟩

/-- **Varying-age compact capture over the subconvergence statement and the diagonal child.** -/
theorem limitRowRegularScaleLimitCompact'_of_children
    (hsub : LimitRowRegularScaleSubconvergeStatement'.{u} E)
    (hdiag : LimitRowRegularScaleDiagonalStatement'.{u} E) :
    LimitRowRegularScaleLimitCompactStatement'.{u} E :=
  limitRowRegularScaleLimitCompact'_of_slice_precompact limitRowRegularScaleLimitSlice'
    (limitRowRegularScaleLimitPrecompact'_of_children hsub hdiag)

end RicciFlow.Bamler.Structure
