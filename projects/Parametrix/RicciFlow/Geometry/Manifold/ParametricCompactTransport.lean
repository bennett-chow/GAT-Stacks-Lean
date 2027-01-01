/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CompactTestTransport

/-!
# Jointly smooth transport with a common compact spatial support

The parameter set may have a boundary. The common spatial support supplies a
uniform zero neighborhood outside the target chart, so no regularity in other
parameter values is imposed. The same fixed partial diffeomorphism is retained.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Manifold
variable {E F EP : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {H G HP : Type*} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace HP]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {IP : ModelWithCorners ℝ EP HP}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] [T2Space N]
  [TopologicalSpace P] [ChartedSpace HP P]

/-- Push a parameter-dependent scalar through a fixed partial diffeomorphism,
extending it by zero outside the actual target. -/
def compactTransport (e : PartialDiffeomorph I J M N ∞)
    (f : P → M → ℝ) (p : P) : N → ℝ :=
  e.target.indicator (fun y => f p (e.symm y))

omit [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  [TopologicalSpace P] [ChartedSpace HP P] [T2Space N] in
/-- Exact values on the source and outside the image. -/
theorem compactTransport_apply (e : PartialDiffeomorph I J M N ∞)
    (f : P → M → ℝ) (p : P) (x : M) (hx : x ∈ e.source) :
    compactTransport e f p (e x) = f p x := by
  rw [compactTransport, indicator_of_mem (e.map_source hx)]
  exact congrArg (f p) (e.left_inv hx)

omit [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  [TopologicalSpace P] [ChartedSpace HP P] in
/-- One common compact spatial support remains common after transport. -/
theorem tsupport_compactTransport_subset (e : PartialDiffeomorph I J M N ∞)
    (f : P → M → ℝ) {T : Set P} {C : Set M} (hC : IsCompact C) (hCs : C ⊆ e.source)
    (hfs : ∀ p ∈ T, tsupport (f p) ⊆ C) (p : P) (hp : p ∈ T) :
    tsupport (compactTransport e f p) ⊆ e '' C := by
  have hK := hC.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hCs)
  apply closure_minimal _ hK.isClosed
  intro y hy
  change compactTransport e f p y ≠ 0 at hy
  have hyt : y ∈ e.target := by
    by_contra h
    exact hy (indicator_of_notMem h _)
  have hf : f p (e.symm y) ≠ 0 := by
    simpa only [compactTransport, indicator_of_mem hyt] using hy
  exact ⟨e.symm y, hfs p hp (subset_tsupport _ hf), e.right_inv hyt⟩

/-- The actual zero extension is jointly smooth on the original parameter set,
including its boundary. No smoothness outside that parameter set is required. -/
theorem contMDiffOn_compactTransport (e : PartialDiffeomorph I J M N ∞)
    (f : P → M → ℝ) {T : Set P} {C : Set M} (hC : IsCompact C) (hCs : C ⊆ e.source)
    (hf : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry f) (T ×ˢ univ))
    (hfs : ∀ p ∈ T, tsupport (f p) ⊆ C) :
    ContMDiffOn (IP.prod J) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (compactTransport e f))
      (T ×ˢ univ) := by
  have hK := hC.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hCs)
  have hKt : e '' C ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hCs hx)
  intro q hq
  by_cases hqt : q.2 ∈ e.target
  · have he := (e.contMDiffOn_invFun q.2 hqt).contMDiffAt (e.open_target.mem_nhds hqt)
    have hh : ContMDiffAt (IP.prod J) (IP.prod I) ∞
        (fun z : P × N => (z.1, e.symm z.2)) q :=
      contMDiffAt_fst.prodMk (he.comp q contMDiffAt_snd)
    have hd : ContMDiffWithinAt (IP.prod J) 𝓘(ℝ, ℝ) ∞
        (fun z : P × N => f z.1 (e.symm z.2)) (T ×ˢ univ) q :=
      (hf (q.1, e.symm q.2) ⟨hq.1, mem_univ _⟩).comp q
        hh.contMDiffWithinAt
        (show MapsTo (fun z : P × N => (z.1, e.symm z.2)) (T ×ˢ univ) (T ×ˢ univ) from
          fun z hz => ⟨hz.1, mem_univ _⟩)
    apply hd.congr_of_eventuallyEq
    · filter_upwards [(e.open_target.preimage continuous_snd).mem_nhds hqt |>
        Filter.Eventually.filter_mono nhdsWithin_le_nhds] with z hz
      exact (indicator_of_mem hz (fun y => f z.1 (e.symm y)))
    · exact (indicator_of_mem hqt (fun y => f q.1 (e.symm y)))
  · have hn : ∀ᶠ z : P × N in 𝓝 q, z.2 ∉ e '' C :=
      (hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
      (show q.2 ∉ e '' C from fun h => hqt (hKt h))
    apply contMDiffWithinAt_const.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with z hz hzK
      change compactTransport e f z.1 z.2 = 0
      exact image_eq_zero_of_notMem_tsupport (fun h => hzK
        (tsupport_compactTransport_subset e f hC hCs hfs z.1 hz.1 h))
    · exact (indicator_of_notMem hqt (fun y => f q.1 (e.symm y)))

end RicciFlow.Geometry.Manifold
