/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Isoperimetry.FiniteUnion
import RicciFlow.Geometry.Manifold.RegularSuperlevelComponents

/-! # Connected-domain isoperimetry applies to regular compact superlevels -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open RicciFlow.Analysis.Integration.Measure
open RicciFlow.Geometry.Manifold RicciFlow.Geometry.Comparison.Isoperimetry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Comparison.Isoperimetry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The connected smooth test hypothesis yields the same inequality for every
regular positive superlevel of the actual compactly supported smooth function.
Disconnected and empty superlevels are included. -/
theorem isoperimetric_superlevel_of_connected_tests
    (g : SmoothRiemannianMetric I M) (k : ℝ≥0∞) {U : Set M}
    (hiso : ∀ Ω : Set M, IsOpen Ω → IsPreconnected Ω → HasRegularBoundary I ∞ Ω →
      IsCompact (closure Ω) → closure Ω ⊆ U →
      k * (Integral.Measure.riemannianVolumeMeasure I M g Ω) ^ (Module.finrank ℝ E - 1) ≤
        boundaryArea g Ω ^ Module.finrank ℝ E) (hn : 2 ≤ Module.finrank ℝ E)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ x, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    k * (Integral.Measure.riemannianVolumeMeasure I M g {x | r < f x}) ^
      (Module.finrank ℝ E - 1) ≤ boundaryArea g {x | r < f x} ^ Module.finrank ℝ E := by
  classical
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let W := {x | r < f x}
  have hW : IsOpen W := isOpen_lt continuous_const hf.continuous
  have hfin := finite_components_strict_superlevel hf hc hr hreg
  let s := hfin.toFinset
  have hmem (C : Set M) : C ∈ s ↔ ∃ p ∈ W, connectedComponentIn W p = C :=
    hfin.mem_toFinset
  have hcover : (⋃ C ∈ s, C) = W := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
      obtain ⟨p, _, rfl⟩ := (hmem C).mp hC
      exact connectedComponentIn_subset W p hxC
    · intro x hx
      exact mem_iUnion₂.mpr ⟨connectedComponentIn W x,
        (hmem _).mpr ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  have ho (C : Set M) (hC : C ∈ s) : IsOpen C := by
    obtain ⟨p, _, rfl⟩ := (hmem C).mp hC
    exact hW.connectedComponentIn
  have hd : (s : Set (Set M)).PairwiseDisjoint (fun C => closure C) := by
    intro C hC D hD hne
    obtain ⟨p, _, rfl⟩ := (hmem C).mp hC
    obtain ⟨q, _, rfl⟩ := (hmem D).mp hD
    exact disjoint_closure_components_strict_superlevel hf hreg hne
  have hi (C : Set M) (hC : C ∈ s) :
      k * (Integral.Measure.riemannianVolumeMeasure I M g C) ^ (Module.finrank ℝ E - 1) ≤
        boundaryArea g C ^ Module.finrank ℝ E := by
    obtain ⟨p, _, rfl⟩ := (hmem C).mp hC
    have hsub := closure_mono (connectedComponentIn_subset W p)
    obtain ⟨hcompact, hsupport⟩ := isCompact_closure_strict_superlevel hc hr
    exact hiso _ hW.connectedComponentIn isPreconnected_connectedComponentIn
      (hasRegularBoundary_component_strict_superlevel hf hreg p)
      (hcompact.of_isClosed_subset isClosed_closure hsub) (hsub.trans (hsupport.trans hU))
  have h := isoperimetric_biUnion_finset s id g k hn ho hd hi
  simpa only [id_eq, hcover] using h

/-- The connected smooth source test class is a specialization of the arbitrary
constant theorem, using the actual Euclidean deficit constant. -/
theorem SmoothTestIsoperimetryOn.isoperimetricInequality_superlevel
    {g : SmoothRiemannianMetric I M} {δ : ℝ} {U : Set M}
    (hiso : SmoothTestIsoperimetryOn g δ U) (hn : 2 ≤ Module.finrank ℝ E)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ x, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    IsoperimetricInequality g δ {x | r < f x} :=
  isoperimetric_superlevel_of_connected_tests g
    (ENNReal.ofReal (1 - δ) * euclideanConstant (Module.finrank ℝ E))
    hiso hn hf hc hU hr hreg

/-- In particular, the exact source C1 hypothesis supplies the regular-superlevel
test inequality without any approximation of nonsmooth domains. -/
theorem AlmostEuclideanOn.isoperimetricInequality_superlevel
    {g : SmoothRiemannianMetric I M} {δ : ℝ} {U : Set M}
    (hiso : AlmostEuclideanOn g δ U) (hn : 2 ≤ Module.finrank ℝ E)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    (hU : tsupport f ⊆ U) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ x, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    IsoperimetricInequality g δ {x | r < f x} :=
  hiso.smoothTestIsoperimetryOn.isoperimetricInequality_superlevel hn hf hc hU hr hreg

end RicciFlow.Geometry.Comparison.Isoperimetry
