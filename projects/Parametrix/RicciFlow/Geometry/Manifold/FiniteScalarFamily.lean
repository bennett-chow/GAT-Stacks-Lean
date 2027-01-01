/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarModelCurve
import RicciFlow.Analysis.Manifold.ChartJetParameter

/-!
# Families of actual original finite scalar functions

Finite regularity of each actual slice suffices to bundle a parameter
family. Its observations agree with the corresponding actual chart family.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
namespace FiniteCovariantComponents
variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- Bundle actual finite slices, with zero values outside the parameter domain. -/
def intrinsicScalarFamily {P : Type*} (g : SmoothRiemannianMetric I M)
    (m : ℕ) (T : Set P) (f : P → M → ℝ)
    (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p)) (p : P) : IntrinsicScalarSpace g m := by
  classical
  exact (⟨fun x => if p ∈ T then f p x else 0, by
    by_cases hp : p ∈ T
    · simpa only [hp, ite_true] using hf p hp
    · simpa only [hp, ite_false] using
        (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) m (fun _ : M => (0 : ℝ)))⟩ : C^m⟮I, M; ℝ⟯)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Inside the domain the bundled function is the actual original slice. -/
theorem intrinsicScalarFamily_apply {P : Type*} (g : SmoothRiemannianMetric I M)
    (m : ℕ) (T : Set P) (f : P → M → ℝ)
    (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p)) {p : P} (hp : p ∈ T) (x : M) :
    intrinsicScalarFamily g m T f hf p x = f p x := by
  classical
  change (if p ∈ T then f p x else 0) = f p x
  exact ite_eq_left hp

/-- The original intrinsic slice family has exactly the same actual
observations as the corresponding family in the changed model. -/
theorem modelObservation_intrinsicScalarFamily {P : Type*}
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) (m : ℕ) {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier)
    (T : Set P) (f : P → M → ℝ) (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p)) (p : P) :
    modelObservationCLM g e m K hc (intrinsicScalarFamily g m T f hf p) =
      finiteChartJetFamily K m T f (fun p hp => scalarContMDiff_modelChange e m (hf p hp)) p := by
  classical
  by_cases hp : p ∈ T
  · rw [modelObservationCLM_apply, finiteChartJetFamily_eq K m T f _ hp
      (scalarContMDiff_modelChange e m (hf p hp))]
    apply finiteChartJetObservation_congr
    exact funext (intrinsicScalarFamily_apply g m T f hf hp)
  · have hz : intrinsicScalarFamily g m T f hf p = 0 := by
      apply DFunLike.ext
      intro x
      change (if p ∈ T then f p x else 0) = 0
      exact ite_eq_right hp
    rw [hz, map_zero]
    simp only [finiteChartJetFamily, dite_eq_right hp]

/-- Equal actual slices on the parameter domain give identical observations,
including the common zero extension outside that domain. -/
theorem modelObservation_intrinsicScalarFamily_congr {P : Type*}
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) (m : ℕ) {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier)
    (T : Set P) (f h : P → M → ℝ)
    (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hh : ∀ p ∈ T, ContMDiff (I.transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) m (h p))
    (he : ∀ p ∈ T, f p = h p) (p : P) :
    modelObservationCLM g e m K hc (intrinsicScalarFamily g m T f hf p) =
      finiteChartJetFamily K m T h hh p := by
  classical
  rw [modelObservation_intrinsicScalarFamily]
  by_cases hp : p ∈ T
  · rw [finiteChartJetFamily_eq K m T f _ hp
      (scalarContMDiff_modelChange e m (hf p hp)), finiteChartJetFamily_eq K m T h hh hp
      (hh p hp)]
    apply finiteChartJetObservation_congr
    exact he p hp
  · simp only [finiteChartJetFamily, dite_eq_right hp]

/-- Continuous actual observed slices are continuous in the original
intrinsic Cm norm, for arbitrary topological parameter spaces. -/
theorem continuousOn_intrinsicScalarFamily {P : Type*} [TopologicalSpace P]
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) (m : ℕ) {ι : Type*} [Finite ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier)
    (T : Set P) (f : P → M → ℝ) (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hcont : ContinuousOn (finiteChartJetFamily K m T f
      (fun p hp => scalarContMDiff_modelChange e m (hf p hp))) T) :
    ContinuousOn (intrinsicScalarFamily g m T f hf) T := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have he := (modelObservationCLM_isUniformEmbedding g e m K hc).isEmbedding.isInducing
  apply he.continuousOn_iff.mpr
  apply hcont.congr
  intro p _
  exact modelObservation_intrinsicScalarFamily g e m K hc T f hf p

end FiniteCovariantComponents
