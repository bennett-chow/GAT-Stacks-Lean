/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarModelObservation
import RicciFlow.Analysis.Manifold.ChartJetTimeDerivative

/-!
# Actual finite scalar curves in the original intrinsic norm

Jointly regular functions in a changed model yield curves of original
finite scalar functions. Actual observations preserve and reflect their
time derivatives, including derivatives within closed intervals.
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

/-- Genuine derivatives in the original intrinsic Cm norm are equivalent
to the already available finite chart observation derivatives. -/
theorem hasDerivAt_modelObservation_iff (g : SmoothRiemannianMetric I M)
    (e : E ≃L[ℝ] F) (m : ℕ) {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier)
    (U : ℝ → IntrinsicScalarSpace g m) (U' : IntrinsicScalarSpace g m) (t : ℝ) :
    HasDerivAt U U' t ↔
      HasDerivAt (fun s => modelObservationCLM g e m K hc (U s))
        (modelObservationCLM g e m K hc U') t := by
  let L := modelObservationCLM g e m K hc
  have he := (modelObservationCLM_isUniformEmbedding g e m K hc).isEmbedding
  constructor
  · intro h
    exact L.hasFDerivAt.comp_hasDerivAt t h
  · intro h
    have hcont : ContinuousAt U t := he.isInducing.continuousAt_iff.mpr h.continuousAt
    have hh : HasFDerivAt (L ∘ U) (L.comp (ContinuousLinearMap.toSpanSingleton ℝ U')) t := by
      rw [ContinuousLinearMap.comp_toSpanSingleton]
      exact h.hasFDerivAt
    exact HasFDerivAt.of_comp_of_isEmbedding hcont L.hasFDerivAt he hh Filter.EventuallyEq.rfl

/-- The same derivative transfer includes boundary points of a closed time
interval, retaining the genuine derivative within that interval. -/
theorem hasDerivWithinAt_modelObservation_iff (g : SmoothRiemannianMetric I M)
    (e : E ≃L[ℝ] F) (m : ℕ) {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier)
    (U : ℝ → IntrinsicScalarSpace g m) (U' : IntrinsicScalarSpace g m)
    {S : Set ℝ} {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt U U' S t ↔
      HasDerivWithinAt (fun s => modelObservationCLM g e m K hc (U s))
        (modelObservationCLM g e m K hc U') S t := by
  let L := modelObservationCLM g e m K hc
  have he := (modelObservationCLM_isUniformEmbedding g e m K hc).isEmbedding
  constructor
  · intro h
    exact L.hasFDerivAt.comp_hasDerivWithinAt t h
  · intro h
    have hcont : ContinuousWithinAt U S t :=
      he.isInducing.continuousWithinAt_iff.mpr h.continuousWithinAt
    have hh : HasFDerivWithinAt (L ∘ U)
        (L.comp (ContinuousLinearMap.toSpanSingleton ℝ U')) S t := by
      rw [ContinuousLinearMap.comp_toSpanSingleton]
      exact h.hasFDerivWithinAt
    exact HasFDerivWithinAt.of_comp_of_isEmbedding (t := univ)
      (by simpa only [nhdsWithin_univ] using hcont.tendsto)
      L.hasFDerivWithinAt he hh Filter.EventuallyEq.rfl ht

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- A joint finite family in the changed model gives an actual original
Cm function at every time in its stated domain. -/
theorem original_time_slice_contMDiff (e : E ≃L[ℝ] F) (m : ℕ)
    {T : Set ℝ} {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)) 𝓘(ℝ, ℝ) m
      (Function.uncurry f) (T ×ˢ univ)) {t : ℝ} (ht : t ∈ T) :
    ContMDiff I 𝓘(ℝ, ℝ) m (f t) := by
  have hs : ContMDiff (I.transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) m (f t) := by
    rw [← contMDiffOn_univ]
    exact hf.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ => ⟨ht, mem_univ _⟩)
  exact (contMDiff_iff_of_identity_diffeomorph (e.toTransContinuousLinearEquiv I M)
    (fun _ => rfl) (by simp)).mpr hs

/-- A curve of actual original Cm functions, totalized by zero outside its
stated time domain. This is not an arbitrary family of compatible jets. -/
def originalScalarModelCurve (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (m : ℕ) (T : Set ℝ) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)) 𝓘(ℝ, ℝ) m
      (Function.uncurry f) (T ×ˢ univ)) (t : ℝ) : IntrinsicScalarSpace g m := by
  classical
  exact (⟨fun x => if t ∈ T then f t x else 0, by
    by_cases ht : t ∈ T
    · simpa only [ht, ite_true] using original_time_slice_contMDiff e m hf ht
    · simpa only [ht, ite_false] using
        (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) m (fun _ : M => (0 : ℝ)))⟩ : C^m⟮I, M; ℝ⟯)

/-- The actual original scalar curve has exactly the existing finite
observation curve, including its zero value off the domain. -/
theorem modelObservation_originalScalarModelCurve
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (m : ℕ) {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier)
    (T : Set ℝ) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)) 𝓘(ℝ, ℝ) m
      (Function.uncurry f) (T ×ˢ univ)) (t : ℝ) :
    modelObservationCLM g e m K hc (originalScalarModelCurve g e m T f hf t) =
      finiteChartJetCurve K m T f hf t := by
  classical
  by_cases ht : t ∈ T
  · rw [modelObservationCLM_apply, finiteChartJetCurve_eq K m T f hf ht
      (scalarContMDiff_modelChange e m (original_time_slice_contMDiff e m hf ht))]
    apply finiteChartJetObservation_congr
    funext x
    change (if t ∈ T then f t x else 0) = f t x
    exact ite_eq_left ht
  · have hz : originalScalarModelCurve g e m T f hf t = 0 := by
      apply DFunLike.ext
      intro x
      change (if t ∈ T then f t x else 0) = 0
      exact ite_eq_right ht
    rw [hz, map_zero]
    simp only [finiteChartJetCurve, dite_eq_right ht]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless]
    [T2Space M] [CompactSpace M] in
/-- On its stated domain the curve evaluates to the actual original family. -/
theorem originalScalarModelCurve_apply (g : SmoothRiemannianMetric I M)
    (e : E ≃L[ℝ] F) (m : ℕ) (T : Set ℝ) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)) 𝓘(ℝ, ℝ) m
      (Function.uncurry f) (T ×ˢ univ)) {t : ℝ} (ht : t ∈ T) (x : M) :
    originalScalarModelCurve g e m T f hf t x = f t x := by
  classical
  change (if t ∈ T then f t x else 0) = f t x
  exact ite_eq_left ht

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompactSpace M] in
/-- Equal actual finite functions have equal intrinsic norms, independently
of the supplied finite regularity witnesses. -/
theorem finiteCovariantNorm_congr (g : SmoothRiemannianMetric I M) (m : ℕ)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (hh : ContMDiff I 𝓘(ℝ, ℝ) m h)
    (he : f = h) : finiteCovariantNorm g m f hf = finiteCovariantNorm g m h hh := by
  subst h
  rfl

/-- Fixed constants compare the norms of actual original functions and
of their observations in the changed model in both directions. -/
theorem exists_modelObservation_norm_bounds
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) (m : ℕ) {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore (I.transContinuousLinearEquiv e) M)
    (hc : ∀ x : M, ∃ i, x ∈
      (extChartAt (I.transContinuousLinearEquiv e) (K i).center).symm '' (K i).carrier) :
    ∃ C > 0, ∀ f : IntrinsicScalarSpace g m,
      ‖f‖ ≤ C * ‖modelObservationCLM g e m K hc f‖ ∧
      ‖modelObservationCLM g e m K hc f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, h⟩ := exists_intrinsicNorm_modelObservation_equivalence g e K hc m
  exact ⟨C, hC, fun f => h f (IntrinsicScalarSpace.contMDiff g m f)
    (scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff g m f))⟩

end FiniteCovariantComponents
