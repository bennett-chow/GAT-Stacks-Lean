/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplitting
import RicciFlow.Analysis.Heat.Evolving.KernelLocalIsometry
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback
import DifferentialGeometry.Geometry.Operator.Gradient.PullbackAt

/-! # Actual strong splitting coordinates on a metric local pullback

Spatial heat and gradient naturality, together with the probability transport
proved from the two supplied kernels, preserve the complete strong-map test.
The tolerance, physical band, radius and zero means are unchanged.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Pulling back the actual caloric coordinates preserves all four strong-map
fields with the SAME tolerance. The two full supplied kernel contracts are
explicit; no density law or integral-transport premise is assumed. -/
theorem IsStrongSplittingMap.localPullback
    {g : ℝ → SmoothRiemannianMetric I M} (π : N → M)
    (hπ : IsLocalDiffeomorph I I ∞ π)
    {K : KernelFunction M} {KLift : KernelFunction N} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (hLift : IsEvolvingHeatKernel (fun t => localPullMetric (g t) π hπ) a b KLift)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    {k : ℕ} {y : Fin k → ℝ → M → ℝ} {q : N}
    (hy : IsStrongSplittingMap g K T ε r (π q) y) :
    IsStrongSplittingMap (fun t => localPullMetric (g t) π hπ) KLift T ε r q
      (fun i t => y i t ∘ π) := by
  have hspacetime : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ℝ × N => (z.1, π z.2)) :=
    contMDiff_fst.prodMk (hπ.contMDiff.comp contMDiff_snd)
  have hsmooth (i : Fin k) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (fun t => y i t ∘ π))
        (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ) :=
    (hy.smooth i).comp
      hspacetime.contMDiffOn (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hmap (t : ℝ) (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :=
    hK.map_conjugateKernelMeasure_of_local_isometry hLift (has.trans ht.1)
      (ht.2.trans_lt (splitting_time_order (T := T) hε.1 hε.2 hr).2) hTb
      hπ.contMDiff (hπ.isLocalDiffeomorphOn univ)
      (fun s _ => localPullMetric_inner (g s) π hπ) q
  have hinner (i j : Fin k) (t : ℝ)
      (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (x : N) :
      (localPullMetric (g t) π hπ).inner x
          (gradientFun (localPullMetric (g t) π hπ) (y i t ∘ π) x)
          (gradientFun (localPullMetric (g t) π hπ) (y j t ∘ π) x) =
        (g t).inner (π x) (gradientFun (g t) (y i t) (π x))
          (gradientFun (g t) (y j t) (π x)) := by
    have hsurj : Function.Surjective (mfderiv I I π x) :=
      (hπ.mfderivToContinuousLinearEquiv (by simp) x).surjective
    have hd (i : Fin k) := mfderiv_gradientFun_comp_of_pullback_inner
      (localPullMetric (g t) π hπ) (g t) ((hπ x).mdifferentiableAt (by simp))
      (localPullMetric_inner (g t) π hπ x) hsurj
      ((splitting_component_contMDiff (hy.smooth i) ht).mdifferentiable (by simp) (π x))
    rw [localPullMetric_inner, hd i, hd j]
  refine ⟨hsmooth, ?_, ?_, ?_⟩
  · intro i t ht x
    have he := laplacian_localPull_of_contMDiffOn (g t) π hπ isOpen_univ
      (splitting_component_contMDiff (hy.smooth i) ht).contMDiffOn x (mem_univ _)
    change HasDerivWithinAt (fun s => y i s (π x))
      (laplacian (LeviCivita (localPullMetric (g t) π hπ))
        (localPullMetric (g t) π hπ) (y i t ∘ π) x)
      (Icc (splittingStart T ε r) (splittingEnd T ε r)) t
    rw [he]
    exact hy.heat i t ht (π x)
  · intro i j
    have heq : splittingGramError (fun t => localPullMetric (g t) π hπ) KLift T ε r q
        (fun i t => y i t ∘ π) i j = splittingGramError g K T ε r (π q) y i j := by
      unfold splittingGramError
      congr 1
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      have hc : Continuous (fun x => (g t).inner x
          (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x)) :=
        TangentBundle.continuous_g_inner_of_smooth_sections (g t)
          (gradG (g t) ⟨y i t, splitting_component_contMDiff (hy.smooth i) ht⟩)
          (gradG (g t) ⟨y j t, splitting_component_contMDiff (hy.smooth j) ht⟩)
      calc
        _ = ∫⁻ x, ENNReal.ofReal |(g t).inner (π x)
            (gradientFun (g t) (y i t) (π x)) (gradientFun (g t) (y j t) (π x)) -
            (if i = j then 1 else 0)| ∂_ := by
          apply lintegral_congr
          intro x
          rw [hinner i j t ht x]
        _ = _ := by
          dsimp only
          rw [← hmap t ht]
          exact (lintegral_map
            (ENNReal.continuous_ofReal.comp ((hc.sub continuous_const).abs)).measurable
            hπ.contMDiff.continuous.measurable).symm
    rw [heq]
    exact hy.gram i j
  · intro i t ht
    change (∫ x, y i t (π x) ∂_) = 0
    rw [← integral_map hπ.contMDiff.continuous.measurable.aemeasurable
      (splitting_component_contMDiff (hy.smooth i) ht).continuous.aestronglyMeasurable,
      hmap t ht]
    exact hy.mean i t ht

/-- Strong splitting in every signed dimension lifts to the actual metric
pullback with no increase of tolerance or change of scale. -/
theorem IsStronglySplit.localPullback
    {g : ℝ → SmoothRiemannianMetric I M} (π : N → M)
    (hπ : IsLocalDiffeomorph I I ∞ π)
    {K : KernelFunction M} {KLift : KernelFunction N} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (hLift : IsEvolvingHeatKernel (fun t => localPullMetric (g t) π hπ) a b KLift)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) {q : N} {k : ℤ}
    (h : IsStronglySplit g K T ε r (π q) k) :
    IsStronglySplit (fun t => localPullMetric (g t) π hπ) KLift T ε r q k := by
  obtain ⟨y, hy⟩ := h
  exact ⟨_, IsStrongSplittingMap.localPullback π hπ hK hLift has hTb hε hr hy⟩

end RicciFlow.Bamler.Structure
