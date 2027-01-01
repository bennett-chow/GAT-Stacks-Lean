/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryCompactFlux
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Anchoring the compact truncated density

Bamler III v2, `eq_fsetaefs`, uses compact support of the truncated density,
while the singular-set cutoff itself need not have compact support.
A smooth anchor removes this distinction without assuming a complete slice.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- A genuine smooth compact anchor equals one on a neighborhood of a compact set. -/
theorem splittingTrajectory_exists_compact_anchor {K : Set M} (hK : IsCompact K) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ η ∧ HasCompactSupport η ∧
      ∀ x ∈ K, η =ᶠ[𝓝 x] fun _ => 1 := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨U,hU,hKU,hUc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨η,hη,hzero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := ⊤) I hK.isClosed (hKU.trans hU.subset_interior_closure)
  refine ⟨η,η.contMDiff,?_,fun x hx => hη.filter_mono (nhds_le_nhdsSet hx)⟩
  apply HasCompactSupport.of_support_subset_isCompact hUc
  intro x hx
  by_contra hn
  exact hx (hzero x hn)

/-- The actual compact-density pairing needs no compact-support assumption on χ.
The supplied common compact support is for the density on the open parameter band. -/
theorem splittingTrajectory_supported_pairing_hasDerivAt
    (g : SmoothRiemannianMetric I M) (y : M → ℝ)
    (hy : ContMDiff I 𝓘(ℝ, ℝ) ∞ y)
    (hharm : ∀ x, laplacian (LeviCivita g) g y x = 0)
    (J : Set ℝ) (hJ : IsOpen J) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ))
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    {K : Set M} (hK : IsCompact K) (hsupp : ∀ r ∈ J, Function.support (u r) ⊆ K)
    {s : ℝ} (hs : s ∈ J)
    (htransport : ∀ x, deriv (fun r => u r x) s =
      -g.inner x (gradientFun g (u s) x) (gradientFun g y x)) :
    HasDerivAt (fun r => ∫ x, χ x * u r x ∂riemannianVolumeMeasure I M g)
      (∫ x, u s x * g.inner x (gradientFun g χ x) (gradientFun g y x)
        ∂riemannianVolumeMeasure I M g) s := by
  obtain ⟨η,hη,hηc,hflat⟩ := splittingTrajectory_exists_compact_anchor (I := I) hK
  have hηone (x : M) (hx : x ∈ K) : η x = 1 := (hflat x hx).self_of_nhds
  have hp (r : ℝ) (hr : r ∈ J) :
      (∫ x, (η x * χ x) * u r x ∂riemannianVolumeMeasure I M g) =
        ∫ x, χ x * u r x ∂riemannianVolumeMeasure I M g := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      by_cases hz : u r x = 0
      · simp only [hz,mul_zero]
      · rw [hηone x (hsupp r hr hz),one_mul]
  have hd := splittingTrajectory_compact_pairing_hasDerivAt g y hy hharm J hJ u hu
    (fun x => η x * χ x) (hη.mul hχ) hηc.mul_right hs htransport
  have hf : (∫ x, u s x * g.inner x
      (gradientFun g (fun z => η z * χ z) x) (gradientFun g y x)
        ∂riemannianVolumeMeasure I M g) =
      ∫ x, u s x * g.inner x (gradientFun g χ x) (gradientFun g y x)
        ∂riemannianVolumeMeasure I M g := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      by_cases hz : u s x = 0
      · simp only [hz,zero_mul]
      · have hx := hsupp s hs hz
        have hgrad := (laplacian_gradient_eq_zero_of_eventuallyEq_const
          (LeviCivita g) g (hflat x hx)).2
        rw [gradientFun_mul g (hη.mdifferentiable (by simp) x)
          (hχ.mdifferentiable (by simp) x),hgrad,hηone x hx]
        simp
  apply (hd.congr_deriv hf).congr_of_eventuallyEq
  filter_upwards [hJ.mem_nhds hs] with r hr
  exact (hp r hr).symm

end RicciFlow.VolumeDichotomy.Closing
