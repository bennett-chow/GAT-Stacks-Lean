/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectorySupportedFlux

/-! # Compact product support in the actual entropy transport

In Bamler III v2 `eq_fsetaefs`, the singular cutoff and the truncated entropy
density need not individually have compact regular-locus support. The product
does. The earlier density-supported helper has a stronger sufficient
hypothesis; this module uses precisely the weaker product condition needed
for the manuscript application.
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

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Outside the product support, a continuous nonzero weight forces the cutoff
locally to vanish, so the actual weighted cutoff gradient vanishes too. -/
theorem splittingTrajectory_weighted_gradient_support
    (g : SmoothRiemannianMetric I M) (y v χ : M → ℝ) (hv : Continuous v) :
    tsupport (fun x => v x * g.inner x (gradientFun g χ x) (gradientFun g y x)) ⊆
      tsupport (fun x => v x * χ x) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  by_cases hz : v x = 0
  · exact hx (by simp only [hz,zero_mul])
  · have he := notMem_tsupport_iff_eventuallyEq.mp hn
    have hχzero : χ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [he,hv.continuousAt.eventually_ne hz] with z hp hvz
      exact (mul_eq_zero.mp hp).resolve_left hvz
    have hgrad := (laplacian_gradient_eq_zero_of_eventuallyEq_const
      (LeviCivita g) g hχzero).2
    exact hx (by dsimp only; rw [hgrad]; simp)

/-- The exact pairing derivative needs compact support only of χ·u, the
actual product appearing in the cutoff entropy integral. -/
theorem splittingTrajectory_product_supported_pairing_hasDerivAt
    (g : SmoothRiemannianMetric I M) (y : M → ℝ)
    (hy : ContMDiff I 𝓘(ℝ, ℝ) ∞ y)
    (hharm : ∀ x, laplacian (LeviCivita g) g y x = 0)
    (J : Set ℝ) (hJ : IsOpen J) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (J ×ˢ univ))
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ r ∈ J, Function.support (fun x => χ x * u r x) ⊆ K)
    {s : ℝ} (hs : s ∈ J)
    (htransport : ∀ x, deriv (fun r => u r x) s =
      -g.inner x (gradientFun g (u s) x) (gradientFun g y x)) :
    HasDerivAt (fun r => ∫ x, χ x * u r x ∂riemannianVolumeMeasure I M g)
      (∫ x, u s x * g.inner x (gradientFun g χ x) (gradientFun g y x)
        ∂riemannianVolumeMeasure I M g) s := by
  obtain ⟨η,hη,hηc,hflat⟩ := splittingTrajectory_exists_compact_anchor (I := I) hK
  have hone (x : M) (hx : x ∈ K) : η x = 1 := (hflat x hx).self_of_nhds
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) := by
    intro x
    exact (hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hs,mem_univ x⟩)).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hp (r : ℝ) (hr : r ∈ J) :
      (∫ x, (η x * χ x) * u r x ∂riemannianVolumeMeasure I M g) =
        ∫ x, χ x * u r x ∂riemannianVolumeMeasure I M g := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      dsimp only
      by_cases hz : χ x * u r x = 0
      · simp only [mul_assoc,hz,mul_zero]
      · rw [hone x (hsupp r hr hz),one_mul]
  have hprod : tsupport (fun x => u s x * χ x) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    exact hsupp s hs (by simpa only [mul_comm] using hx)
  have hflux := (splittingTrajectory_weighted_gradient_support g y (u s) χ
    hus.continuous).trans hprod
  have hzero (x : M) (hx : x ∉ K) :
      u s x * g.inner x (gradientFun g χ x) (gradientFun g y x) = 0 := by
    by_contra hn
    exact hx (hflux (subset_closure hn))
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
      rw [gradientFun_mul g (hη.mdifferentiable (by simp) x)
        (hχ.mdifferentiable (by simp) x)]
      by_cases hx : x ∈ K
      · have hgrad := (laplacian_gradient_eq_zero_of_eventuallyEq_const
          (LeviCivita g) g (hflat x hx)).2
        simp only [hone x hx,hgrad,one_smul,smul_zero,add_zero]
      · have hz : χ x * u s x = 0 := by
          by_contra hn
          exact hx (hsupp s hs hn)
        simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
        calc
          _ = η x * (u s x * g.inner x (gradientFun g χ x) (gradientFun g y x)) +
              (χ x * u s x) * g.inner x (gradientFun g η x) (gradientFun g y x) := by ring
          _ = _ := by rw [hzero x hx,hz]; simp
  apply (hd.congr_deriv hf).congr_of_eventuallyEq
  filter_upwards [hJ.mem_nhds hs] with r hr
  exact (hp r hr).symm

end RicciFlow.VolumeDichotomy.Closing
