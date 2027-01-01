/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineKernelProfileCutoffVariation
import DifferentialGeometry.Topology.Manifold.CompactCutoff

/-! # Extending the compact heat test to the support in Bamler III

In `eq_fsetaefs` only the product of the spatial cutoff and the truncated
density needs a common compact support near the pole parameter. The
variation formula for compact tests then gives the original cutoff flux.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff Manifold
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact bound on the product near the parameter suffices to remove
the compact support hypothesis on the cutoff in the first variation. -/
theorem closedLine_product_supported_cutoff_variation
    (g : SmoothRiemannianMetric (𝓡 d) M) (u : M → ℝ) (w : ℝ → M → ℝ) (a : ℝ)
    (hw : Continuous (w a)) (χ : M → ℝ) (hχ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ χ)
    {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ᶠ q in 𝓝 a, Function.support (fun x => χ x * w q x) ⊆ K)
    (hcompact : ∀ ψ : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      HasDerivAt (fun q => ∫ x, ψ x * w q x ∂riemannianVolumeMeasure (𝓡 d) M g)
        (∫ x in tsupport ψ, w a x * g.inner x (gradientFun g u x) (gradientFun g ψ x)
          ∂riemannianVolumeMeasure (𝓡 d) M g) a) :
    let μ := riemannianVolumeMeasure (𝓡 d) M g
    HasDerivAt (fun q => ∫ x, χ x * w q x ∂μ)
      (∫ x, w a x * g.inner x (gradientFun g u x) (gradientFun g χ x) ∂μ) a := by
  classical
  intro μ
  obtain ⟨β, hβ, hβc, _, _, near⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := 𝓡 d) hK isOpen_univ
      (subset_univ K)
  have flat {x : M} (hx : x ∈ K) : β =ᶠ[𝓝 x] fun _ => 1 := near.filter_mono (nhds_le_nhdsSet hx)
  let ψ := fun x => β x * χ x
  have hψ := hcompact ψ (hβ.mul hχ) hβc.mul_right
  have zero {q : ℝ} (hq : Function.support (fun x => χ x * w q x) ⊆ K)
      {x : M} (hx : x ∉ K) : χ x * w q x = 0 := by
    by_contra hn
    exact hx (hq hn)
  have cutoffFlat {x : M} (hx : x ∉ K) (hn : w a x ≠ 0) : χ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx, hw.continuousAt.eventually_ne hn]
      with y hy he
    exact (mul_eq_zero.mp (zero hsupp.self_of_nhds hy)).resolve_right he
  let flux (f : M → ℝ) (x : M) := w a x * g.inner x (gradientFun g u x) (gradientFun g f x)
  have signedFlux (x : M) : flux ψ x = flux χ x := by
    by_cases hx : x ∈ K
    · have hβgrad := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g (flat hx)).2
      simp only [flux, ψ, gradientFun_mul g (hβ.mdifferentiable (by simp) x)
        (hχ.mdifferentiable (by simp) x), (flat hx).self_of_nhds, hβgrad, one_smul,
        smul_zero, add_zero]
    · by_cases hn : w a x = 0
      · simp only [flux, hn, zero_mul]
      · have hc := cutoffFlat hx hn
        have hp : ψ =ᶠ[𝓝 x] fun _ => 0 := hc.mono fun y hy => by simp only [ψ, hy, mul_zero]
        dsimp only [flux]
        rw [(laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g hp).2,
          (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g hc).2]
  have fluxEq : (∫ x in tsupport ψ, flux ψ x ∂μ) = ∫ x, flux χ x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hz := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
        (notMem_tsupport_iff_eventuallyEq.mp hx)).2
      simp only [flux, hz, map_zero, mul_zero])]
    exact integral_congr_ae (ae_of_all _ signedFlux)
  apply (hψ.congr_deriv fluxEq).congr_of_eventuallyEq
  filter_upwards [hsupp] with q hq
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K
  · simp only [ψ, (flat hx).self_of_nhds, one_mul]
  · simp only [ψ, mul_assoc, zero hq hx, mul_zero]

end RicciFlow.VolumeDichotomy
