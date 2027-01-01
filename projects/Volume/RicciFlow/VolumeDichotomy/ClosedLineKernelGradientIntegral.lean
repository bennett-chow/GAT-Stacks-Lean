/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineKernelDirectionalIdentity
import RicciFlow.Analysis.Integration.CompactSupportManifoldDerivatives

/-! # Differentiating the heat kernel against a compact test on the earlier chart -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {d k : ℕ} {M A : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  [IsManifold (𝓡 k) ∞ A] [T2Space A] [SecondCountableTopology A]
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩

/-- At a prescribed later pole, differentiating the kernel integral is the
same as integrating the directional derivative of the kernel. The sample
manifold may be noncompact and the signed test need only be continuous. -/
theorem closedLine_kernel_derivative_integral
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ] (K : M × A → ℝ)
    (hK : ContMDiff ((𝓡 d).prod (𝓡 k)) 𝓘(ℝ) ∞ K) (ψ : A → ℝ) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (p : M) (v : TangentSpace (𝓡 d) p) :
    mvfderiv (𝓡 d) (fun z => ∫ y, ψ y * K (z,y) ∂μ) p v =
      ∫ y, ψ y * mvfderiv (𝓡 d) (fun z => K (z,y)) p v ∂μ := by
  let V := EuclideanSpace ℝ (Fin d)
  let c := extChartAt (𝓡 d) p
  let f (z : V × A) := K (c.symm z.1,z.2)
  have hU : IsOpen c.target := isOpen_extChartAt_target p
  have hf : ContMDiffOn ((𝓘(ℝ, V)).prod (𝓡 k)) 𝓘(ℝ) ∞ f (c.target ×ˢ univ) :=
    hK.comp_contMDiffOn (((contMDiffOn_extChartAt_symm p).comp contMDiffOn_fst
      (fun _ hz => hz.1)).prodMk contMDiffOn_snd)
  have hc' : c p ∈ c.target := mem_extChartAt_target p
  have hd := hasFDerivAt_integral_smul_compact_support hU μ f hf ψ hψ hc hc'
  have hDf : Continuous (fun y : A => fderiv ℝ (fun w => f (w,y)) (c p)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hj := (hf.contMDiffAt ((hU.prod isOpen_univ).mem_nhds
      (show (c p,y) ∈ c.target ×ˢ (univ : Set A) from ⟨hc', mem_univ _⟩))).fderiv_fst
      (m := 0) (by simp)
    exact hj.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hint : Integrable (fun y : A => ψ y • fderiv ℝ (fun w => f (w,y)) (c p)) μ :=
    (hψ.smul hDf).integrable_of_hasCompactSupport hc.smul_right
  have hchart (u : M → ℝ) (hu : MDifferentiableAt (𝓡 d) 𝓘(ℝ) u p) :
      mvfderiv (𝓡 d) u p v = fderiv ℝ (fun z => u (c.symm z)) (c p)
        (tangentSpaceModelContinuousLinearEquiv (I := 𝓡 d) p v) := by
    rw [mvfderiv_apply_eq_fderivWithin_writtenInExtChartAt hu,
      (𝓡 d).range_eq_univ, fderivWithin_univ]
    rfl
  have hw := ContMDiff.integral_smul_compact_support μ K hK ψ hψ hc
  change mvfderiv (𝓡 d) (fun z => ∫ y, ψ y • K (z,y) ∂μ) p v = _
  rw [hchart _ (hw.mdifferentiable (by simp) p)]
  change fderiv ℝ (fun z => ∫ y, ψ y • f (z,y) ∂μ) (c p) _ = _
  rw [hd.fderiv, ContinuousLinearMap.integral_apply hint]
  apply integral_congr_ae
  filter_upwards with y
  rw [hchart (fun z => K (z,y))
    ((hK.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) p)]
  rfl

end RicciFlow.VolumeDichotomy
