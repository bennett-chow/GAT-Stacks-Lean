/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineKernelGradientIntegral
import DifferentialGeometry.Bundle.PartialMfderiv.Regularity

/-! # The later drift Laplacian under a compact signed kernel integral -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {d k : ℕ} {M A : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M]
  [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  [IsManifold (𝓡 k) ∞ A] [T2Space A] [SecondCountableTopology A]
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩

/-- For a smooth two-slice kernel, the later age-weighted drift Laplacian
passes through a compact earlier test, with the actual volume used for that test. -/
theorem closedTangent_later_weighted_kernel_integral
    (g : SmoothRiemannianMetric (𝓡 d) M) (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    (K : M × A → ℝ) (hK : ContMDiff ((𝓡 d).prod (𝓡 k)) 𝓘(ℝ) ∞ K)
    (φ : A → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (f : M → ℝ) (x : M) (τ : ℝ) :
    let D (u : M → ℝ) := laplacian (LeviCivita g) g u x -
      g.inner x (gradientFun g f x) (gradientFun g u x)
    τ * D (fun z => ∫ y in tsupport φ, K (z,y) * φ y ∂μ) =
      ∫ y, φ y * (τ * D (fun z => K (z,y))) ∂μ := by
  intro D
  let Y := gradientFun g f x
  let V (y : A) := mvfderiv (𝓡 d) (fun z => K (z,y)) x Y
  have hV : Continuous V := by
    have swapped : ContMDiff ((𝓡 k).prod (𝓡 d)) 𝓘(ℝ) ∞
        (Function.uncurry (fun (y : A) (z : M) => K (z,y))) :=
      hK.comp (contMDiff_snd.prodMk contMDiff_fst)
    have h := swapped.tangentMap_const_apply (f := fun y z => K (z,y)) x Y (m := ∞) (by simp)
    have q := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ)) (n := ∞)).comp h
    simpa only [V, mvfderiv_real_eq_mfderiv] using! (contDiff_snd.contMDiff.comp q).continuous
  have hD (u : M → ℝ) : D u = laplacian (LeviCivita g) g u x - mvfderiv (𝓡 d) u x Y := by
    simp only [D,Y,g.symm x (gradientFun g f x),inner_gradientFun]
  have htest (z : M) : (∫ y in tsupport φ, K (z,y) * φ y ∂μ) = ∫ y, φ y * K (z,y) ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero])]
    apply integral_congr_ae
    exact .of_forall fun y => mul_comm _ _
  have intV : Integrable (fun y : A => φ y * mvfderiv (𝓡 d) (fun z => K (z,y)) x Y) μ :=
    (hφ.mul hV).integrable_of_hasCompactSupport hc.mul_right
  simp_rw [htest,hD]
  rw [laplacian_integral_mul_compact_support isOpen_univ g μ K hK.contMDiffOn φ hφ hc (mem_univ x),
    closedLine_kernel_derivative_integral μ K hK φ hφ hc x Y,
    ← integral_sub (integrable_mul_laplacian_compact_support isOpen_univ g μ K hK.contMDiffOn φ
      hφ hc (mem_univ x)) intV,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  ring

end RicciFlow.VolumeDichotomy
