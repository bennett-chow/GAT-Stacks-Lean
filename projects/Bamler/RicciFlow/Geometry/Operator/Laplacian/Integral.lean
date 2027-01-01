/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Hessian.Integral
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
/-! # Laplacians of compact fixed-measure integrals -/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Geometry.Operator
variable {E H M F G X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The actual Laplacian commutes with a smooth compact-sample integral;
all Laplacian integrability is derived from joint smoothness. -/
theorem laplacian_integral_smooth (g : SmoothRiemannianMetric I M)
    (μ : Measure X) [IsFiniteMeasure μ] (k : M × X → ℝ)
    (hk : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ k) (x : M) :
    Integrable (fun y => laplacian (LeviCivita g) g (fun z => k (z,y)) x) μ ∧
    laplacian (LeviCivita g) g (fun z => ∫ y, k (z,y) ∂μ) x =
      ∫ y, laplacian (LeviCivita g) g (fun z => k (z,y)) x ∂μ := by
  classical
  obtain ⟨B,hB⟩ := exists_orthonormal_basis g x
  have hs (y : X) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => k (z,y)) :=
    hk.comp (contMDiff_id.prodMk contMDiff_const)
  have hi : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => ∫ y, k (z,y) ∂μ) := by
    simpa only [one_smul] using hk.integral_smul_continuous μ k (fun _ => 1) continuous_const
  have hh (i : Fin (Module.finrank ℝ E)) := hessFun_integral_mul g μ isOpen_univ k
    (by simpa only [univ_prod_univ] using hk.contMDiffOn)
    (fun _ => 1) continuous_const (mem_univ x) (B i) (B i)
  simp only [one_mul] at hh
  have he (y : X) := laplacian_eq_sum_hessFun g (fun z => k (z,y)) (hs y) x B hB
  refine ⟨?_,?_⟩
  · simp_rw [he]
    exact integrable_finsetSum _ (fun i _ => (hh i).1)
  · rw [laplacian_eq_sum_hessFun g _ hi x B hB]
    calc
      _ = ∑ i, ∫ y, hessFun g (fun z => k (z,y)) x (B i) (B i) ∂μ :=
        Finset.sum_congr rfl (fun i _ => (hh i).2)
      _ = ∫ y, ∑ i, hessFun g (fun z => k (z,y)) x (B i) (B i) ∂μ :=
        (integral_finsetSum _ (fun i _ => (hh i).1)).symm
      _ = _ := integral_congr_ae (Eventually.of_forall (fun y => (he y).symm))
end DifferentialGeometry.Geometry.Operator
