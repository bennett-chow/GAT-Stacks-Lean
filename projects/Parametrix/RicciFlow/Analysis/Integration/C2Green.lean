/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParametrixSmoothApproximation
import RicciFlow.Geometry.Operator.IntrinsicLaplacianContinuity
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity

/-! # Green's identity for genuine C2 scalar functions -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem FiniteCovariantComponents
open RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Integration
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Green's second identity for exactly C2 functions and the actual canonical
Laplacian and Riemannian volume. Smooth approximation converges in the genuine
intrinsic C2 norm, which controls the actual Laplacian uniformly. -/
theorem integral_mul_laplacian_sub_eq_zero_C2 (q : SmoothRiemannianMetric I M)
    {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ, ℝ) 2 v) :
    (∫ x, u x * laplacian (LeviCivita q) q v x -
      v x * laplacian (LeviCivita q) q u x
        ∂riemannianVolumeMeasure (I := I) (M := M) q) = 0 := by
  let P := IntrinsicScalarSpace q 2
  let μ := riemannianVolumeMeasure (I := I) (M := M) q
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  let A (p : P × P) := ∫ x, p.1 x * laplacian (LeviCivita q) q p.2 x -
    p.2 x * laplacian (LeviCivita q) q p.1 x ∂μ
  have hval₁ : Continuous (fun p : (P × P) × M => p.1.1 p.2) :=
    (continuous_intrinsic_scalar_eval q 2).comp
      (f := fun p : (P × P) × M => (p.1.1, p.2))
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hval₂ : Continuous (fun p : (P × P) × M => p.1.2 p.2) :=
    (continuous_intrinsic_scalar_eval q 2).comp
      (f := fun p : (P × P) × M => (p.1.2, p.2))
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hlap₁ : Continuous (fun p : (P × P) × M => laplacian (LeviCivita q) q p.1.1 p.2) :=
    (continuous_intrinsic_laplacian_eval q).comp
      (f := fun p : (P × P) × M => (p.1.1, p.2))
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hlap₂ : Continuous (fun p : (P × P) × M => laplacian (LeviCivita q) q p.1.2 p.2) :=
    (continuous_intrinsic_laplacian_eval q).comp
      (f := fun p : (P × P) × M => (p.1.2, p.2))
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hA : Continuous A := continuousOn_univ.mp
    (continuousOn_integral_of_compact_support isCompact_univ
      ((hval₁.mul hlap₂).sub (hval₂.mul hlap₁)).continuousOn
      (fun _ _ _ hn => (hn trivial).elim))
  have hclosed : IsClosed {p : P × P | A p = 0} := isClosed_eq hA continuous_const
  let S : Set P := {f | ContMDiff I 𝓘(ℝ, ℝ) ∞ f}
  have hS : Dense S := HeatParametrix.smooth_dense_intrinsic q 2
  have hsub : S ×ˢ S ⊆ {p : P × P | A p = 0} := by
    intro p hp
    change (∫ x, p.1 x * laplacian (LeviCivita q) q p.2 x -
      p.2 x * laplacian (LeviCivita q) q p.1 x ∂μ) = 0
    have hgreen := green_second_integral_smul_laplacian_sub_eq_zero q hp.1 hp.2
    simpa only [laplacian_levi_eq q hp.1, laplacian_levi_eq q hp.2] using hgreen
  exact (hclosed.closure_subset_iff.mpr hsub)
    ((hS.prod hS) ((⟨u, hu⟩ : C^2⟮I, M; ℝ⟯), (⟨v, hv⟩ : C^2⟮I, M; ℝ⟯)))

end RicciFlow.Analysis.Integration
