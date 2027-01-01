import Continuation.SignatureAlternatingHessian.Neighborhood

/-! # Variable inputs in the canonical radial alternating transport -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private def radialMap (g : SmoothRiemannianMetric I M) (p y : M) (k : ℕ) :
    (TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) := by
  classical
  exact if hy : y ∈ radialTransportSectionDomain g p then
    ContinuousAlternatingMap.compContinuousLinearMapCLM (radialTransportInverseAt g p y hy)
  else 0

private theorem radialMap_apply (g : SmoothRiemannianMetric I M) (p y : M) (k : ℕ)
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    radialMap g p y k a = radialTransportAlternatingSection g p a y := by
  classical
  unfold radialMap radialTransportAlternatingSection
  split <;> rfl

/-- A varying input in the fixed center fiber retains its finite or infinite regularity
on one common radial neighborhood, in every degree. -/
theorem radialTransportAlternatingSection_contMDiffOn_variable
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ (k : ℕ) (a : M → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (V : Set M) (m : ℕ∞),
        ContMDiffOn I 𝓘(ℝ, TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) m a V →
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) m
          (fun y => (⟨y, radialTransportAlternatingSection g p (a y) y⟩ :
            TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
              (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (U ∩ V) := by
  classical
  obtain ⟨U, hU, hp, hD, hs⟩ := radialTransportAlternatingSection_contMDiffOn g p
  refine ⟨U, hU, hp, hD, ?_⟩
  intro k a V m ha
  let b := Module.finBasis ℝ (TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)
  have hsum : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) m
      (fun y => (⟨y, ∑ i, b.repr (a y) i • radialTransportAlternatingSection g p (b i) y⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (U ∩ V) := by
    apply ContMDiffOn.sum_section
    intro i _
    exact (((b.coord i).toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (ha.mono inter_subset_right)).smul_section
        (((hs k (b i)).of_le (by simp)).mono inter_subset_left))
  apply hsum.congr
  intro y hy
  congr 1
  rw [← radialMap_apply g p y k (a y)]
  conv_lhs => rw [← b.sum_repr (a y)]
  simp only [map_sum, map_smul, radialMap_apply]

end DifferentialGeometry.Geometry.Riemannian.Variation
