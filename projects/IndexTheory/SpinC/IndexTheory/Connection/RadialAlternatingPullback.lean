import IndexTheory.Connection.RadialAlternatingJet
import DifferentialGeometry.Tensor.Alternating.BundleCompSmooth

/-! # Smooth radial transport and pullback to the center fiber -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The canonical radial transport is a smooth Hom section on one open
neighborhood of its center. Its domain fiber is the fixed tangent space there. -/
theorem radialTransportLinearMapAt_contMDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, TangentSpace I p →L[ℝ] E)) ∞
        (fun y => (⟨y, (radialTransportLinearMapAt g p y).toContinuousLinearMap⟩ :
          TotalSpace (TangentSpace I p →L[ℝ] E)
            (fun y : M => TangentSpace I p →L[ℝ] TangentSpace I y))) U := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I p)
  obtain ⟨χ, W, _, _, hW⟩ := exists_localized_radial_transport_sections g p b
  let U := interior (radialTransportSectionDomain g p ∩
    {y | ∀ i, W i y = radialTransportSection g p (b i) y})
  have hpU : p ∈ U := mem_interior_iff_mem_nhds.mpr (inter_mem
    ((radialTransportSectionDomain_isOpen g p).mem_nhds
      (mem_radialTransportSectionDomain_self g p)) hW)
  have hUD : U ⊆ radialTransportSectionDomain g p := fun y hy => (interior_subset hy).1
  have hUeq (y : M) (hy : y ∈ U) (i) :
      W i y = radialTransportSection g p (b i) y := (interior_subset hy).2 i
  refine ⟨U, isOpen_interior, hpU, hUD, ?_⟩
  intro q hq
  have hv (v : TangentSpace I p) : ContMDiffAt I I.tangent ∞
      (T% (fun y => (radialTransportLinearMapAt g p y).toContinuousLinearMap v)) q := by
    have hs : ContMDiffAt I I.tangent ∞
        (T% (fun y => ∑ i, b.repr v i • W i y)) q :=
      ContMDiffAt.sum_section fun i _ =>
        (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun _ : M => b.repr v i) q).smul_section ((W i).contMDiff q)
    apply hs.congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hq] with y hy
    congr 1
    change radialTransportLinearMapAt g p y v = _
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, hUeq y hy]
    rfl
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_pointwise
  intro v
  have hc := (contMDiffAt_totalSpace.mp (hv v)).2
  apply hc.congr_of_eventuallyEq
  filter_upwards [(trivializationAt E (TangentSpace I) q).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) q)] with y hy
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  simpa using (trivializationAt E (TangentSpace I) q).continuousLinearMapAt_apply_of_mem
    ℝ hy ((radialTransportLinearMapAt g p y).toContinuousLinearMap v)

/-- Radial pullback puts smooth alternating sections into the fixed center fiber.
One neighborhood works for every degree and section, and the section's original
regularity set is retained by intersection. -/
theorem radialTransportAlternatingPullback_contMDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ (k : ℕ) (σ : ∀ y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
        (V : Set M),
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) V →
        ContMDiffOn I 𝓘(ℝ, TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) ∞
          (fun y => (σ y).compContinuousLinearMap
            (radialTransportLinearMapAt g p y).toContinuousLinearMap) (U ∩ V) := by
  obtain ⟨U, ho, hp, hD, hT⟩ := radialTransportLinearMapAt_contMDiffOn g p
  refine ⟨U, ho, hp, hD, ?_⟩
  intro k σ V hσ
  have hcomp := (hσ.mono (inter_subset_right : U ∩ V ⊆ V)).alternating_bundle_comp
    (hT.mono inter_subset_left)
  intro q hq
  have hc := (contMDiffWithinAt_totalSpace.mp (hcomp q hq)).2
  convert hc using 1
  funext y
  ext v
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  simp [ContinuousAlternatingMap.inCoordinates]

end DifferentialGeometry.Geometry.Riemannian.Variation
