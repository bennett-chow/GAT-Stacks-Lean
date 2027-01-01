import IndexTheory.Analysis.PowerDecay
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype

/-! # Exact Euclidean measure transport and power tails on an open metric domain -/
set_option autoImplicit false
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry Metric
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens E) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens E) : BorelSpace U := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens E) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ,E) U.isOpen)

/-- Inclusion sends the actual flat open-domain volume on a tail to the
ambient Euclidean measure restricted to that very same domain and tail. -/
theorem map_flatVolumeMeasure_tail (U : TopologicalSpace.Opens E) (R : ℝ) :
    Measure.map (Subtype.val : U → E)
      ((riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := U) ((euclideanMetric (E := E)).restrictOpen U)).restrict
        {x : U | R < ‖(x : E)‖}) =
      (volume : Measure E).restrict ((U : Set E) ∩ (closedBall (0 : E) R)ᶜ) := by
  have hs : {x : U | R < ‖(x : E)‖} =
      (Subtype.val : U → E) ⁻¹' (closedBall (0 : E) R)ᶜ := by
    ext x
    simp only [mem_ofPred_eq,mem_preimage,mem_compl_iff,mem_closedBall,dist_zero_right,not_le]
  rw [hs,← Measure.restrict_map continuous_subtype_val.measurable measurableSet_closedBall.compl,
    map_riemannianVolumeMeasure_restrictOpen,
    riemannianVolumeMeasure_euclideanMetric,Measure.restrict_restrict measurableSet_closedBall.compl]
  rw [inter_comm]

/-- Every radial power faster than the dimension is integrable on a tail in
an arbitrary Euclidean open domain equipped with the actual restricted flat metric. -/
theorem integrableOn_rpow_norm_flatOpen [Nontrivial E]
    (U : TopologicalSpace.Opens E) {α R : ℝ}
    (hα : (Module.finrank ℝ E : ℝ) < α) (hR : 0 < R) :
    IntegrableOn (fun x : U => ‖(x : E)‖ ^ (-α)) {x : U | R < ‖(x : E)‖}
      (riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := U) ((euclideanMetric (E := E)).restrictOpen U)) := by
  have hi := (integrableOn_compl_closedBall_rpow_norm (volume : Measure E) hα hR).mono_set
    (inter_subset_right (s := (U : Set E)))
  unfold IntegrableOn at hi
  rw [← map_flatVolumeMeasure_tail U R] at hi
  exact hi.comp_measurable continuous_subtype_val.measurable

/-- The power tail on the actual flat open domain is at most the ambient
Euclidean radial integral, retaining its exact Haar normalization. -/
theorem integral_rpow_norm_flatOpen_le [Nontrivial E]
    (U : TopologicalSpace.Opens E) {α R : ℝ}
    (hα : (Module.finrank ℝ E : ℝ) < α) (hR : 0 < R) :
    (∫ x : U in {x : U | R < ‖(x : E)‖}, ‖(x : E)‖ ^ (-α)
      ∂riemannianVolumeMeasure (I := 𝓘(ℝ,E)) (M := U) ((euclideanMetric (E := E)).restrictOpen U)) ≤
      ((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) /
        (α-Module.finrank ℝ E)) * R ^ ((Module.finrank ℝ E : ℝ)-α) := by
  have hf : Measurable (fun x : E => ‖x‖ ^ (-α)) := by fun_prop
  rw [← integral_map continuous_subtype_val.measurable.aemeasurable hf.aestronglyMeasurable,
    map_flatVolumeMeasure_tail U R]
  calc
    _ ≤ ∫ x : E in (closedBall (0 : E) R)ᶜ, ‖x‖ ^ (-α) :=
      integral_mono_measure (Measure.restrict_mono_set volume inter_subset_right)
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
        (integrableOn_compl_closedBall_rpow_norm volume hα hR)
    _ = _ := integral_rpow_norm_compl_closedBall volume hα hR

end IndexTheory
