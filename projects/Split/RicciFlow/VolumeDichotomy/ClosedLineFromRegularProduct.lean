/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineZeroSectionRows
import RicciFlow.VolumeDichotomy.ClosedLineRegularTransition
import RicciFlow.VolumeDichotomy.ClosedLineFactorFlow

/-! # Closing the global transition law from regular-locus data

The only geometric product data are full ambient-distance slice
isometries and the restricted joint heat law on the regular locus. The
construction derives the factor kernel from the original zero section.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Identifying the derived native factor reproduces the candidate that
was defined before its transition independence and composition were known. -/
theorem closedLineFactorFlow_productRow_eq_zeroSection
    {I : Set ℝ} (P : MetricFlow.{u} I) (X : I → Type u) [∀ t, MetricSpace (X t)]
    (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ P.Slice t)
    (hind : ClosedLineFactorProjectedIndependence P X e)
    (s t : I) (hst : s ≤ t) (y : P.Slice t) :
    closedLineProductRow P (closedLineFactorFlow P X e hind) e s t hst y =
      closedLineZeroSectionProductRow P X e s t hst y := by
  let (t : I) : MeasurableSpace (X t) := borel (X t)
  let (t : I) : BorelSpace (X t) := ⟨rfl⟩
  have hseed (x : X t) :
      (closedLineFactorFlow P X e hind).kernelProbability s t hst x =
      closedLineZeroSectionProbability P X e s t hst x := by
    apply ProbabilityMeasure.toMeasure_injective
    exact closedLineFactorKernel_apply P X e s t hst x
  unfold closedLineProductRow closedLineZeroSectionProductRow
  exact congrArg (fun μ => (tangentProductProbability μ
    (tangentGaussianProbability ((e t).symm y).snd (2 * Real.toNNReal ((t : ℝ)-s)))).map
      (e s)) (hseed ((e t).symm y).fst)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Construct a complete factor metric flow, the original spatial
identifications, and the joint Gaussian identity for all transitions of
the strict past. Only the restricted measures with a regular later pole
are compared in the hypothesis. -/
def ClosedNoncollapsedLimitPresentation.interiorGaussianSplit_of_regular_zeroSection
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (hd : (closedLimitStrictPast Q full).starMinkowskiDim
      {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4} ≤ 2)
    (X : Iio h → Type u) [∀ t, MetricSpace (X t)]
    (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ (closedLimitStrictPast Q full).Slice t)
    (hlocal : ∀ s t (hst : s < t) (y : (closedLimitStrictPast Q full).Slice t),
      (closedLimitStrictPast Q full).HasLocalDimension ⟨t, y⟩ 4 →
      ((closedLimitStrictPast Q full).kernel s t hst.le y).restrict
        {x | (closedLimitStrictPast Q full).HasLocalDimension ⟨s,x⟩ 4} ≤
        (closedLineZeroSectionProductRow (closedLimitStrictPast Q full) X e s t hst.le y :
          Measure _)) :
    InteriorGaussianSplit (closedLimitStrictPast Q full) := by
  let F := closedLimitStrictPast Q full
  let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
  let μ := Q.conjugate.restrict Q.flow ι
  have hrows (s t : Iio h) (hst : s < t) (y : F.Slice t) :
      closedLineZeroSectionProductRow F X e s t hst.le y = F.kernelProbability s t hst.le y := by
    refine congrFun (Continuous.ext_on (P.dense_four_regular_poles hdim full hH hd t)
      (continuous_closedLineZeroSectionProductRow F X e s t hst.le)
      (F.continuous_kernelProbability s t hst.le) ?_) y
    intro z hz
    have hreg := (closedLine_kernel_absolutelyContinuous_distinguished F μ s t hst z).ae_le
      (P.ae_four_regular_poles hdim full hH hd s)
    have hle := hlocal s t hst z hz
    let S := {x | F.HasLocalDimension ⟨s, x⟩ 4}
    have hfull : ∀ᵐ x ∂F.kernel s t hst.le z, x ∈ S := hreg
    rw [Measure.restrict_eq_self_of_ae_mem (s := S) hfull] at hle
    exact ProbabilityMeasure.toMeasure_injective (Measure.eq_of_le_of_isProbabilityMeasure hle).symm
  let hind := closedLine_projectedIndependence_of_strict_product F X e hrows
  exact interiorGaussianSplit_of_dense_rows F (closedLineFactorFlow F X e hind) e
    (fun _ => univ) (fun _ => dense_univ) (fun s t hst y _ =>
      (closedLineFactorFlow_productRow_eq_zeroSection F X e hind s t hst.le y).trans
        (hrows s t hst y))

end RicciFlow.VolumeDichotomy
