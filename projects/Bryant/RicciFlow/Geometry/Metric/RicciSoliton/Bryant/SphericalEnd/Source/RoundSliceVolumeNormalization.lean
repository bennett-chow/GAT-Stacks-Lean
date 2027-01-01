/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSphereUniform
import DifferentialGeometry.Geometry.Measure.Product

/-! # Riemannian volume in the coordinates of the explicit three-cylinder -/
noncomputable section
open Set Metric MeasureTheory DifferentialGeometry Manifold
open DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal ContDiff NNReal
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

/-- Transport a measure defined using the Borel sigma algebra to a chosen Borel instance. -/
def nativeBorelMeasure {X : Type*} [TopologicalSpace X] [m : MeasurableSpace X] [BorelSpace X]
    (ν : @Measure X (borel X)) : Measure X :=
  cast (congrArg (fun m' => @Measure X m') (BorelSpace.measurable_eq (α := X)).symm) ν

private theorem cast_measure_apply {X : Type*} {m n : MeasurableSpace X} (h : m = n)
    (μ : @Measure X m) (A : Set X) : cast (congrArg (fun v => @Measure X v) h) μ A = μ A := by
  subst n
  rfl

@[simp] theorem nativeBorelMeasure_apply {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : @Measure X (borel X)) (A : Set X) :
    nativeBorelMeasure ν A = ν A := cast_measure_apply (BorelSpace.measurable_eq (α := X)).symm _ _

private theorem cast_withDensity {X : Type*} {m n : MeasurableSpace X} (h : m = n)
    (μ : @Measure X m) (f : X → ℝ≥0∞) :
    cast (congrArg (fun v => @Measure X v) h) (μ.withDensity f) =
      (cast (congrArg (fun v => @Measure X v) h) μ).withDensity f := by
  subst n
  rfl

theorem nativeBorelMeasure_withDensity {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ν : @Measure X (borel X)) (f : X → ℝ≥0∞) :
    nativeBorelMeasure (ν.withDensity f) = (nativeBorelMeasure ν).withDensity f :=
  cast_withDensity (BorelSpace.measurable_eq (α := X)).symm _ _

def roundSphereSliceMetric (t : Iio (0 : ℝ)) :=
  scaleMetric (-4 * (t : ℝ)) (by linarith [show (t : ℝ) < 0 from t.2])
    (roundMetric (E := Euc 4) (n := 3))

/-- Cross-sectional Riemannian volume on the measurable space used by the cylinder model. -/
def roundSphereSliceVolume (t : Iio (0 : ℝ)) : Measure RoundLink :=
  nativeBorelMeasure (riemannianVolumeMeasure (𝓡 3) RoundLink (roundSphereSliceMetric t))

instance (t : Iio (0 : ℝ)) : IsFiniteMeasure (roundSphereSliceVolume t) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (𝓡 3) RoundLink (roundSphereSliceMetric t)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  exact ⟨by simp [roundSphereSliceVolume]⟩

/-- The round volume of any spherical region is its normalized polar angular measure
times the total cross-sectional area. -/
theorem roundSphereSliceVolume_eq_uniform (t : Iio (0 : ℝ)) :
    roundSphereSliceVolume t = (roundSphereSliceVolume t univ) •
      (((volume : Measure (Euc 4)).toSphere univ)⁻¹ • (volume : Measure (Euc 4)).toSphere) := by
  apply eq_toSphere_of_invariant
  intro O
  let d := sphereDiffeo (n := 3) O
  have hm : Measurable (sphereMap O) := d.continuous.measurable
  refine ⟨hm,Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA]
  simp only [roundSphereSliceVolume,nativeBorelMeasure_apply]
  have hmap := Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry
    (roundSphereSliceMetric t) (roundSphereSliceMetric t) d d.isLocalDiffeomorph d.injective
    (fun x v w => congrArg ((-4 * (t:ℝ)) * ·) (roundInner_sphereDiffeo (n := 3) O x v w).symm)
  rw [show range ⇑d = univ from d.surjective.range_eq,Measure.restrict_univ] at hmap
  have hm' : @Measurable RoundLink RoundLink (borel RoundLink) (borel RoundLink) d := by
    let : MeasurableSpace RoundLink := borel RoundLink
    let : BorelSpace RoundLink := ⟨rfl⟩
    exact d.continuous.measurable
  have hA' : @MeasurableSet RoundLink (borel RoundLink) A := by
    rwa [← BorelSpace.measurable_eq (α := RoundLink)]
  exact ((Measure.map_apply hm' hA').symm.trans (congrArg (fun m => m A) hmap))

/-- In the native product sigma algebra the full time slice has product volume. -/
theorem roundCylinderVolume_eq_prod (t : Iio (0 : ℝ)) :
    nativeBorelMeasure (riemannianVolumeMeasure ((𝓡 3).prod 𝓘(ℝ,ℝ)) RoundCylinder
      (cylinderSliceMetric t)) = (roundSphereSliceVolume t).prod volume := by
  let h := roundSphereSliceMetric t
  have hp (y : RoundLink) (s : ℝ) (v w : TangentSpace (𝓡 3) y) (a b : ℝ) :
      (cylinderSliceMetric t).inner (y,s) (v,a) (w,b) = h.inner y v w + a*b := by
    exact cylinderSliceMetric_inner t (y,s) (v,a) (w,b)
  symm
  apply Measure.prod_eq
  intro A B _ _
  rw [nativeBorelMeasure_apply,show roundSphereSliceVolume t A =
    riemannianVolumeMeasure (𝓡 3) RoundLink h A from nativeBorelMeasure_apply _ _]
  let : MeasurableSpace RoundLink := borel RoundLink
  let : BorelSpace RoundLink := ⟨rfl⟩
  rw [PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_product_real_of_inner_eq h _ hp,
    cast_measure_apply (@BorelSpace.measurable_eq RoundCylinder _
      (@Prod.instMeasurableSpace RoundLink ℝ (borel RoundLink) _) inferInstance)]
  exact Measure.prod_prod A B

end BryantBlueprint.SphericalEnd
