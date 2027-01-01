import IndexTheory.Geometry.MetricPfaffian4
import IndexTheory.Integration.MetricVolumeForm
import IndexTheory.Geometry.EulerDensity4

/-!
# The Levi–Civita Euler form in dimension four

The form is defined from the Pfaffian of the actual curvature two-forms.
Its smoothness and independence of the chosen oriented orthonormal basis
follow from the proved curvature polynomial and canonical metric volume.
-/

namespace IndexTheory.EulerForm

noncomputable section
open Bundle Module
open scoped Manifold ContDiff
open DifferentialGeometry MetricCurvature4 CurvatureCoordinates4

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

private def orientedBasis
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  (exists_pos_metricOrthonormalBasis g o x (by decide)).choose

omit [T2Space M] in
private theorem orientedBasis_orthonormal
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    ∀ i j, g.inner x (orientedBasis g o x i) (orientedBasis g o x j) =
      if i = j then 1 else 0 :=
  (exists_pos_metricOrthonormalBasis g o x (by decide)).choose_spec.1

omit [T2Space M] in
private theorem orientedBasis_orientation
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    (orientedBasis g o x).orientation = o.orientation x :=
  (exists_pos_metricOrthonormalBasis g o x (by decide)).choose_spec.2

theorem framePfaffianAt_eq_smul_volume
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (e : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hpos : e.orientation = o.orientation x) :
    framePfaffianAt g x e =
      pfaffianCoefficient (coefficients g x e) • metricVolumeFormAt g o x := by
  have hvol : metricVolumeFormAt g o x e = 1 :=
    metricVolumeFormAt_apply_basis g o x e hON hpos
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (framePfaffianAt g x e).toAlternatingMap =
    pfaffianCoefficient (coefficients g x e) • (metricVolumeFormAt g o x).toAlternatingMap
  rw [(framePfaffianAt g x e).toAlternatingMap.eq_smul_basis_det e,
    (metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det e]
  change framePfaffianAt g x e e • e.det =
    pfaffianCoefficient (coefficients g x e) • (metricVolumeFormAt g o x e • e.det)
  rw [framePfaffianAt_apply, hvol, one_smul]

/-- The normalized Pfaffian of the canonical metric curvature at a point. -/
def fourAt (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ :=
  (1 / (4 * Real.pi ^ 2)) • framePfaffianAt g x (orientedBasis g o x)

theorem fourAt_eq_curvatureDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    fourAt g o x = metricEulerDensity4 g x • metricVolumeFormAt g o x := by
  rw [fourAt, framePfaffianAt_eq_smul_volume g o x _
    (orientedBasis_orthonormal g o x) (orientedBasis_orientation g o x), smul_smul,
    metricEulerDensity4_eq_pfaffianCoefficient g x _ (orientedBasis_orthonormal g o x)]
  congr 1
  ring

theorem fourAt_eq_framePfaffian
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (e : Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hpos : e.orientation = o.orientation x) :
    fourAt g o x = (1 / (4 * Real.pi ^ 2)) • framePfaffianAt g x e := by
  rw [fourAt_eq_curvatureDensity, framePfaffianAt_eq_smul_volume g o x e hON hpos,
    smul_smul, metricEulerDensity4_eq_pfaffianCoefficient g x e hON]
  congr 1
  ring

/-- The scalar Euler density times canonical oriented metric volume. -/
def curvatureDensityForm (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    DifferentialForm 𝓘(ℝ, Euclidean4) M 4 :=
  ⟨fun x => metricEulerDensity4 g x • metricVolumeForm g o x,
    (metricEulerDensity4_contMDiff g).smul_section (metricVolumeForm g o).contMDiff_toFun⟩

/-- The global smooth Euler form of the actual Levi–Civita connection. -/
def four (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    DifferentialForm 𝓘(ℝ, Euclidean4) M 4 :=
  ⟨fourAt g o, by
    have h : fourAt g o = (curvatureDensityForm g o : (x : M) →
        TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ) := by
      funext x
      change fourAt g o x = metricEulerDensity4 g x • metricVolumeForm g o x
      rw [metricVolumeForm_apply]
      exact fourAt_eq_curvatureDensity g o x
    rw [h]
    exact (curvatureDensityForm g o).contMDiff_toFun⟩

/-- Full tensor normalization: Pf(Ω)/(2π)² equals the Euler density times dV_g. -/
theorem four_eq_curvatureDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    four g o = curvatureDensityForm g o := by
  apply ContMDiffSection.ext
  intro x
  change fourAt g o x = metricEulerDensity4 g x • metricVolumeForm g o x
  rw [metricVolumeForm_apply]
  exact fourAt_eq_curvatureDensity g o x

@[simp] theorem four_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    four g o x = fourAt g o x := rfl

theorem four_opposite
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    four g o.opposite = -four g o := by
  apply ContMDiffSection.ext
  intro x
  change fourAt g o.opposite x = (-1 : ℝ) • fourAt g o x
  rw [fourAt_eq_curvatureDensity, fourAt_eq_curvatureDensity, metricVolumeFormAt_opposite]
  apply ContinuousAlternatingMap.ext
  intro v
  change metricEulerDensity4 g x * (-(metricVolumeFormAt g o x v)) =
    (-1 : ℝ) * (metricEulerDensity4 g x * metricVolumeFormAt g o x v)
  ring

end
end IndexTheory.EulerForm
