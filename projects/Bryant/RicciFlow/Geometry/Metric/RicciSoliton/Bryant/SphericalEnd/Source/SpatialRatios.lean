/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.RicciJetConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.ScalarJetImprovement
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.CylinderInvariants

/-! # Spatial convergence of the two scalar curvature ratios in rescaling charts

The scalar Laplacian is the trace of the second covariant derivative of the
scalar curvature. Both it and the squared Ricci norm are contractions of
converging tensors by the actual inverse metric in moving Cartesian charts.
The ratios are invariant under constant metric rescaling.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint NormalEndChart
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Metric₄" => SmoothRiemannianMetric I₄ Cart
private abbrev b₄ : Module.Basis (Fin 4) ℝ Cart := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
variable {ι : Type*} {L : Filter ι} {p : ι → Cart} {x : Cart} {g : ι → Metric₄} {G : Metric₄}

private theorem scalar_laplacian_components (m : Metric₄) (y : Cart) :
    ΔG m ⟨metricScalarAt m, metricScalar_smooth m⟩ y =
      ∑ i, ∑ j, inverseBasisGram (x := y) m b₄ i j *
        modelCovComponent m (scalarCurvatureTensor m) 2
          (fun a : Fin 2 => if a = 0 then b₄ i else b₄ j) y := by
  let R := metricScalarAt m
  let A := scalarCurvatureTensor m
  let H := hessianSec (LeviCivita m) (metricCov_smooth m) R (metricScalar_smooth m)
  have hH : iterCov m 0 A 2 = H :=
    Perelman.CanonicalNeighborhood.iterCov_zeroTensor_two_eq_hessianSec m A R
      (metricScalar_smooth m) (fun z => scalarCurvatureTensor_apply z _)
  have ht : ΔG m ⟨R, metricScalar_smooth m⟩ y = metricTracePair0SAt m (H y) := by
    rw [← laplacian_levi_eq m (metricScalar_smooth m) y]
    simpa only [ScalarLaplacianRealizesTraceAt, traceFirstTwo_elim0] using
      (scalarLap_smooth (LeviCivita m) (metricCov_smooth m) m
        (leviCivitaConnectionOfMetric_isMetricCompatible m) R (metricScalar_smooth m) (x := y))
  rw [ht,← hH,metricTracePair0SAt_eq_sum_basis m b₄ _ (basisGram_inverse m b₄)]
  rfl

/-- The scalar Laplacians converge with all their spatial derivatives in the moving chart. -/
theorem scalar_laplacian_jetsConverge (hg : JetsConverge L p x (fun i => euclideanGram (g i))
    (euclideanGram G)) :
    JetsConverge L p x (fun i y => ΔG (g i) ⟨metricScalarAt (g i), metricScalar_smooth (g i)⟩ y)
      (fun y => ΔG G ⟨metricScalarAt G, metricScalar_smooth G⟩ y) := by
  have hA (v : Fin 0 → Cart) : JetsConverge L p x
      (fun i z => scalarCurvatureTensor (g i) z v) (fun z => scalarCurvatureTensor G z v) := by
    apply (scalar_jetsConverge hg).congr
    · exact .of_forall fun i => .of_forall fun y => (scalarCurvatureTensor_apply y v).symm
    · exact .of_forall fun y => (scalarCurvatureTensor_apply y v).symm
  change JetsConverge L p x (fun i y => ΔG (g i) _ y) (fun y => ΔG G _ y)
  simp_rw [scalar_laplacian_components]
  exact JetsConverge.sum Finset.univ fun i _ => JetsConverge.sum Finset.univ fun j _ =>
    (invGram_component_jets hg i j).smul
      (modelCovComponent_jetsConverge hg hA 2 (fun a : Fin 2 => if a = 0 then b₄ i else b₄ j))

private theorem ricci_norm_components (m : Metric₄) (y : Cart) :
    normSq0S m y 2 (metricRicciAt m y) =
      ∑ i, ∑ j, ∑ k, ∑ l, inverseBasisGram (x := y) m b₄ i k * inverseBasisGram (x := y) m b₄ j l *
        ricciTensor m y (b₄ i) (b₄ j) * ricciTensor m y (b₄ k) (b₄ l) := by
  rw [normSq0S_two_eq_coord m y b₄ _ (basisGram_inverse m b₄)]
  have h (i j : Fin 4) : metricRicciAt m y (fun a : Fin 2 => if a = 0 then b₄ i else b₄ j) =
      ricciTensor m y (b₄ i) (b₄ j) := by
    convert metricRicciAt_apply_eq_ricciTensor m y (b₄ i) (b₄ j) using 2
    funext a
    fin_cases a <;> rfl
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      congrArg₂ (· * ·) (congrArg (fun z : ℝ => _ * z) (h i j)) (h k l)

/-- The squared intrinsic Ricci norm converges with all its spatial derivatives. -/
theorem ricci_norm_sq_jetsConverge (hg : JetsConverge L p x (fun i => euclideanGram (g i))
    (euclideanGram G)) :
    JetsConverge L p x (fun i z => normSq0S (g i) z 2 (metricRicciAt (g i) z))
      (fun z => normSq0S G z 2 (metricRicciAt G z)) := by
  simp_rw [ricci_norm_components]
  exact JetsConverge.sum Finset.univ fun i _ => JetsConverge.sum Finset.univ fun j _ =>
    JetsConverge.sum Finset.univ fun k _ => JetsConverge.sum Finset.univ fun l _ =>
      (((invGram_component_jets hg i k).smul (invGram_component_jets hg j l)).smul
        (ricciTensor_jetsConverge hg (b₄ i) (b₄ j))).smul
          (ricciTensor_jetsConverge hg (b₄ k) (b₄ l))

/-- Simultaneous convergence of the two ratios at moving centers with nonzero limit scalar. -/
theorem tendsto_spatial_curvature_ratios (hg : JetsConverge L p x (fun i => euclideanGram (g i))
    (euclideanGram G)) (hR : metricScalarAt G x ≠ 0) :
    Tendsto (fun i => ΔG (g i) ⟨metricScalarAt (g i), metricScalar_smooth (g i)⟩ (p i) /
      metricScalarAt (g i) (p i) ^ 2) L
      (𝓝 (ΔG G ⟨metricScalarAt G, metricScalar_smooth G⟩ x / metricScalarAt G x ^ 2)) ∧
    Tendsto (fun i => normSq0S (g i) (p i) 2 (metricRicciAt (g i) (p i)) /
      metricScalarAt (g i) (p i) ^ 2) L (𝓝 (normSq0S G x 2 (metricRicciAt G x) /
        metricScalarAt G x ^ 2)) := by
  have hd := (scalar_jetsConverge hg).value.pow 2
  exact ⟨(scalar_laplacian_jetsConverge hg).value.div hd (pow_ne_zero _ hR),
    (ricci_norm_sq_jetsConverge hg).value.div hd (pow_ne_zero _ hR)⟩

end BryantLaw
