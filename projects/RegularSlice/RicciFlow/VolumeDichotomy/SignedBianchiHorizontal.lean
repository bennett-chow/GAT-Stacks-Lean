/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiProduct
import RicciFlow.VolumeDichotomy.SignedBianchiMetric
import RicciFlow.VolumeDichotomy.SignedAxialGlobalLineDivergence

/-! # The horizontal Bianchi row, retaining the radial acceleration -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On a test vector perpendicular to the line, scalar differentiation and
the Hn term vanish, leaving the genuine weighted acceleration. -/
theorem bianchi_weighted_line_divergence_horizontal
    (g : SmoothRiemannianMetric I M) (n : SmoothTangentField (I := I) (M := M))
    (φ : C^∞⟮I, M; ℝ⟯) (x : M) (V : TangentSpace I x)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hh : g.inner x (n x) V = 0) :
    covDiv0SField g (tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff
      (bianchiLineTensor g n)) x ![V] =
      φ x * g.inner x (projectedEvolutionFieldDerivative g n n x) V := by
  rw [bianchi_scalar_tensor_divergence_of_test_annihilation g (bianchiLineTensor g n)
    φ x V b ho (by intro U; simp only [bianchiLineTensor_apply, hh, mul_zero]),
    axial_line_tensor_divergence g n x b ho V, hh, mul_zero, add_zero]

/-- Full ambient divergence of the lower-plane mean. The radial acceleration
is present because P0 is the ambient extension by zero. -/
theorem bianchi_weighted_lower_plane_divergence_horizontal
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (φ : C^∞⟮I, M; ℝ⟯)
    (x : M) (V : TangentSpace I x)
    (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : g.inner x (ν x) V = 0) (hn : g.inner x (n x) V = 0) :
    covDiv0SField g (tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff
      (bianchiLowerPlaneTensor g ν n)) x ![V] =
      mvfderiv I φ x V - φ x * g.inner x (projectedEvolutionFieldDerivative g ν ν x) V -
        φ x * g.inner x (projectedEvolutionFieldDerivative g n n x) V := by
  have ht : tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff
      (bianchiLowerPlaneTensor g ν n) =
      tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff (metricTensorField g) -
      tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff (bianchiLineTensor g ν) -
      tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff (bianchiLineTensor g n) := by
    apply DFunLike.ext
    intro y
    apply tensor0SSpace_ext 2 y
    intro v
    simp [bianchiLowerPlaneTensor, tensor0SField_smulByFun_apply,
      mul_sub]
  rw [ht, covDiv0SField_sub, covDiv0SField_sub]
  change covDiv0SField g (tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff
      (metricTensorField g)) x ![V] -
    covDiv0SField g (tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff
      (bianchiLineTensor g ν)) x ![V] -
    covDiv0SField g (tensor0SFieldSmulByFun ∞ (φ : M → ℝ) φ.contMDiff
      (bianchiLineTensor g n)) x ![V] = _
  rw [bianchi_metric_scalar_divergence,
    bianchi_weighted_line_divergence_horizontal g ν φ x V basis ho hν,
    bianchi_weighted_line_divergence_horizontal g n φ x V basis ho hn]

/-- Exact second Bianchi row. There is no discarded radial contribution and
no assumption about precisely the desired divergence contraction. -/
theorem signedPlaneTensor_horizontal_bianchi
    (g : SmoothRiemannianMetric I M)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b : C^∞⟮I, M; ℝ⟯)
    (x : M) (V : TangentSpace I x)
    (basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : g.inner x (ν x) V = 0) (hn : g.inner x (n x) V = 0) :
    (w x - b x / 2) * g.inner x (projectedEvolutionFieldDerivative g n n x) V =
      -mvfderiv I (fun y => b y / 2) x V -
      covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![V] +
      covDiv0SField g (signedPlaneTensor g ν) x ![V] +
      (b x / 2) * g.inner x (projectedEvolutionFieldDerivative g ν ν x) V := by
  let p : C^∞⟮I, M; ℝ⟯ := ⟨fun y => b y / 2,b.contMDiff.div_const 2⟩
  have hc : covDiv0SField g (bianchiCenteredLowerTensor g ν n w b) x ![V] =
      covDiv0SField g (signedPlaneTensor g ν) x ![V] -
      w x * g.inner x (projectedEvolutionFieldDerivative g n n x) V -
      (mvfderiv I p x V - p x *
        g.inner x (projectedEvolutionFieldDerivative g ν ν x) V - p x *
        g.inner x (projectedEvolutionFieldDerivative g n n x) V) := by
    unfold bianchiCenteredLowerTensor
    rw [covDiv0SField_sub, covDiv0SField_sub]
    change covDiv0SField g (signedPlaneTensor g ν) x ![V] -
      covDiv0SField g (tensor0SFieldSmulByFun ∞ (w : M → ℝ) w.contMDiff
        (bianchiLineTensor g n)) x ![V] -
      covDiv0SField g (tensor0SFieldSmulByFun ∞ (p : M → ℝ) p.contMDiff
        (bianchiLowerPlaneTensor g ν n)) x ![V] = _
    rw [bianchi_weighted_line_divergence_horizontal g n w x V basis ho hn]
    rw [bianchi_weighted_lower_plane_divergence_horizontal g ν n p x V basis ho hν hn]
  change (w x - p x) * _ = -mvfderiv I p x V - _ + _ + p x * _
  linarith only [hc]

end RicciFlow.VolumeDichotomy
