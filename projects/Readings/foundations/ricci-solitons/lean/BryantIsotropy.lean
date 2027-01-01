/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.AxisAngle
import RicciFlow.Geometry.Metric.RicciSoliton.KillingBracket

/-! # Prescribe the differential of an isometry at the Bryant tip

A rotation is specified by metric preservation and determinant one. The
angle is chosen separately for each rotation. No continuous choice of a
logarithm or group action is assumed.
-/

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry Module
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Pullback
open scoped Manifold ContDiff Topology
open RicciFlow.Geometry.BryantHomothety RicciFlow.Geometry.TipRotations

namespace RicciFlow.Geometry.BryantIsotropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M} {o : M}

omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
-- BEGIN READER tangent_log
theorem tangent_log (dim : finrank ℝ (TangentSpace I o) = 3)
    (Q : Module.End ℝ (TangentSpace I o))
    (iso : ∀ x y, g.inner o (Q x) (Q y) = g.inner o x y)
    (det : LinearMap.det Q = 1) :
    ∃ A : Module.End ℝ (TangentSpace I o),
      (∀ x y, g.inner o (A x) y + g.inner o (A y) x = 0) ∧
      NormedSpace.exp (LinearMap.toContinuousLinearMap A) =
        LinearMap.toContinuousLinearMap Q := by
  let m := g.toRiemannianMetric
  let cd := m.toCore o
  let nag : NormedAddCommGroup (TangentSpace I o) :=
    cd.toNormedAddCommGroupOfTopology (m.continuousAt o) (m.isVonNBounded o)
  let ips : InnerProductSpace ℝ (TangentSpace I o) :=
    InnerProductSpace.ofCoreOfTopology cd (m.continuousAt o) (m.isVonNBounded o)
  obtain ⟨A, skew, eq⟩ := AxisAngle.exists_skew_exp dim Q iso det
  refine ⟨A, skew, ?_⟩
  exact eq
-- END READER tangent_log

omit [BoundarylessManifold I M] in
-- BEGIN READER lift_rotation
theorem lift_rotation (dim : finrank ℝ (TangentSpace I o) = 3)
    (realizeAll : ∀ A : Module.End ℝ (TangentSpace I o),
      (∀ x y, g.inner o (A x) y + g.inner o (A y) x = 0) → Realized g o A)
    (Q : Module.End ℝ (TangentSpace I o))
    (iso : ∀ x y, g.inner o (Q x) (Q y) = g.inner o x y)
    (det : LinearMap.det Q = 1) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, Diffeomorph.pullbackMetric g φ = g ∧
      ∃ h : φ o = o, FixedPointFlow.differential φ h = LinearMap.toContinuousLinearMap Q := by
  obtain ⟨A, skew, eq⟩ := tangent_log (g := g) dim Q iso det
  obtain ⟨φ, metric, fixed, diff⟩ := time_one (realizeAll A skew)
  exact ⟨φ, metric, fixed, diff.trans eq⟩
-- END READER lift_rotation

omit [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
private theorem frame (g : SmoothRiemannianMetric I M) (dim : finrank ℝ (TangentSpace I o) = 3) :
    ∃ b : Basis (Fin 3) ℝ (TangentSpace I o),
      ∀ i j, g.inner o (b i) (b j) = if i = j then 1 else 0 := by
  let m := g.toRiemannianMetric
  let cd := m.toCore o
  let nag : NormedAddCommGroup (TangentSpace I o) :=
    cd.toNormedAddCommGroupOfTopology (m.continuousAt o) (m.isVonNBounded o)
  let ips : InnerProductSpace ℝ (TangentSpace I o) :=
    InnerProductSpace.ofCoreOfTopology cd (m.continuousAt o) (m.isVonNBounded o)
  let b := (stdOrthonormalBasis ℝ (TangentSpace I o)).reindex (finCongr dim)
  exact ⟨b.toBasis, fun i j => b.inner_eq_ite i j⟩

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.BryantRotations

variable [ConnectedSpace M] [SigmaCompactSpace M] {f : C^∞⟮I, M; ℝ⟯}

variable {S U B G : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {T : ℕ → S →L[ℝ] S} {C D : ℝ} {P : ℕ → S →L[ℝ] U} {J : ℕ → U →ₗ[ℝ] S}
  {T₂ : ℕ → B →ₗ[ℝ] G} {Y : Submodule ℝ (pointwiseBilin (M := M) I)}
  {R : Y →ₗ[ℝ] (ℕ → B)}
  {F : RicciFlow.Geometry.CountingFields.traces T →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}

-- BEGIN READER isometry_from_two
theorem isometry_from_two (sol : gradientRicciSoliton g f 0)
    (crit : gradFun g f o = 0) (only : ∀ x, gradFun g f x = 0 → x = o)
    (dim : finrank ℝ (TangentSpace I o) = 3)
    (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D T₂ Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y)
    (complete : RiemannianMetricComplete g)
    (Q : Module.End ℝ (TangentSpace I o))
    (iso : ∀ x y, g.inner o (Q x) (Q y) = g.inner o x y)
    (det : LinearMap.det Q = 1) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, Diffeomorph.pullbackMetric g φ = g ∧
      ∃ h : φ o = o, FixedPointFlow.differential φ h = LinearMap.toContinuousLinearMap Q := by
  obtain ⟨b, orth⟩ := frame g dim
  exact lift_rotation dim
    (KillingBracket.rotations_from_two sol crit only b v t inj into complete orth) Q iso det
-- END READER isometry_from_two

-- BEGIN READER isometry_of_scale
theorem isometry_of_scale (sol : gradientRicciSoliton g f 0)
    (crit : gradFun g f o = 0) (only : ∀ x, gradFun g f x = 0 → x = o)
    (pos : 0 < metricScalarAt g o) (dim : finrank ℝ (TangentSpace I o) = 3)
    (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D T₂ Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y)
    {W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {H₀ : pointwiseBilin (M := M) I} (ha : H₀ ∈ Y)
    (corr : ∀ x u w, H₀ x u w = lieDerivMetric g W x u w - g.inner x u w)
    (complete : RiemannianMetricComplete g)
    (Q : Module.End ℝ (TangentSpace I o))
    (iso : ∀ x y, g.inner o (Q x) (Q y) = g.inner o x y)
    (det : LinearMap.det Q = 1) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, Diffeomorph.pullbackMetric g φ = g ∧
      ∃ h : φ o = o, FixedPointFlow.differential φ h = LinearMap.toContinuousLinearMap Q := by
  let b := finBasisOfFinrankEq ℝ (TangentSpace I o) dim
  exact lift_rotation dim
    (rotations_of_scale sol crit only pos b v t inj into ha corr complete) Q iso det
-- END READER isometry_of_scale

end RicciFlow.Geometry.BryantIsotropy
