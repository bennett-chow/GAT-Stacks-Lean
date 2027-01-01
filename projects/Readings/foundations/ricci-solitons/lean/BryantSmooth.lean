/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.SmoothIsometry
import RicciFlow.Geometry.Metric.RicciSoliton.BryantAction

/-! # Joint smoothness of the rotation action at the Bryant tip

Each conclusion gives the unique faithful isometric action and smooth
local extensions in the ambient operator and point variables together.
The metric and analytic inputs are those of the two existence results.
-/

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry Module
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Pullback
open scoped Manifold ContDiff Topology
open RicciFlow.Geometry.BryantHomothety RicciFlow.Geometry.TipRotations

namespace RicciFlow.Geometry.BryantSmooth

open IsometryJet SmoothIsometry BryantAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M} {o : M}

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

-- BEGIN READER smooth_from_two
theorem smooth_from_two (sol : gradientRicciSoliton g f 0)
    (crit : gradFun g f o = 0) (only : ∀ x, gradFun g f x = 0 → x = o)
    (dim : finrank ℝ (TangentSpace I o) = 3)
    (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D T₂ Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y)
    (complete : RiemannianMetricComplete g) :
    ∃! ρ : rotations g o →* Equiv.Perm M, Lifts g o ρ ∧ Function.Injective ρ ∧
      Extends I (operator (S := rotations g o)) (fun Q x => ρ Q x) := by
  have dimE : finrank ℝ E = 3 := dim
  let : NeZero (finrank ℝ E) := ⟨by rw [dimE]; decide⟩
  obtain ⟨ρ, lift, unique⟩ := action_from_two sol crit only dim v t inj into complete
  exact ⟨ρ, ⟨lift, faithful lift, lifted_extension complete lift⟩,
    fun σ hσ => unique σ hσ.1⟩
-- END READER smooth_from_two

-- BEGIN READER smooth_of_scale
theorem smooth_of_scale (sol : gradientRicciSoliton g f 0)
    (crit : gradFun g f o = 0) (only : ∀ x, gradFun g f x = 0 → x = o)
    (pos : 0 < metricScalarAt g o) (dim : finrank ℝ (TangentSpace I o) = 3)
    (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D T₂ Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y)
    {W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {H₀ : pointwiseBilin (M := M) I} (ha : H₀ ∈ Y)
    (corr : ∀ x u w, H₀ x u w = lieDerivMetric g W x u w - g.inner x u w)
    (complete : RiemannianMetricComplete g) :
    ∃! ρ : rotations g o →* Equiv.Perm M, Lifts g o ρ ∧ Function.Injective ρ ∧
      Extends I (operator (S := rotations g o)) (fun Q x => ρ Q x) := by
  have dimE : finrank ℝ E = 3 := dim
  let : NeZero (finrank ℝ E) := ⟨by rw [dimE]; decide⟩
  obtain ⟨ρ, lift, unique⟩ := action_of_scale sol crit only pos dim v t inj into ha corr complete
  exact ⟨ρ, ⟨lift, faithful lift, lifted_extension complete lift⟩,
    fun σ hσ => unique σ hσ.1⟩
-- END READER smooth_of_scale

end RicciFlow.Geometry.BryantSmooth
