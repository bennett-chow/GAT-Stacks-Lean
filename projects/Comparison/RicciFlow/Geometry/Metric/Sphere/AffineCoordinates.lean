/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapTopology
import RicciFlow.Geometry.Integration.RiemannianMoments
import DifferentialGeometry.Geometry.Metric.Sphere.Round.ProjectedConnectionLeviCivita

/-!
# Coefficients of affine functions on the actual round three-sphere

Finite evaluation maps extract the height coefficient of homogeneous linear
functions and the linear coefficient of affine functions. These maps are continuous
in the installed smooth topology on the existing bundled scalar functions.
-/

noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere Topology Filter

namespace SphereHessian

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

/-- The actual positive unit basis point of the three-sphere. -/
def basisPoint (i : Fin 4) : Carrier :=
  ⟨EuclideanSpace.basisFun (Fin 4) ℝ i, by simp⟩

/-- The actual antipodal unit basis point of the three-sphere. -/
def negativeBasisPoint (i : Fin 4) : Carrier :=
  ⟨-EuclideanSpace.basisFun (Fin 4) ℝ i, by simp⟩

/-- Four unit-basis evaluations, recovering a homogeneous height coefficient. -/
def heightCoefficient (f : C^∞⟮𝓡 3, Carrier; ℝ⟯) : Ambient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    (fun i => f (basisPoint i))

/-- Antisymmetric unit-basis evaluations, recovering the linear part of an affine function. -/
def coefficient (f : C^∞⟮𝓡 3, Carrier; ℝ⟯) : Ambient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
    (fun i => (f (basisPoint i) - f (negativeBasisPoint i)) / 2)

/-- The homogeneous extraction map has the literal basis evaluation coordinates. -/
theorem heightCoefficient_apply (f : C^∞⟮𝓡 3, Carrier; ℝ⟯) (i : Fin 4) :
    heightCoefficient f i = f (basisPoint i) := rfl

/-- The affine extraction map has the literal antisymmetric evaluation coordinates. -/
theorem coefficient_apply (f : C^∞⟮𝓡 3, Carrier; ℝ⟯) (i : Fin 4) :
    coefficient f i = (f (basisPoint i) - f (negativeBasisPoint i)) / 2 := rfl

/-- Pairing with a genuine positive basis point gives the corresponding coordinate. -/
theorem inner_basisPoint (b : Ambient) (i : Fin 4) : ⟪b, (basisPoint i).val⟫ = b i := by
  rw [real_inner_comm]
  exact EuclideanSpace.basisFun_inner (Fin 4) ℝ b i

/-- Pairing with a genuine antipodal basis point negates the corresponding coordinate. -/
theorem inner_negativeBasisPoint (b : Ambient) (i : Fin 4) :
    ⟪b, (negativeBasisPoint i).val⟫ = -b i := by
  change ⟪b, -(basisPoint i).val⟫ = _
  rw [inner_neg_right, inner_basisPoint]

/-- The antisymmetric evaluation map recovers the coefficient of every affine function. -/
theorem coefficient_affine (a : ℝ) (b : Ambient) (f : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hf : ∀ x : Carrier, f x = a + ⟪b, x.val⟫) : coefficient f = b := by
  ext i
  rw [coefficient_apply, hf, hf, inner_basisPoint, inner_negativeBasisPoint]
  ring

/-- Four positive basis evaluations recover the actual height coefficient. -/
theorem heightCoefficient_innerCoordFun (b : Ambient) :
    heightCoefficient (innerCoordFun (n := 3) b) = b := by
  ext i
  exact inner_basisPoint b i

/-- The affine extraction also recovers the actual height coefficient. -/
theorem coefficient_innerCoordFun (b : Ambient) :
    coefficient (innerCoordFun (n := 3) b) = b := by
  apply coefficient_affine 0 b
  intro x
  change ⟪b, x.val⟫ = 0 + ⟪b, x.val⟫
  rw [zero_add]

/-- Homogeneous coefficient extraction is continuous in the actual smooth topology. -/
theorem continuous_heightCoefficient : Continuous heightCoefficient := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  exact SmoothMapTopology.continuous_eval.comp (continuous_id.prodMk continuous_const)

/-- Affine coefficient extraction is continuous in the actual smooth topology. -/
theorem continuous_coefficient : Continuous coefficient := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  exact ((SmoothMapTopology.continuous_eval.comp
    (continuous_id.prodMk (continuous_const (y := basisPoint i)))).sub
    (SmoothMapTopology.continuous_eval.comp
      (continuous_id.prodMk (continuous_const (y := negativeBasisPoint i))))).div_const 2

/-- Continuous smooth families have continuous extracted homogeneous coefficients. -/
theorem continuous_heightCoefficient_of_continuous {P : Type*} [TopologicalSpace P]
    {f : P → C^∞⟮𝓡 3, Carrier; ℝ⟯} (hf : Continuous f) :
    Continuous (fun p => heightCoefficient (f p)) := continuous_heightCoefficient.comp hf

/-- Continuous smooth families have continuous extracted affine coefficients. -/
theorem continuous_coefficient_of_continuous {P : Type*} [TopologicalSpace P]
    {f : P → C^∞⟮𝓡 3, Carrier; ℝ⟯} (hf : Continuous f) :
    Continuous (fun p => coefficient (f p)) := continuous_coefficient.comp hf

/-- Homogeneous coefficient extraction preserves arbitrary smooth-function filter limits. -/
theorem tendsto_heightCoefficient {P : Type*} {l : Filter P}
    {f : P → C^∞⟮𝓡 3, Carrier; ℝ⟯} {f₀ : C^∞⟮𝓡 3, Carrier; ℝ⟯}
    (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun p => heightCoefficient (f p)) l (𝓝 (heightCoefficient f₀)) :=
  (continuous_heightCoefficient.tendsto f₀).comp hf

/-- Affine coefficient extraction preserves arbitrary smooth-function filter limits. -/
theorem tendsto_coefficient {P : Type*} {l : Filter P}
    {f : P → C^∞⟮𝓡 3, Carrier; ℝ⟯} {f₀ : C^∞⟮𝓡 3, Carrier; ℝ⟯}
    (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun p => coefficient (f p)) l (𝓝 (coefficient f₀)) :=
  (continuous_coefficient.tendsto f₀).comp hf

end SphereHessian
