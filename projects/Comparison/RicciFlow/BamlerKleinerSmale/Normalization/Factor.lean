/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothEuclideanCoordinates
import RicciFlow.Geometry.Manifold.PositiveSmoothFunctions
import RicciFlow.Geometry.Integration.RiemannianMoments
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The positive scalar factor in spherical normalization

Actual smooth sphere coordinates define the positive factor
`sqrt (1 + ‖c‖²) - inner c ψ` and its logarithmic exponent. This lower calculus
requires neither a metric nor compactness or nonconstancy of the unit map.
-/

noncomputable section
open Set
open scoped Manifold ContDiff InnerProductSpace
open RoundThreeSphere

namespace SphericalNormalization

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Four genuine smooth coordinates whose actual Euclidean reconstruction is unit valued. -/
abbrev UnitCoordinates :=
  {ψ : Fin 4 → C^∞⟮𝓘(ℝ, E), M; ℝ⟯ // ∀ x, ‖SmoothMapTopology.toEuclidean ψ x‖ = 1}

/-- The literal unit and nonconstant coordinate domain used for strict minimization. -/
abbrev Coordinates :=
  {ψ : Fin 4 → C^∞⟮𝓘(ℝ, E), M; ℝ⟯ //
    (∀ x, ‖SmoothMapTopology.toEuclidean ψ x‖ = 1) ∧
      ∃ x y, SmoothMapTopology.toEuclidean ψ x ≠ SmoothMapTopology.toEuclidean ψ y}

variable {E M}

/-- Forget the nonconstancy witness while retaining the actual coordinate functions. -/
def Coordinates.toUnit (ψ : Coordinates E M) : UnitCoordinates E M := ⟨ψ.val, ψ.property.1⟩

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

/-- The actual smooth sphere map supplies its four smooth scalar coordinate functions. -/
def sphereCoordinates (f : C^∞⟮𝓘(ℝ, E), M; 𝓡 3, Carrier⟯) : UnitCoordinates E M := by
  let ψ : Fin 4 → C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := fun i =>
    ⟨fun x => ⟪EuclideanSpace.basisFun (Fin 4) ℝ i, (f x).val⟫_ℝ,
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)).contMDiff.comp
        (contMDiff_coe_sphere.comp f.contMDiff)⟩
  refine ⟨ψ, fun x => ?_⟩
  have he : SmoothMapTopology.toEuclidean ψ x = (f x).val := by
    ext i
    exact EuclideanSpace.basisFun_inner (Fin 4) ℝ (f x).val i
  rw [he]
  exact RoundThreeSphere.norm_inclusion (f x)

/-- Extracted smooth coordinates are the literal ambient coordinate values. -/
@[simp] theorem sphereCoordinates_apply (f : C^∞⟮𝓘(ℝ, E), M; 𝓡 3, Carrier⟯)
    (i : Fin 4) (x : M) : (sphereCoordinates f).val i x = (f x).val i :=
  EuclideanSpace.basisFun_inner (Fin 4) ℝ (f x).val i

/-- Reconstruction from an actual sphere map is its genuine Euclidean inclusion. -/
theorem toEuclidean_sphereCoordinates (f : C^∞⟮𝓘(ℝ, E), M; 𝓡 3, Carrier⟯) (x : M) :
    SmoothMapTopology.toEuclidean (sphereCoordinates f).val x = (f x).val := by
  ext i
  exact sphereCoordinates_apply f i x

/-- A genuine sphere diffeomorphism supplies nonconstant unit coordinates. -/
def coordinatesOfDiffeomorph (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier) : Coordinates E M := by
  refine ⟨(sphereCoordinates f.toContMDiffMap).val,
    (sphereCoordinates f.toContMDiffMap).property, ?_⟩
  obtain ⟨x, y, hxy⟩ := RoundThreeSphere.inclusion_nonconstant
  refine ⟨f.symm x, f.symm y, ?_⟩
  simp only [toEuclidean_sphereCoordinates]
  change (f (f.symm x)).val ≠ (f (f.symm y)).val
  simpa only [Diffeomorph.apply_symm_apply, RoundThreeSphere.inclusion,
    ContinuousMap.coe_mk] using hxy

private theorem radius_gap_pos (c : Ambient) : 0 < Real.sqrt (1 + ‖c‖ ^ 2) - ‖c‖ := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + ‖c‖ ^ 2 by positivity)
  have hn := Real.sqrt_nonneg (1 + ‖c‖ ^ 2)
  have hc := norm_nonneg c
  nlinarith

/-- The actual positive smooth factor with its pointwise positivity witness. -/
def factor (c : Ambient) (ψ : UnitCoordinates E M) : PositiveSmoothFunctions E M :=
  ⟨Real.sqrt (1 + ‖c‖ ^ 2) • 1 - SmoothMapTopology.pairing c ψ.val, fun x => by
    change 0 < Real.sqrt (1 + ‖c‖ ^ 2) * 1 - SmoothMapTopology.pairing c ψ.val x
    rw [mul_one, SmoothMapTopology.pairing_apply]
    have hi := real_inner_le_norm c (SmoothMapTopology.toEuclidean ψ.val x)
    rw [ψ.property x, mul_one] at hi
    exact lt_of_lt_of_le (radius_gap_pos c) (sub_le_sub_left hi _)⟩

/-- The bundled factor has exactly the normalization denominator as its value. -/
theorem factor_apply (c : Ambient) (ψ : UnitCoordinates E M) (x : M) :
    (factor c ψ).val x = Real.sqrt (1 + ‖c‖ ^ 2) -
      ⟪c, SmoothMapTopology.toEuclidean ψ.val x⟫_ℝ := by
  change Real.sqrt (1 + ‖c‖ ^ 2) * 1 - SmoothMapTopology.pairing c ψ.val x = _
  rw [mul_one, SmoothMapTopology.pairing_apply]

/-- A strictly positive constant lower bound holds at every point, without compactness. -/
theorem factor_lower_bound (c : Ambient) (ψ : UnitCoordinates E M) (x : M) :
    0 < Real.sqrt (1 + ‖c‖ ^ 2) - ‖c‖ ∧
      Real.sqrt (1 + ‖c‖ ^ 2) - ‖c‖ ≤ (factor c ψ).val x := by
  refine ⟨radius_gap_pos c, ?_⟩
  rw [factor_apply]
  have hi := real_inner_le_norm c (SmoothMapTopology.toEuclidean ψ.val x)
  rw [ψ.property x, mul_one] at hi
  exact sub_le_sub_left hi _

/-- At zero parameter the positive factor is the constant one function. -/
@[simp] theorem factor_zero (ψ : UnitCoordinates E M) :
    (factor 0 ψ).val = (1 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) := by
  ext x
  simp [factor_apply]

/-- The positive factor is jointly continuous in the full smooth-function subtype topology. -/
theorem continuous_factor : Continuous (fun z : Ambient × UnitCoordinates E M =>
    factor z.1 z.2) := by
  have hc : Continuous (fun z : Ambient × UnitCoordinates E M =>
      Real.sqrt (1 + ‖z.1‖ ^ 2) • (1 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) -
        SmoothMapTopology.pairing z.1 z.2.val) :=
    (((continuous_const.add (continuous_fst.norm.pow 2)).sqrt).smul continuous_const).sub
      (SmoothMapTopology.continuous_pairing.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  exact hc.subtype_mk _

/-- The actual logarithmic factor associated with a smooth exponent and unit coordinates. -/
def exponent (c : Ambient) (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : UnitCoordinates E M) :
    C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := η - PositiveSmoothFunctions.log (factor c ψ)

/-- The bundled exponent is the literal scalar normalization formula. -/
theorem exponent_apply (c : Ambient) (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (ψ : UnitCoordinates E M) (x : M) :
    exponent c η ψ x = η x - Real.log ((factor c ψ).val x) := rfl

/-- The exact exponential identity relates the geometric integral to the weighted objective. -/
theorem exp_neg_exponent (c : Ambient) (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (ψ : UnitCoordinates E M) (x : M) :
    Real.exp (-(exponent c η ψ x)) = Real.exp (-(η x)) * (factor c ψ).val x := by
  rw [exponent_apply, neg_sub, sub_eq_add_neg, Real.exp_add,
    Real.exp_log ((factor c ψ).property x), mul_comm]

/-- The zero-parameter exponent is the original smooth exponent. -/
@[simp] theorem exponent_zero (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : UnitCoordinates E M) :
    exponent 0 η ψ = η := by
  ext x
  simp [exponent_apply, factor_zero]

/-- The logarithmic normalization formula is jointly continuous in all compact smooth jets. -/
theorem continuous_exponent [FiniteDimensional ℝ E] :
    Continuous (fun z : Ambient × (C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × UnitCoordinates E M) =>
      exponent z.1 z.2.1 z.2.2) :=
  continuous_snd.fst.sub ((PositiveSmoothFunctions.continuous_log (E := E) (M := M)).comp
    (f := fun z : Ambient × (C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × UnitCoordinates E M) => factor z.1 z.2.2)
    ((continuous_factor (E := E) (M := M)).comp
      (f := fun z : Ambient × (C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × UnitCoordinates E M) => (z.1, z.2.2))
      (continuous_fst.prodMk continuous_snd.snd)))

end SphericalNormalization
