/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcotangent
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Two evaluations of the Jacobian and the canonical coefficient -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- The field determinant and every complex test Jacobian change by two images
of the same germ. A nonsingular test allows both the coordinate tuple and the
local Cartier equation to change in the pluricanonical density. -/
def nativeDiscPointJacRatio {X : Scheme.{0}} [IsIntegral X] (s : X ⟶ Sℂ) : Prop :=
  letI : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars s)).toAlgebra
  ∀ y : ptsℂ s,
    let x := y.val (IsLocalRing.closedPoint ℂ)
    let R := X.presheaf.stalk x
    let c := (X.presheaf.germ ⊤ x (by simp)).hom.comp (nativeDiscPointScalars s)
    let ι := algebraMap R X.functionField
    let ε := nativeDiscPointEvaluation y.val
    ∀ (n : ℕ) (Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField)),
    let Δ := fun t : Fin n → R =>
      Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (ι (t i)))
    ∀ t : Fin n → R, IsLocalRing.maximalIdeal R = Ideal.span (Set.range t) →
    ∀ u : Fin n → R, ∃ a : R, Δ u = ι a * Δ t ∧
      ∀ f : Fin n → R → ℂ,
        (∀ j v w, f j (v + w) = f j v + f j w) →
        (∀ j v w, f j (v * w) = ε v * f j w + ε w * f j v) →
        (∀ j z, f j (c z) = 0) →
        let J := fun g : Fin n → R => (Matrix.of fun i j => f j (g i)).det
        J u = ε a * J t ∧
        (J u ≠ 0 → IsUnit a ∧ J t ≠ 0 ∧
          ∀ (ℓ : ℕ) (d : X.functionField) (b v : R), IsUnit b → IsUnit v →
            ι v = (Δ t)⁻¹ ^ ℓ / d →
            ∃ w : R, IsUnit w ∧ ι w = (Δ u)⁻¹ ^ ℓ / (ι b * d) ∧
              ∀ w' : R, ι w' = (Δ u)⁻¹ ^ ℓ / (ι b * d) →
                ε v * J t ^ ℓ = ε b * (ε w' * J u ^ ℓ))

/-- Compare the canonical coefficients in the original local rings. -/
def nativeDiscMarkingPointjacratioContract : Prop :=
  ∀ {X : Scheme.{0}} [IsIntegral X] (s : X ⟶ Sℂ) [LocallyOfFiniteType s],
    nativeDiscPointJacRatio s

private lemma unit_change {R K : Type} [CommRing R] [Field K]
    (ι : R →+* K) (hi : Function.Injective ι) (ε : R →+* ℂ)
    {a : R} (ha : IsUnit a) {D₀ D₁ : K} {J₀ J₁ : ℂ}
    (hD : D₁ = ι a * D₀) (hJ : J₁ = ε a * J₀)
    (ℓ : ℕ) (d : K) (b v : R) (hb : IsUnit b) (hv : IsUnit v)
    (he : ι v = D₀⁻¹ ^ ℓ / d) :
    ∃ w : R, IsUnit w ∧ ι w = D₁⁻¹ ^ ℓ / (ι b * d) ∧
      ∀ w' : R, ι w' = D₁⁻¹ ^ ℓ / (ι b * d) →
        ε v * J₀ ^ ℓ = ε b * (ε w' * J₁ ^ ℓ) := by
  obtain ⟨k, hk⟩ := (hb.mul (ha.pow ℓ)).exists_right_inv
  have hki : ι k = (ι b * ι a ^ ℓ)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    simpa only [map_mul, map_pow, map_one] using congrArg ι hk
  have hw : ι (k * v) = D₁⁻¹ ^ ℓ / (ι b * d) := by
    rw [map_mul, hki, he, hD, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv,
      mul_inv, mul_pow, inv_pow]
    ring
  refine ⟨k * v, (isUnit_iff_exists_inv'.mpr ⟨_, hk⟩).mul hv, hw, ?_⟩
  intro w' hw'
  have hp : b * a ^ ℓ * w' = v := by rw [hi (hw'.trans hw.symm), ← mul_assoc, hk, one_mul]
  have hp' := congrArg ε hp
  rw [map_mul, map_mul, map_pow] at hp'
  rw [← hp', hJ, mul_pow]
  ring

private lemma field_det {K : Type} [Field K] [Algebra ℂ K] {n : ℕ}
    (Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K)) (v : Fin n → K) :
    Q.det (fun i => KaehlerDifferential.D ℂ K (v i)) =
      (Matrix.of fun i j => Q.repr (KaehlerDifferential.D ℂ K (v i)) j).det := by
  rw [Module.Basis.det_apply, ← Matrix.det_transpose]
  rfl

/-- Normalize the two Jacobians at the actual over-base point, using the
same change matrix even when the test has not yet been chosen. -/
theorem native_disc_marking_pointjacratio : nativeDiscMarkingPointjacratioContract := by
  intro X _ s _ y x R c ι ε n Q Δ t ht u
  have : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars s)).toAlgebra
  obtain ⟨A, _, hA⟩ := native_disc_marking_pointcotangent s y n t ht u
  let K := X.functionField
  have hι (z : ℂ) : ι (c z) = algebraMap ℂ K z :=
    X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial
      (nativeDiscPointScalars s z)
  let f := fun (j : Fin n) (r : R) => Q.repr (KaehlerDifferential.D ℂ K (ι r)) j
  have hD : Δ u = ι A.det * Δ t := by
    unfold Δ
    rw [field_det, field_det]
    apply hA ι f
    · intro j v w
      simp only [f, map_add, Finsupp.add_apply]
    · intro j v w
      simp only [f, map_mul, Derivation.leibniz, map_add, map_smul,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    · intro j z
      change Q.repr (KaehlerDifferential.D ℂ K (ι (c z))) j = 0
      rw [hι, Derivation.map_algebraMap, _root_.map_zero, Finsupp.zero_apply]
  refine ⟨A.det, hD, ?_⟩
  intro g hg hm hc J
  have hJ : J u = ε A.det * J t := hA ε g hg hm hc
  refine ⟨hJ, ?_⟩
  intro hn
  rw [hJ, mul_ne_zero_iff] at hn
  have : IsLocalHom ε := Scheme.isLocalHom_stalkClosedPointTo' y.val
  have ha := (isUnit_map_iff ε A.det).mp (isUnit_iff_ne_zero.mpr hn.1)
  exact ⟨ha, hn.2, unit_change ι (IsFractionRing.injective R K) ε ha hD hJ⟩

end DifferentialGeometry.PDE.RicciFlow
end
