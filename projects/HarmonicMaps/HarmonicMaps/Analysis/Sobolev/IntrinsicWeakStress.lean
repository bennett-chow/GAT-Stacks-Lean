/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicQuadraticIntegrability
import DifferentialGeometry.Geometry.Operator.Divergence
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-!
# Intrinsic Sobolev energy and covariant stress

The specified gradient satisfies exactly the existing intrinsic W1p conditions.
The actual stress is integrable for every smooth compact source test.

Source: Chapter3, e:stationary_integrated. This establishes the analytic meaning
of that integral, not its equivalence with geometric domain first variations.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A specified representative of the existing intrinsic Sobolev gradient. -/
structure MemW1pIntrinsicWitness (g : SmoothRiemannianMetric I M)
    (p : ℝ≥0∞) (u : M → ℝ) where
  weakGrad : (x : M) → TangentSpace I x
  memLp_self : MemLp u p (riemannianVolumeMeasure I M g)
  hasWeakGrad : HasWeakRiemannianGradLp g u weakGrad
  memLp_grad : MemLp (fun x => Real.sqrt (g.inner x (weakGrad x) (weakGrad x))) p
    (riemannianVolumeMeasure I M g)

/-- Forgetting the specified gradient gives the existing intrinsic membership. -/
theorem MemW1pIntrinsicWitness.memW1pIntrinsicLp
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} {u : M → ℝ}
    (hu : MemW1pIntrinsicWitness g p u) : MemW1pIntrinsicLp g p u :=
  ⟨hu.memLp_self, hu.weakGrad, hu.hasWeakGrad, hu.memLp_grad⟩

/-- Specifying a gradient adds no hypothesis to intrinsic Sobolev membership. -/
theorem nonempty_memW1pIntrinsicWitness_iff
    (g : SmoothRiemannianMetric I M) (p : ℝ≥0∞) (u : M → ℝ) :
    Nonempty (MemW1pIntrinsicWitness g p u) ↔ MemW1pIntrinsicLp g p u := by
  constructor
  · rintro ⟨hu⟩
    exact hu.memW1pIntrinsicLp
  · rintro ⟨hu, G, hG, hGp⟩
    exact ⟨⟨G, hu, hG, hGp⟩⟩

variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- Actual intrinsic Dirichlet density, without a factor one half. -/
def weakIntrinsicEnergyDensity
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (x : M) : ℝ :=
  ∑ a, g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x)

/-- The actual metric energy density is nonnegative. -/
theorem weakIntrinsicEnergyDensity_nonneg
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (x : M) :
    0 ≤ weakIntrinsicEnergyDensity hu x :=
  Finset.sum_nonneg fun a _ => metric_inner_self_nonneg g x ((hu a).weakGrad x)

/-- The actual weak-gradient L2 condition gives finite intrinsic Dirichlet energy. -/
theorem integrable_weakIntrinsicEnergyDensity
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) :
    Integrable (weakIntrinsicEnergyDensity hu) (riemannianVolumeMeasure I M g) := by
  apply integrable_finsetSum
  intro a _
  have h := (hu a).memLp_grad.integrable_sq
  exact h.congr (Filter.Eventually.of_forall fun x =>
    Real.sq_sqrt (metric_inner_self_nonneg g x ((hu a).weakGrad x)))

/-- Covariant stress paired with the derivative of the actual test vector field. -/
def weakIntrinsicStressPairing
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  weakIntrinsicEnergyDensity hu x * divergence (LeviCivita g) X x -
    2 * ∑ a, g.inner x ((LeviCivita g) X x ((hu a).weakGrad x)) ((hu a).weakGrad x)

/-- The actual intrinsic weak stress is integrable for every compact smooth
source test. No integrability or measurability of the conclusion is assumed. -/
theorem integrable_weakIntrinsicStressPairing
    {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hXc : HasCompactSupport X) :
    Integrable (weakIntrinsicStressPairing hu X) (riemannianVolumeMeasure I M g) := by
  have he : Integrable (fun x => weakIntrinsicEnergyDensity hu x *
      divergence (LeviCivita g) X x) (riemannianVolumeMeasure I M g) := by
    have heLoc := (integrable_weakIntrinsicEnergyDensity hu).locallyIntegrable
    simpa only [smul_eq_mul] using
      heLoc.integrable_smul_right_of_hasCompactSupport
          (divergence_contMDiff (LeviCivita g)
            (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g) X).continuous
          (hasCompactSupport_divergence (LeviCivita g) X hXc)
  have hq : Integrable (fun x => ∑ a,
      g.inner x ((LeviCivita g) X x ((hu a).weakGrad x)) ((hu a).weakGrad x))
      (riemannianVolumeMeasure I M g) := by
    apply integrable_finsetSum
    intro a _
    exact ((hu a).hasWeakGrad.integrable_inner_cov_of_hasCompactSupport
      (hu a).memLp_grad (LeviCivita g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g) X hXc).congr
        (Eventually.of_forall fun x => g.symm x _ _)
  exact he.sub (hq.const_mul 2)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
