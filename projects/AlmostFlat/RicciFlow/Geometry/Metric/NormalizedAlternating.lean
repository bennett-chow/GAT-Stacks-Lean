/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.BundleAlternating
import DifferentialGeometry.Geometry.Metric.BundlePullback
import DifferentialGeometry.Bundle.PartialMfderiv.Basic

/-!
# The exterior-normalized metric on alternating covectors

The existing `alternatingRiemannianMetric` sums over all ordered argument tuples.
It is `k!` times the usual exterior-power metric in degree `k`. We construct the
normalized positive metric by pulling back the actual exterior-power inner
product through the musical equivalence, and prove its exact comparison with
the existing bundle metric. Its smoothness follows from that constant scaling.

This is an explicit bundle metric. It does not replace the existing operator norm
on continuous alternating maps, or identify that norm with a Hilbert–Schmidt norm.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Bundle

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (V : B → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- The positive metric on alternating covectors with the usual `1/k!`
normalization of the ordered-slot coefficient pairing. -/
def normalizedAlternatingRiemannianMetric (k : ℕ) :
    RiemannianMetric (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  exact (RiemannianMetric.ofInnerProductSpace (fun x => ⋀[ℝ]^k (V x))).pullback id
    (fun x => (exteriorPower.musicalEquiv (E := V x) k).symm)

/-- The normalized pairing is exactly the ordinary exterior-power inner product. -/
theorem normalizedAlternatingRiemannianMetric_inner_exterior
    (k : ℕ) (x : B) (a b : V x [⋀^Fin k]→L[ℝ] ℝ) :
    letI : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
    (normalizedAlternatingRiemannianMetric (F := F) V k).inner x a b =
      inner ℝ ((exteriorPower.musicalEquiv k).symm a)
        ((exteriorPower.musicalEquiv k).symm b) := rfl

/-- Exact normalization relative to the already available ordered-slot metric. -/
theorem normalizedAlternatingRiemannianMetric_inner
    (k : ℕ) (x : B) (a b : V x [⋀^Fin k]→L[ℝ] ℝ) :
    (normalizedAlternatingRiemannianMetric (F := F) V k).inner x a b =
      (k.factorial : ℝ)⁻¹ * (alternatingRiemannianMetric (F := F) V k).inner x a b := by
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  rw [normalizedAlternatingRiemannianMetric_inner_exterior,
    alternatingRiemannianMetric_inner_eq_factorial_mul_exterior_inner]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), one_mul]

/-- The normalized metric sums coefficients over all ordered tuples with weight `1/k!`. -/
theorem normalizedAlternatingRiemannianMetric_inner_eq_sum {ι : Type*} [Fintype ι]
    (k : ℕ) (x : B) (e : OrthonormalBasis ι ℝ (V x))
    (a b : V x [⋀^Fin k]→L[ℝ] ℝ) :
    (normalizedAlternatingRiemannianMetric (F := F) V k).inner x a b =
      (k.factorial : ℝ)⁻¹ *
        ∑ j : Fin k → ι, a (fun i => e (j i)) * b (fun i => e (j i)) := by
  rw [normalizedAlternatingRiemannianMetric_inner,
    alternatingRiemannianMetric_inner_eq_sum V k x e]

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB B] {n : ℕ∞ω} [ContMDiffVectorBundle n F V IB]
  [IsContMDiffRiemannianBundle IB n F V]

/-- The exterior-normalized metric has the smoothness of the original metric. -/
theorem contMDiff_normalizedAlternatingRiemannianMetric_inner (k : ℕ) :
    ContMDiff IB (IB.prod 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
        (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)) n
      (fun x => (⟨x, (normalizedAlternatingRiemannianMetric (F := F) V k).inner x⟩ :
        TotalSpace ((F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
          (fun x => (V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (V x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ))) := by
  have h := (contMDiff_alternatingRiemannianMetric_inner (IB := IB) (n := n)
    (F := F) V k).const_smul_section
      (F := (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (a := (k.factorial : ℝ)⁻¹)
  exact h.congr fun x => by
    apply TotalSpace.mk_inj.mpr
    ext a b
    exact normalizedAlternatingRiemannianMetric_inner (F := F) V k x a b

/-- The normalized metric, bundled with its actual smoothness proof. -/
def normalizedAlternatingContMDiffRiemannianMetric (k : ℕ) :
    ContMDiffRiemannianMetric IB n (F [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial B ℝ)) where
  inner := (normalizedAlternatingRiemannianMetric V k).inner
  symm := (normalizedAlternatingRiemannianMetric V k).symm
  pos := (normalizedAlternatingRiemannianMetric V k).pos
  isVonNBounded := (normalizedAlternatingRiemannianMetric V k).isVonNBounded
  contMDiff := contMDiff_normalizedAlternatingRiemannianMetric_inner V k

@[simp]
theorem normalizedAlternatingContMDiffRiemannianMetric_toRiemannianMetric (k : ℕ) :
    (normalizedAlternatingContMDiffRiemannianMetric (IB := IB) (n := n) (F := F)
      V k).toRiemannianMetric = normalizedAlternatingRiemannianMetric V k := rfl

end Bundle
