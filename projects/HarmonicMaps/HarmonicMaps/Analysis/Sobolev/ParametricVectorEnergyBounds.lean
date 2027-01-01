/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.ParametricH1
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import HarmonicMaps.Analysis.Sobolev.ParametricH1Bounds
import HarmonicMaps.Analysis.Sobolev.IntrinsicWeakStress

/-! # Finite-target coordinate energy with the original gradients

The actual DeGiorgi weak Dirichlet density is compared with the original
sum of intrinsic component energies, with no target-component factor.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual finite-target weak energy transports with the same sharp scalar
constant, without a source-dimension or target-component multiplier. -/
theorem integral_parametric_weakEnergyDensity_le
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (x : M) → TangentSpace I x}
    (hG : ∀ a, HasWeakRiemannianGradLp g (fun x => u x a) (G a))
    (hu : ∀ a, MemLp (fun x => u x a) 2 (riemannianVolumeMeasure I M g))
    (hGn : ∀ a, MemLp (fun x => Real.sqrt (g.inner x (G a x) (G a x))) 2
      (riemannianVolumeMeasure I M g))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (EuclideanSpace ℝ (Fin d)) M ∞)
    {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β)
    (hJ : ∀ z ∈ Ψ.source, c ≤ orthonormalParamDensity g Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) z)
    (hA : ∀ z ∈ Ψ.source, ∀ (w : EuclideanSpace ℝ (Fin d)), Real.sqrt (g.inner (Ψ z)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I Ψ z w)) ≤ β * ‖w‖)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hSs : S ⊆ Ψ.source) :
    let hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source :=
      fun a => (hG a).parametricMemH1WitnessOfBounds (hu a) (hGn a) Ψ hc hJ hA
    (∫ z in S, DeGiorgi.weakEnergyDensity hv z) ≤
      β ^ 2 / c * (∫ q in Ψ '' S, ∑ a, g.inner q (G a q) (G a q)
        ∂riemannianVolumeMeasure I M g) := by
  intro hv
  have hcoord (a : Fin n) : IntegrableOn (fun z => ‖(hv a).weakGrad z‖ ^ 2) S :=
    (hv a).weakGrad_memLp.norm.integrable_sq.mono_measure
      (Measure.restrict_mono hSs le_rfl)
  have he (a : Fin n) : IntegrableOn (fun q => g.inner q (G a q) (G a q))
      (Ψ '' S) (riemannianVolumeMeasure I M g) := by
    apply (hGn a).integrable_sq.integrableOn.congr
    exact Filter.Eventually.of_forall fun q => Real.sq_sqrt (metric_inner_self_nonneg g q (G a q))
  simp_rw [DeGiorgi.weakEnergyDensity_eq_sum_norm_weakGrad]
  rw [integral_finsetSum _ (fun a _ => hcoord a),
    integral_finsetSum _ (fun a _ => he a), Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ =>
    (hG a).parametricMemH1WitnessOfBounds_energy_le (hu a) (hGn a) Ψ hc hβ hJ hA hS hSs

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The energy of any retained witness of the actual pullback map satisfies
the same sharp coordinate-to-intrinsic bound, with no dimension multiplier. -/
theorem integral_parametric_weakEnergyDensity_le_of_witness
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun q => u q a))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source)
    {c β : ℝ} (hc : 0 < c) (hβ : 0 ≤ β)
    (hJ : ∀ z ∈ Ψ.source, c ≤ orthonormalParamDensity g Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) z)
    (hA : ∀ z ∈ Ψ.source, ∀ w : E,
      Real.sqrt (g.inner (Ψ z) (mfderiv 𝓘(ℝ, E) I Ψ z w)
        (mfderiv 𝓘(ℝ, E) I Ψ z w)) ≤ β * ‖w‖)
    {S : Set E} (hS : MeasurableSet S) (hSs : S ⊆ Ψ.source) :
    (∫ z in S, DeGiorgi.weakEnergyDensity hv z) ≤
      β ^ 2 / c * (∫ q in Ψ '' S, weakIntrinsicEnergyDensity hu q
        ∂riemannianVolumeMeasure I M g) := by
  let hv₀ : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source :=
    fun a => (hu a).hasWeakGrad.parametricMemH1WitnessOfBounds
      (hu a).memLp_self (hu a).memLp_grad Ψ hc hJ hA
  have heq := DeGiorgi.weakEnergyDensity_ae_eq Ψ.open_source hv hv₀
    (Filter.Eventually.of_forall fun _ => rfl)
  have heqS : (∫ z in S, DeGiorgi.weakEnergyDensity hv z) =
      ∫ z in S, DeGiorgi.weakEnergyDensity hv₀ z :=
    integral_congr_ae (heq.filter_mono (ae_mono (Measure.restrict_mono hSs le_rfl)))
  rw [heqS]
  exact integral_parametric_weakEnergyDensity_le (fun a => (hu a).hasWeakGrad)
    (fun a => (hu a).memLp_self) (fun a => (hu a).memLp_grad) Ψ hc hβ hJ hA hS hSs

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
