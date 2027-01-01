/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicWeakGradientUniqueness
import HarmonicMaps.Analysis.Sobolev.IntrinsicStressTests
import HarmonicMaps.Geometry.Riemannian.MetricPairings

/-!
# Intrinsic weak domain stationarity and local virial estimates

Source: Chapter1, def 1.2 11252024 and eq: 1.13 01302025. The universal
covariant stress equation is imposed on the actual domain manifold. The
orthonormal contraction retains the same component gradients and metric.
Weak gradients, energy, stress and stationarity are unchanged a.e. when the
Sobolev representative changes. Local potential tests give the integrated
identity and dimension-plus-two virial error.

Identifying an embedded target map on an original open source ball, and
proving equivalence with geometric domain criticality, remain separate.
No distance potential, uniform normal-ball radius or radial monotonicity is
claimed here.
-/

section
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- The book's orthonormal stress-tensor contraction equals the invariant
weak stress of the same component gradients. -/
theorem weakIntrinsicStressPairing_eq_sum_orthonormal
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (X : (x : M) → TangentSpace I x) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) :
    weakIntrinsicStressPairing hu X x =
      ∑ i, ∑ j, (weakIntrinsicEnergyDensity hu x * g.inner x (B i) (B j) -
        2 * ∑ a, g.inner x ((hu a).weakGrad x) (B i) *
          g.inner x ((hu a).weakGrad x) (B j)) *
        g.inner x ((LeviCivita g) X x (B i)) (B j) := by
  exact (Tensor0SBundle.sum_orthonormal_stress_contraction g x B hB
    (fun a => (hu a).weakGrad x) (weakIntrinsicEnergyDensity hu x)
    ((LeviCivita g) X x).toLinearMap).symm

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end

section
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The specified intrinsic gradient is independent a.e. of the Sobolev representative. -/
theorem MemW1pIntrinsicWitness.weakGrad_ae_eq_of_ae_eq
    {g : SmoothRiemannianMetric I M} {u v : M → ℝ}
    (hu : MemW1pIntrinsicWitness g 2 u) (hv : MemW1pIntrinsicWitness g 2 v)
    (huv : u =ᵐ[riemannianVolumeMeasure I M g] v) :
    hu.weakGrad =ᵐ[riemannianVolumeMeasure I M g] hv.weakGrad := by
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  exact (hu.hasWeakGrad.congr_ae huv).ae_eq_of_locallyIntegrable hv.hasWeakGrad
    (hu.memLp_grad.locallyIntegrable (by norm_num))
    (hv.memLp_grad.locallyIntegrable (by norm_num))

variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u v : M → Fin n → ℝ}

/-- Actual metric energy depends only on the a.e. Sobolev map. -/
theorem weakIntrinsicEnergyDensity_ae_eq
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (hv : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => v x a))
    (huv : u =ᵐ[riemannianVolumeMeasure I M g] v) :
    weakIntrinsicEnergyDensity hu =ᵐ[riemannianVolumeMeasure I M g]
      weakIntrinsicEnergyDensity hv := by
  have hG : ∀ᵐ x ∂riemannianVolumeMeasure I M g, ∀ a,
      (hu a).weakGrad x = (hv a).weakGrad x :=
    ae_all_iff.mpr (fun a => (hu a).weakGrad_ae_eq_of_ae_eq (hv a)
      (huv.mono fun x hx => congrFun hx a))
  filter_upwards [hG] with x hx
  simp only [weakIntrinsicEnergyDensity, hx]

/-- Covariant weak stress depends only on the a.e. Sobolev map. -/
theorem weakIntrinsicStressPairing_ae_eq
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a))
    (hv : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => v x a))
    (huv : u =ᵐ[riemannianVolumeMeasure I M g] v)
    (X : (x : M) → TangentSpace I x) :
    weakIntrinsicStressPairing hu X =ᵐ[riemannianVolumeMeasure I M g]
      weakIntrinsicStressPairing hv X := by
  have hG : ∀ᵐ x ∂riemannianVolumeMeasure I M g, ∀ a,
      (hu a).weakGrad x = (hv a).weakGrad x :=
    ae_all_iff.mpr (fun a => (hu a).weakGrad_ae_eq_of_ae_eq (hv a)
      (huv.mono fun x hx => congrFun hx a))
  filter_upwards [hG, weakIntrinsicEnergyDensity_ae_eq hu hv huv] with x hx he
  simp only [weakIntrinsicStressPairing, he, hx]

/-- Distributional domain stationarity for the actual intrinsic map and volume. -/
def IsIntrinsicDomainStationary
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) : Prop :=
  ∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, HasCompactSupport X →
    (∫ x, weakIntrinsicStressPairing hu X x ∂riemannianVolumeMeasure I M g) = 0

/-- Intrinsic domain stationarity is a property of the a.e. Sobolev map. -/
theorem IsIntrinsicDomainStationary.congr_ae
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    {hv : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => v x a)}
    (h : IsIntrinsicDomainStationary hu)
    (huv : u =ᵐ[riemannianVolumeMeasure I M g] v) : IsIntrinsicDomainStationary hv := by
  intro X hX
  rw [← integral_congr_ae (weakIntrinsicStressPairing_ae_eq hu hv huv X)]
  exact h X hX

variable [I.Boundaryless]

/-- The actual compact local-potential field gives the integrated virial identity. -/
theorem IsIntrinsicDomainStationary.integral_weighted_gradient
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu)
    {η f : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) ∞ η) (hηc : HasCompactSupport η)
    {U : Set M} (hU : IsOpen U) (hηU : tsupport η ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) :
    let F := fun x =>
      η x * (weakIntrinsicEnergyDensity hu x * laplacian (LeviCivita g) g f x -
        2 * ∑ a, hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x)) +
      mvfderiv I η x (gradFun g f x) * weakIntrinsicEnergyDensity hu x -
        2 * ∑ a, mvfderiv I η x ((hu a).weakGrad x) *
          mvfderiv I f x ((hu a).weakGrad x)
    Integrable F (riemannianVolumeMeasure I M g) ∧
      (∫ x, F x ∂riemannianVolumeMeasure I M g) = 0 := by
  obtain ⟨X, hXc, _, _, heq⟩ := exists_compact_weightedGradientTest hu hη hηc hU hηU hf
  dsimp only
  constructor
  · exact (integrable_weakIntrinsicStressPairing hu X hXc).congr
      (Eventually.of_forall heq)
  · rw [← h X hXc]
    exact integral_congr_ae (Eventually.of_forall fun x => (heq x).symm)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end

section
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- Weak domain stationarity bounds the local virial integral by the exact
Hessian error coefficient, source dimension plus two. -/
theorem IsIntrinsicDomainStationary.abs_integral_virial_le
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu)
    {η f : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) ∞ η) (hηc : HasCompactSupport η)
    {U : Set M} (hU : IsOpen U) (hηU : tsupport η ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) {ε : ℝ}
    (herr : ∀ x ∈ tsupport η, ∀ v : TangentSpace I x,
      |hessFun g f x v v - g.inner x v v| ≤ ε * g.inner x v v) :
    let V := fun x =>
      (((Module.finrank ℝ E : ℝ) - 2) * η x + mvfderiv I η x (gradFun g f x)) *
          weakIntrinsicEnergyDensity hu x -
        2 * ∑ a, mvfderiv I η x ((hu a).weakGrad x) *
          mvfderiv I f x ((hu a).weakGrad x)
    Integrable V (riemannianVolumeMeasure I M g) ∧
      |∫ x, V x ∂riemannianVolumeMeasure I M g| ≤
        ((Module.finrank ℝ E : ℝ) + 2) * ε *
          ∫ x, |η x| * weakIntrinsicEnergyDensity hu x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨hFi, hF0⟩ := h.integral_weighted_gradient hη hηc hU hηU hf
  obtain ⟨hBi, hBbound⟩ := abs_integral_weakIntrinsicStress_hessian_error_le
    hu hη.continuous hηc hU hηU hf herr
  dsimp only at hFi hF0 hBi hBbound ⊢
  have heq (x : M) :
      (η x * (weakIntrinsicEnergyDensity hu x * laplacian (LeviCivita g) g f x -
          2 * ∑ a, hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x)) +
        mvfderiv I η x (gradFun g f x) * weakIntrinsicEnergyDensity hu x -
          2 * ∑ a, mvfderiv I η x ((hu a).weakGrad x) *
            mvfderiv I f x ((hu a).weakGrad x)) -
      η x * (weakIntrinsicEnergyDensity hu x *
          (laplacian (LeviCivita g) g f x - (Module.finrank ℝ E : ℝ)) -
        2 * ∑ a, (hessFun g f x ((hu a).weakGrad x) ((hu a).weakGrad x) -
          g.inner x ((hu a).weakGrad x) ((hu a).weakGrad x))) =
      (((Module.finrank ℝ E : ℝ) - 2) * η x + mvfderiv I η x (gradFun g f x)) *
          weakIntrinsicEnergyDensity hu x -
        2 * ∑ a, mvfderiv I η x ((hu a).weakGrad x) *
          mvfderiv I f x ((hu a).weakGrad x) := by
    rw [Finset.sum_sub_distrib]
    change _ - η x * (_ - 2 * (_ - weakIntrinsicEnergyDensity hu x)) = _
    ring
  refine ⟨(hFi.sub hBi).congr (Eventually.of_forall heq), ?_⟩
  have hint := integral_congr_ae (μ := riemannianVolumeMeasure I M g)
    (Eventually.of_forall heq)
  rw [integral_sub hFi hBi, hF0, zero_sub] at hint
  rw [← hint, abs_neg]
  exact hBbound

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
