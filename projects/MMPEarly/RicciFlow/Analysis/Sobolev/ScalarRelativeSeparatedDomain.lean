/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeDistanceDomain
import RicciFlow.Geometry.Metric.IntrinsicSupport

/-!
# Intrinsically separated scalars in the native relative H¹ domain

A positive native Riemannian distance gap between the raw scalar support and an
open set's complement places the topological support inside that set. Under finite
actual Riemannian volume and smooth compact cutoffs in [0,1] converging pointwise
to 1 with vanishing actual gradient energy, bounded intrinsic Lipschitz scalars
have supported compact smooth approximants and a unique native relative H¹ limit,
retaining the canonical gradient and energy.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A bounded intrinsic Lipschitz scalar whose raw support has positive intrinsic
separation from an open set's complement has supported smooth compact approximants
and a whole canonical relative H¹ limit. The canonical weak gradient, sharp bound,
original scalar class and exact coefficient-one energy are retained, with uniqueness
among all ambient native H¹ elements determined by the scalar class alone. -/
theorem intrinsic_lipschitz_exists_scalarRelativeFormDomain_of_cutoffs_of_separation
    (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)]
    {u : M → ℝ} {L B : ℝ≥0}
    (hLip : ∀ x y, edist (u x) (u y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (I := I) g x y)
    (hB : ∀ x, ‖u x‖₊ ≤ B)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k))
    (hχc : ∀ k, HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1))
    (hχenergy : Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x)
      (gradFun g (χ k) x) ∂riemannianVolumeMeasure I M g) atTop (𝓝 0))
    (D : Set M) (hD : IsOpen D) (ε : ℝ≥0) (hε : 0 < ε)
    (hsep : ∀ x ∈ Function.support u, ∀ y ∉ D,
      (ε : ℝ≥0∞) ≤ riemannianEDistOf g x y) :
    HasWeakRiemannianGradLp g u (fun x => gradFun g u x) ∧
    ∃ hu : MemLp u 2 (riemannianVolumeMeasure I M g),
      MemLp (fun x => Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)))
        2 (riemannianVolumeMeasure I M g) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)) ≤ (L : ℝ)) ∧
      ∃ (v : ℕ → M → ℝ)
        (hv : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (v k) ∧ HasCompactSupport (v k) ∧
          tsupport (v k) ⊆ D),
        Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2
          (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm (fun x => Real.sqrt
          (g.inner x (gradFun g (v k) x - gradFun g u x)
            (gradFun g (v k) x - gradFun g u x))) 2
          (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
        let S : ℕ → SmoothCcTensorH1 g 0 0 := fun k =>
          ⟨SmoothCcTensor.ofScalar g (v k) (hv k).1 (hv k).2.1⟩
        ∃ a ∈ scalarRelativeFormDomain g D,
          Tendsto (fun k => smoothToTensorH1Compl g 0 0 (S k)) atTop (𝓝 a) ∧
          scalarH1ToL2 g a = hu.toLp u ∧
          Integrable (fun x => g.inner x (gradFun g u x) (gradFun g u x))
            (riemannianVolumeMeasure I M g) ∧
          ‖a‖ ^ 2 = ‖hu.toLp u‖ ^ 2 +
            ∫ x, g.inner x (gradFun g u x) (gradFun g u x)
              ∂riemannianVolumeMeasure I M g ∧
          ∀ b : TensorH1Compl g 0 0, scalarH1ToL2 g b = hu.toLp u → b = a := by
  have huD : tsupport u ⊆ D :=
    tsupport_subset_of_riemannianEDistOf_separated g hε hsep
  exact intrinsic_lipschitz_exists_scalarRelativeFormDomain_of_cutoffs_in_open
    g hLip hB χ hχ hχc hχb hχlim hχenergy D hD huD

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
