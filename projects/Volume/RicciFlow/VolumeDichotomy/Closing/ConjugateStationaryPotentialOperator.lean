/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.IshiiAdjointLimit
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Locality and test linearity of the smooth-potential parabolic adjoint -/

noncomputable section
open Set DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "I" => Fin (Module.finrank ℝ E)

/-- The primal sign is `∂t u − A:D²u + β·Du + c*u = 0`. -/
def stationaryPotentialAdjoint (A : ℝ × E → Matrix I I ℝ)
    (β : ℝ × E → I → ℝ) (c φ : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  positiveSourceIshiiEuclideanAdjoint A β φ z + c z * φ z

/-- Multiplication by a smooth potential does not enlarge the test support. -/
theorem stationaryPotentialAdjoint_support (A : ℝ × E → Matrix I I ℝ)
    (β : ℝ × E → I → ℝ) (c φ : ℝ × E → ℝ) :
    tsupport (stationaryPotentialAdjoint A β c φ) ⊆ tsupport φ :=
  (tsupport_add _ _).trans (union_subset (ishiiEuclideanAdjoint_test_support A β φ)
    tsupport_mul_subset_right)

/-- Coefficients are required smooth only on the actual open test domain. -/
theorem continuous_stationaryPotentialAdjoint {Ω : Set (ℝ × E)} (op : IsOpen Ω)
    {A : ℝ × E → Matrix I I ℝ} {β : ℝ × E → I → ℝ} {c φ : ℝ × E → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    (sc : ContDiffOn ℝ ∞ c Ω) (sφ : ContDiff ℝ ∞ φ) (sub : tsupport φ ⊆ Ω) :
    Continuous (stationaryPotentialAdjoint A β c φ) := by
  have cp : ContDiff ℝ ∞ (fun z => c z * φ z) :=
    (sc.mul sφ.contDiffOn).contDiff_of_tsupport_subset op
      (tsupport_mul_subset_right.trans sub)
  exact (continuous_ishiiEuclideanAdjoint_test op (fun i j => (sA i j).of_le (by simp))
    (fun i => (sB i).of_le (by simp)) (sφ.of_le (by simp)) sub).add cp.continuous

private theorem second_sub {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f g : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z v w : Z) :
    fderiv ℝ (fderiv ℝ (fun x => f x - g x)) z v w =
      fderiv ℝ (fderiv ℝ f) z v w - fderiv ℝ (fderiv ℝ g) z v w := by
  have eq : fderiv ℝ (fun x => f x - g x) = fun x => fderiv ℝ f x - fderiv ℝ g x :=
    funext fun x => fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  rw [eq,fderiv_fun_sub ((hf.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) z)
    ((hg.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) z)]
  rfl

/-- Exact subtraction on smooth supported tests, retaining the actual potential. -/
theorem stationaryPotentialAdjoint_sub {Ω : Set (ℝ × E)} (op : IsOpen Ω)
    {A : ℝ × E → Matrix I I ℝ} {β : ℝ × E → I → ℝ} (c : ℝ × E → ℝ)
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω)
    {φ ψ : ℝ × E → ℝ} (sφ : ContDiff ℝ ∞ φ) (sψ : ContDiff ℝ ∞ ψ)
    (subφ : tsupport φ ⊆ Ω) (subψ : tsupport ψ ⊆ Ω) :
    stationaryPotentialAdjoint A β c (fun z => φ z - ψ z) =
      fun z => stationaryPotentialAdjoint A β c φ z - stationaryPotentialAdjoint A β c ψ z := by
  have sm (a : ℝ × E → ℝ) (sa : ContDiffOn ℝ ∞ a Ω) (f : ℝ × E → ℝ)
      (sf : ContDiff ℝ ∞ f) (subf : tsupport f ⊆ Ω) :
      ContDiff ℝ ∞ (fun z => a z * f z) :=
    (sa.mul sf.contDiffOn).contDiff_of_tsupport_subset op
      (tsupport_mul_subset_right.trans subf)
  have product (a : ℝ × E → ℝ) : (fun z => a z * (φ z - ψ z)) =
      fun z => a z * φ z - a z * ψ z := by funext z; ring
  funext z
  have aa (i j : I) := second_sub (sm _ (sA i j) φ sφ subφ)
    (sm _ (sA i j) ψ sψ subψ) z (0,chartModelBasis E j) (0,chartModelBasis E i)
  have bb (i : I) := fderiv_fun_sub
    ((sm _ (sB i) φ sφ subφ).differentiable (by simp) z)
    ((sm _ (sB i) ψ sψ subψ).differentiable (by simp) z)
  have tt := fderiv_fun_sub (sφ.differentiable (by simp) z) (sψ.differentiable (by simp) z)
  simp only [stationaryPotentialAdjoint,positiveSourceIshiiEuclideanAdjoint,product]
  simp only [aa,bb,tt,sub_apply,Finset.sum_sub_distrib]
  ring

end RicciFlow.VolumeDichotomy.Closing
