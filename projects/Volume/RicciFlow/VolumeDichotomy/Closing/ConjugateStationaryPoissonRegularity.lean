/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.SmoothRepresentative
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Divergence.Local

/-! # Smooth interior representatives for scalar-forced elliptic solutions -/

noncomputable section
open Set Filter MeasureTheory DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open scoped ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Inhomogeneous native elliptic regularity produces a smooth interior
representative of a genuine weak solution. No regularity of an unrelated
potential that will later be compared to this solution is used. -/
theorem exists_smooth_scalar_source_representative
    {Ω U : Set V} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    {A : EllipticCoeff d Ω} {u f : V → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hf : ∀ k : ℕ, MemWkp (d := d) k 2 f Ω)
    (hweak : ∀ v, MemH01 v Ω → ∀ hv : MemW1pWitness 2 v Ω,
      bilinFormOfCoeff A hu hv = ∫ x in Ω, f x * v x)
    (B : SmoothEllipticBilinearForm d univ)
    (hcoeff : EqOn A.a B.a Ω) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v U ∧ u =ᵐ[volume.restrict U] v := by
  apply EuclideanIteratedEmbedding.exists_contDiffOn_ae_eq_of_forall_memWkp_two hU
  intro k
  have high := memWkp_add_two_of_bilinFormOfCoeff_eq_integral k hΩ hU hUc hUΩ
    hu (hf k) hweak B (rho := 1) one_ne_zero
    (fun x hx i j => by rw [hcoeff hx, one_mul])
  exact high.le_of_le (by omega)

/-- The smooth representative solves the same literal divergence equation;
its forcing has the sign dictated by the variational scalar source. -/
theorem exists_smooth_scalar_source_hasWeakDiv
    {Ω U : Set V} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    {A : EllipticCoeff d Ω} {u f : V → ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hf : ∀ k : ℕ, MemWkp (d := d) k 2 f Ω)
    (hweak : ∀ v, MemH01 v Ω → ∀ hv : MemW1pWitness 2 v Ω,
      bilinFormOfCoeff A hu hv = ∫ x in Ω, f x * v x)
    (B : SmoothEllipticBilinearForm d Set.univ)
    (hcoeff : EqOn A.a B.a Ω) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v U ∧
      u =ᵐ[volume.restrict U] v ∧
      HasWeakDiv (fun x => -f x)
        (fun x => matMulE (A.a x) (smoothGradField v x)) U := by
  obtain ⟨v, hv, huv⟩ := exists_smooth_scalar_source_representative
    hΩ hU hUc hUΩ hu hf hweak B hcoeff
  let hwv := (hu.restrict hU (subset_closure.trans hUΩ)).ofAeEq huv
  have hgrad := hwv.weakGrad_ae_eq_smoothGradField (by norm_num) hU
    (hv.of_le (by norm_cast))
  have hdiv := (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hΩ hu
    (hf 0).memLp).mp hweak
  apply Exists.intro v
  refine ⟨hv, huv, ?_⟩
  apply (hdiv.restrict (subset_closure.trans hUΩ)).congr_ae EventuallyEq.rfl
  filter_upwards [hgrad] with x hx
  change matMulE (A.a x) (hwv.weakGrad x) = _
  rw [hx]

end RicciFlow.VolumeDichotomy.Closing
