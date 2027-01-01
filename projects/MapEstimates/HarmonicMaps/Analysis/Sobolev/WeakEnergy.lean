/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Variation
import DifferentialGeometry.Analysis.Sobolev.Euclidean.DirichletEnergy.Locality
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import HarmonicMaps.Analysis.HilbertSchmidt

/-!
# Weak Dirichlet energy and stress-energy

For genuine coordinate Sobolev witnesses on an arbitrary-dimensional Euclidean
open domain, define the Dirichlet density with no factor `1/2` and its stress-energy
matrix. The definitions use the existing weak-gradient columns; the results prove
integrability, symmetry, trace, a.e. invariance, restriction, and dilation.
No continuity or classical differentiability of the map is assumed.

Source: Chow--Jiang--Naber, `Chapter3.tex`, `e:stationary_integrated`, and
`Chapter4.tex`, `e:stationary:classical_normalized_energy`, snapshot
`received-2026-10-23`. These are Sobolev identities, not stationarity assertions.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)
variable {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- The weak Dirichlet density, with the manuscript convention of no factor `1/2`. -/
def weakEnergyDensity (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (x : E) : ℝ :=
  ∑ j : Fin d, ‖weakGradientColumn hu x j‖ ^ 2

/-- The Euclidean stress-energy matrix of a coordinate Sobolev map. -/
def weakStressEnergy (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (x : E) (i j : Fin d) : ℝ :=
  (if i = j then weakEnergyDensity hu x else 0) -
    2 * inner ℝ (weakGradientColumn hu x i) (weakGradientColumn hu x j)

/-- The weak Dirichlet density is pointwise nonnegative. -/
theorem weakEnergyDensity_nonneg (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (x : E) :
    0 ≤ weakEnergyDensity hu x := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The same Hilbert--Schmidt density is the sum of the coordinate-gradient energies. -/
theorem weakEnergyDensity_eq_sum_norm_weakGrad
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (x : E) :
    weakEnergyDensity hu x = ∑ a, ‖(hu a).weakGrad x‖ ^ 2 := by
  simp only [weakEnergyDensity, EuclideanSpace.norm_sq_eq, weakGradientColumn]
  exact Finset.sum_comm

/-- The L² weak derivatives give an L¹ energy density. -/
theorem integrable_weakEnergyDensity (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) :
    IntegrableOn (weakEnergyDensity hu) Ω := by
  apply integrable_finsetSum
  intro j _
  exact (weakGrad_column_memLp (u := fun a x => u x a) hu j).norm.integrable_sq

/-- Every stress-energy component is integrable by the L² product estimate. -/
theorem integrable_weakStressEnergy (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (i j : Fin d) : IntegrableOn (fun x => weakStressEnergy hu x i j) Ω := by
  have he : IntegrableOn (fun x => if i = j then weakEnergyDensity hu x else 0) Ω := by
    split_ifs
    · exact integrable_weakEnergyDensity hu
    · exact integrable_zero _ _ _
  have hi := weakGrad_column_memLp (u := fun a x => u x a) hu i
  have hj := weakGrad_column_memLp (u := fun a x => u x a) hu j
  have hip : IntegrableOn (fun x => inner ℝ (weakGradientColumn hu x i)
      (weakGradientColumn hu x j)) Ω :=
    (hi.norm.integrable_mul hj.norm).mono'
      (hi.aestronglyMeasurable.inner hj.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  exact he.sub (hip.const_mul 2)

/-- The weak stress-energy matrix is symmetric. -/
theorem weakStressEnergy_symm (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (x : E) (i j : Fin d) : weakStressEnergy hu x i j = weakStressEnergy hu x j i := by
  unfold weakStressEnergy
  rw [real_inner_comm]
  congr 1
  simp only [eq_comm]

/-- The trace of stress-energy is `(d - 2)` times the energy density. -/
theorem sum_weakStressEnergy_diag (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (x : E) : ∑ i : Fin d, weakStressEnergy hu x i i =
      ((d : ℝ) - 2) * weakEnergyDensity hu x := by
  simp only [weakStressEnergy, ite_true, real_inner_self_eq_norm_sq, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, weakEnergyDensity]
  ring

/-- Energy density is independent, a.e., of the map representative and gradient witness. -/
theorem weakEnergyDensity_ae_eq (hΩ : IsOpen Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) :
    weakEnergyDensity hu =ᵐ[volume.restrict Ω] weakEnergyDensity hv := by
  have hg := DifferentialGeometry.Analysis.Sobolev.Euclidean.weakGrad_columns_ae_eq_of_ae_eq
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ (Set.Subset.refl Ω) hu hv huv
  filter_upwards [hg] with x hx
  exact Finset.sum_congr rfl fun j _ => congrArg (fun y : F => ‖y‖ ^ 2) (hx j)

/-- Stress-energy is independent, a.e., of the map representative and gradient witness. -/
theorem weakStressEnergy_ae_eq (hΩ : IsOpen Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) :
    weakStressEnergy hu =ᵐ[volume.restrict Ω] weakStressEnergy hv := by
  have hg := DifferentialGeometry.Analysis.Sobolev.Euclidean.weakGrad_columns_ae_eq_of_ae_eq
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ (Set.Subset.refl Ω) hu hv huv
  filter_upwards [hg, weakEnergyDensity_ae_eq hΩ hu hv huv] with x hx he
  funext i j
  simp only [weakStressEnergy, he, weakGradientColumn, hx]

theorem weakEnergyDensity_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : E) {r : ℝ} (hr : r ≠ 0) (x : E) :
    weakEnergyDensity (fun a => (hu a).compAddSmul b hr) x =
      r ^ 2 * weakEnergyDensity hu (b + r • x) := by
  simp only [weakEnergyDensity, weakGradientColumn, weakGrad_column_compAddSmul,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

theorem weakStressEnergy_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : E) {r : ℝ} (hr : r ≠ 0) (x : E) (i j : Fin d) :
    weakStressEnergy (fun a => (hu a).compAddSmul b hr) x i j =
      r ^ 2 * weakStressEnergy hu (b + r • x) i j := by
  simp only [weakStressEnergy, weakEnergyDensity_compAddSmul, weakGradientColumn,
    weakGrad_column_compAddSmul, real_inner_smul_left, real_inner_smul_right]
  split_ifs <;> ring

/-- Restriction retains the chosen weak derivatives and hence the energy density. -/
theorem weakEnergyDensity_restrict {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) :
    weakEnergyDensity (fun a => MemW1pWitness.restrict hU hUΩ (hu a)) =
      weakEnergyDensity hu := rfl

/-- Restriction retains the chosen weak derivatives and hence the stress-energy matrix. -/
theorem weakStressEnergy_restrict {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) :
    weakStressEnergy (fun a => MemW1pWitness.restrict hU hUΩ (hu a)) =
      weakStressEnergy hu := rfl

/-- The weak differential assembled as a continuous linear map from its coordinate columns. -/
def weakDifferential (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (x : E) : E →L[ℝ] F :=
  ∑ j : Fin d, (EuclideanSpace.proj j).smulRight (weakGradientColumn hu x j)

/-- Restriction retains the actual assembled weak differential. -/
theorem weakDifferential_restrict {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) :
    weakDifferential (fun a => MemW1pWitness.restrict hU hUΩ (hu a)) = weakDifferential hu := rfl

/-- The weak differential applied to a direction is the sum of its weighted columns. -/
theorem weakDifferential_apply (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (x v : E) : weakDifferential hu x v = ∑ j : Fin d, v j • weakGradientColumn hu x j := by
  simp only [weakDifferential, sum_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]

/-- On a coordinate vector, the weak differential is the corresponding weak-gradient column. -/
theorem weakDifferential_single (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (x : E) (j : Fin d) : weakDifferential hu x (EuclideanSpace.single j 1) =
      weakGradientColumn hu x j := by
  rw [weakDifferential_apply]
  simp

/-- The coordinate Dirichlet density is the basis-independent Hilbert–Schmidt square. -/
theorem weakDifferential_hilbertSchmidtInner_self
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (x : E) :
    (weakDifferential hu x).hilbertSchmidtInner (weakDifferential hu x) =
      weakEnergyDensity hu x := by
  simp only [ContinuousLinearMap.hilbertSchmidtInner_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ),
    EuclideanSpace.basisFun_apply, weakDifferential_single, real_inner_self_eq_norm_sq,
    weakEnergyDensity]

/-- The Dirichlet density controls the differential in every direction. -/
theorem norm_weakDifferential_apply_sq_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (x v : E) :
    ‖weakDifferential hu x v‖ ^ 2 ≤ weakEnergyDensity hu x * ‖v‖ ^ 2 := by
  simpa only [weakDifferential_hilbertSchmidtInner_self] using
    (weakDifferential hu x).norm_apply_sq_le_hilbertSchmidtInner_mul v

/-- Each component pairs its scalar weak gradient with the direction. -/
theorem weakDifferential_apply_component
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (x v : E) (a : Fin n) :
    (weakDifferential hu x v) a = inner ℝ ((hu a).weakGrad x) v := by
  rw [weakDifferential_apply]
  change (EuclideanSpace.proj a) (∑ j : Fin d, v j • weakGradientColumn hu x j) = _
  rw [map_sum]
  simp only [map_smul, EuclideanSpace.coe_proj, smul_eq_mul, weakGradientColumn,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Pi.star_apply, star_trivial]

/-- Every fixed directional weak derivative lies in L². -/
theorem memLp_weakDifferential_apply
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (v : E) :
    MemLp (fun x => weakDifferential hu x v) 2 (volume.restrict Ω) := by
  simp only [weakDifferential_apply]
  exact memLp_finsetSum _ fun j _ =>
    (weakGrad_column_memLp (u := fun a x => u x a) hu j).const_smul (v j)

/-- The assembled differential satisfies weak integration by parts in every direction. -/
theorem integral_mul_fderiv_eq_weakDifferential
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (v : E) (a : Fin n)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, u x a * fderiv ℝ φ x v) =
      -∫ x in Ω, (weakDifferential hu x v) a * φ x := by
  simp only [weakDifferential_apply_component]
  exact (hu a).isWeakGrad.integral_mul_fderiv
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hu a).memLp.locallyIntegrable (by norm_num)))
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hu a).weakGrad_memLp.locallyIntegrable (by norm_num))) v hφ hφc hφs

/-- The contraction of stress-energy with two directions uses the actual weak differential. -/
theorem sum_weakStressEnergy_mul_coord
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (x v w : E) :
    (∑ i : Fin d, ∑ j : Fin d, weakStressEnergy hu x i j * v i * w j) =
      weakEnergyDensity hu x * inner ℝ v w -
        2 * inner ℝ (weakDifferential hu x v) (weakDifferential hu x w) := by
  simp only [weakStressEnergy, sub_mul, Finset.sum_sub_distrib, weakDifferential_apply,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  congr 1
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The assembled weak differential obeys the exact affine dilation chain rule. -/
theorem weakDifferential_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : E) {r : ℝ} (hr : r ≠ 0) (x : E) :
    weakDifferential (fun a => (hu a).compAddSmul b hr) x =
      r • weakDifferential hu (b + r • x) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [weakDifferential_apply, smul_apply, Finset.smul_sum,
    weakGradientColumn, weakGrad_column_compAddSmul]
  exact Finset.sum_congr rfl fun j _ => smul_comm (v j) r
    (weakGradientColumn hu (b + r • x) j)

/-- An essentially bounded vector field applied to the weak differential gives an L² field. -/
theorem memLp_weakDifferential_apply_of_memLp_top
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : MemLp V ∞ (volume.restrict Ω)) :
    MemLp (fun x => weakDifferential hu x (V x)) 2 (volume.restrict Ω) := by
  simp only [weakDifferential_apply]
  apply memLp_finsetSum
  intro j _
  have hj := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hV
  exact hj.smul (weakGrad_column_memLp (u := fun a x => u x a) hu j)

/-- The position vector relative to a center gives an L² weak directional derivative
on every bounded domain. -/
theorem memLp_weakDifferential_apply_sub
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hΩb : Bornology.IsBounded Ω) (a : E) :
    MemLp (fun x => weakDifferential hu x (x - a)) 2 (volume.restrict Ω) := by
  apply memLp_weakDifferential_apply_of_memLp_top hu
  obtain ⟨R, hR⟩ := hΩb.exists_norm_le
  refine memLp_top_of_bound (by fun_prop) (R + ‖a‖) ?_
  apply (ae_restrict_iff (measurableSet_le (by fun_prop) measurable_const)).2
  exact Filter.Eventually.of_forall fun x hx =>
    (norm_sub_le x a).trans (by gcongr; exact hR x hx)

/-- The assembled weak differential is L² in the operator norm. -/
theorem memLp_weakDifferential (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) :
    MemLp (weakDifferential hu) 2 (volume.restrict Ω) := by
  unfold weakDifferential
  apply memLp_finsetSum (Finset.univ : Finset (Fin d))
    (f := fun j x => (EuclideanSpace.proj j : E →L[ℝ] ℝ).smulRight
      (weakGradientColumn hu x j))
  intro j _
  exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.proj j)).comp_memLp'
      (weakGrad_column_memLp (u := fun a x => u x a) hu j)

/-- Applying a fixed continuous linear map to the position vector gives an L²
weak directional derivative on every admissible ball, without boundedness of
the whole source domain. -/
theorem memLp_weakDifferential_apply_linear_sub_on_ball
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (a : E) {r : ℝ} (hball : Metric.ball a r ⊆ Ω)
    (P : E →L[ℝ] E) :
    MemLp (fun x => weakDifferential hu x (P (x - a))) 2 (volume.restrict (Metric.ball a r)) := by
  have hv : MemLp (fun x : E => x - a) ∞ (volume.restrict (Metric.ball a r)) := by
    apply memLp_top_of_bound (by fun_prop) r
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) measurableSet_ball] with x hx
    exact (show ‖x - a‖ < r by simpa only [Metric.mem_ball, dist_eq_norm] using hx).le
  exact (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).memLp_of_bilin 2
    ((memLp_weakDifferential hu).mono_measure (Measure.restrict_mono hball le_rfl))
    (P.comp_memLp' hv)

/-- The operator-valued weak differential is independent of representatives a.e. -/
theorem weakDifferential_ae_eq (hΩ : IsOpen Ω)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) :
    weakDifferential hu =ᵐ[volume.restrict Ω] weakDifferential hv := by
  have hg := DifferentialGeometry.Analysis.Sobolev.Euclidean.weakGrad_columns_ae_eq_of_ae_eq
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ (Set.Subset.refl Ω) hu hv huv
  filter_upwards [hg] with x hx
  simp only [weakDifferential, weakGradientColumn, hx]

end DeGiorgi
