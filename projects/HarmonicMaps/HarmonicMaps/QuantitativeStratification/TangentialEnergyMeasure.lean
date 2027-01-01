/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.DirectionalEnergyMeasure
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.MeasureTheory.FiniteMeasureCompactness

/-!
# Actual tangential energy measures

The density is the existing canonical Hilbert--Schmidt
density, not a newly chosen basis. Its finite measure equals the sum of the actual
directional energy measures along any finite orthonormal basis of the plane.
Domination by total energy has constant one, independently of both dimensions.

The compactness endpoint permits varying target dimensions and even varying
source planes; the domain and its compact closure remain fixed. No stationarity,
plane convergence, or radial homogeneity is assumed in that compactness result.

Source: Chow--Jiang--Naber, Chapter4, tangent-energy and radial-directional-limit
discussion, working revision 2026-10-25-v53. This module supplies measure objects
and compactness; the radial ball-law application is in TangentialEnergyBallLaw.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Tangential energy is the sum of the squared projected coordinate gradients.
This identity is pointwise and does not choose a plane basis in its statement. -/
theorem weakTangentialEnergyDensity_eq_sum_norm_starProjection_weakGrad
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) (x : E) :
    weakTangentialEnergyDensity hu L x =
      ∑ a, ‖L.starProjection ((hu a).weakGrad x)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ L
  calc
    _ = ∑ i, ∑ a, inner ℝ ((hu a).weakGrad x) (b i : E) ^ 2 := by
      rw [weakTangentialEnergyDensity_eq_sum hu L b]
      apply Finset.sum_congr rfl
      intro i _
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [weakDifferential_apply_component]
    _ = ∑ a, ∑ i, inner ℝ ((hu a).weakGrad x) (b i : E) ^ 2 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      change (∑ i, inner ℝ ((hu a).weakGrad x) (b i : E) ^ 2) =
        ‖L.orthogonalProjectionOnto ((hu a).weakGrad x)‖ ^ 2
      simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] using
        b.sum_sq_inner_left (L.orthogonalProjectionOnto ((hu a).weakGrad x))

/-- The plane energy is bounded by the total energy, with sharp constant one. -/
theorem weakTangentialEnergyDensity_le_weakEnergyDensity
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) (x : E) :
    weakTangentialEnergyDensity hu L x ≤ weakEnergyDensity hu x := by
  rw [weakTangentialEnergyDensity_eq_sum_norm_starProjection_weakGrad,
    weakEnergyDensity_eq_sum_norm_weakGrad]
  exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _)
    (L.norm_starProjection_apply_le ((hu a).weakGrad x)) 2

/-- The finite measure of the actual tangential weak energy; no factor `1/2`. -/
def weakTangentialEnergyMeasure
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) : FiniteMeasure E :=
  ⟨(volume.restrict Ω).withDensity
      (fun x => ENNReal.ofReal (weakTangentialEnergyDensity hu L x)),
    isFiniteMeasure_withDensity_ofReal
      (integrable_weakTangentialEnergyDensity hu L).2⟩

/-- The actual plane measure tests against its canonical density. -/
theorem integral_weakTangentialEnergyMeasure
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) (f : E → ℝ) :
    (∫ x, f x ∂(weakTangentialEnergyMeasure hu L : Measure E)) =
      ∫ x in Ω, weakTangentialEnergyDensity hu L x * f x := by
  have hi := integrable_weakTangentialEnergyDensity hu L
  rw [weakTangentialEnergyMeasure, FiniteMeasure.toMeasure_mk,
    integral_withDensity_eq_integral_toReal_smul₀
      hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weakTangentialEnergyDensity_nonneg hu L _),
    smul_eq_mul]

/-- Total tangential mass is the actual tangential energy. -/
theorem weakTangentialEnergyMeasure_real_univ
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) :
    (weakTangentialEnergyMeasure hu L : Measure E).real univ =
      ∫ x in Ω, weakTangentialEnergyDensity hu L x := by
  simpa only [integral_const, smul_eq_mul, mul_one] using
    integral_weakTangentialEnergyMeasure hu L (fun _ => 1)

/-- On any measurable subset of the actual source, plane-measure mass is the
integral of the canonical tangential density over that same subset. -/
theorem weakTangentialEnergyMeasure_real_of_subset
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) {S : Set E} (hS : MeasurableSet S) (hsub : S ⊆ Ω) :
    (weakTangentialEnergyMeasure hu L : Measure E).real S =
      ∫ x in S, weakTangentialEnergyDensity hu L x := by
  calc
    _ = ∫ x, S.indicator (1 : E → ℝ) x
        ∂(weakTangentialEnergyMeasure hu L : Measure E) :=
      (integral_indicator_one hS).symm
    _ = ∫ x in Ω, weakTangentialEnergyDensity hu L x *
        S.indicator (1 : E → ℝ) x := integral_weakTangentialEnergyMeasure hu L _
    _ = ∫ x in Ω, S.indicator (weakTangentialEnergyDensity hu L) x := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      · simp only [Set.indicator_of_notMem hx, mul_zero]
    _ = _ := by rw [setIntegral_indicator hS, inter_eq_right.mpr hsub]

/-- Every orthonormal basis gives the same finite measure by summing actual
directional measures. The empty basis and the zero plane are included. -/
theorem weakTangentialEnergyMeasure_eq_sum_directional
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ L) :
    weakTangentialEnergyMeasure hu L =
      ∑ i, weakDirectionalEnergyMeasure hu (b i : E) := by
  classical
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_sum]
  apply Measure.ext
  intro S hS
  simp only [weakTangentialEnergyMeasure, weakDirectionalEnergyMeasure,
    FiniteMeasure.toMeasure_mk, Measure.finsetSum_apply, withDensity_apply _ hS]
  simp_rw [weakTangentialEnergyDensity_eq_sum hu L b,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  apply lintegral_finsetSum'
  intro i _
  have hi := (memLp_weakDifferential_apply hu (b i : E)).norm.integrable_sq
  exact hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mono_measure
    Measure.restrict_le_self

/-- Actual plane energy is dominated as a measure by actual total energy. -/
theorem weakTangentialEnergyMeasure_le_weakEnergyMeasure
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) :
    (weakTangentialEnergyMeasure hu L : Measure E) ≤
      (weakEnergyMeasure hu : Measure E) := by
  apply withDensity_mono
  exact Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal
    (weakTangentialEnergyDensity_le_weakEnergyDensity hu L x)

/-- The tangential measure is concentrated on every measurable superset of Ω. -/
theorem weakTangentialEnergyMeasure_compl_eq_zero
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (L : Submodule ℝ E) {S : Set E} (hS : MeasurableSet S) (hΩS : Ω ⊆ S) :
    weakTangentialEnergyMeasure hu L Sᶜ = 0 := by
  apply (FiniteMeasure.null_iff_toMeasure_null (weakTangentialEnergyMeasure hu L) Sᶜ).mpr
  apply withDensity_absolutelyContinuous (volume.restrict Ω)
    (fun x => ENNReal.ofReal (weakTangentialEnergyDensity hu L x))
  rw [Measure.restrict_apply hS.compl]
  have he : Sᶜ ∩ Ω = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1 (hΩS hx.2)
  rw [he, measure_empty]

/-- Changing representatives or Sobolev witnesses preserves the plane measure. -/
theorem weakTangentialEnergyMeasure_eq_of_ae_eq (hΩ : IsOpen Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hw : ∀ a, MemW1pWitness 2 (fun x => w x a) Ω)
    (huw : u =ᵐ[volume.restrict Ω] w) (L : Submodule ℝ E) :
    weakTangentialEnergyMeasure hu L = weakTangentialEnergyMeasure hw L := by
  apply Subtype.ext
  apply withDensity_congr_ae
  filter_upwards [weakDifferential_ae_eq hΩ hu hw huw] with x hx
  simp only [weakTangentialEnergyDensity, hx]

/-- Uniform total energy and one bounded domain give compactness of actual plane
energy measures. Targets and planes may vary; no convergence of planes is needed. -/
theorem exists_subsequence_tendsto_weakTangentialEnergyMeasure
    {m : ℕ → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (m i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (Ls : ℕ → Submodule ℝ E)
    (hΩb : Bornology.IsBounded Ω) {Λ : ℝ}
    (hΛ : ∀ i, (∫ y in Ω, weakEnergyDensity (hus i) y) ≤ Λ) :
    ∃ ν : FiniteMeasure E, (ν : Measure E).real univ ≤ Λ ∧
      ν (closure Ω)ᶜ = 0 ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun i => weakTangentialEnergyMeasure (hus (σ i)) (Ls (σ i)))
          atTop (𝓝 ν) := by
  have hΛ0 : 0 ≤ Λ := (integral_nonneg (weakEnergyDensity_nonneg (hus 0))).trans (hΛ 0)
  have hmass (i : ℕ) : (weakTangentialEnergyMeasure (hus i) (Ls i)).mass ≤
      Λ.toNNReal := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal Λ hΛ0]
    change (weakTangentialEnergyMeasure (hus i) (Ls i) : Measure E).real univ ≤ Λ
    rw [weakTangentialEnergyMeasure_real_univ]
    exact (integral_mono (integrable_weakTangentialEnergyDensity (hus i) (Ls i))
      (integrable_weakEnergyDensity (hus i))
      (weakTangentialEnergyDensity_le_weakEnergyDensity (hus i) (Ls i))).trans (hΛ i)
  obtain ⟨ν, hν, hsupp, σ, hσ, hlim⟩ :=
    FiniteMeasure.exists_subsequence_tendsto_of_isCompact
      (fun i => weakTangentialEnergyMeasure (hus i) (Ls i)) Λ.toNNReal hmass
      hΩb.isCompact_closure (fun i => weakTangentialEnergyMeasure_compl_eq_zero
        (hus i) (Ls i) isClosed_closure.measurableSet subset_closure)
  refine ⟨ν, ?_, hsupp, σ, hσ, hlim⟩
  have hh := NNReal.coe_le_coe.mpr hν
  rwa [Real.coe_toNNReal Λ hΛ0] at hh

end DeGiorgi
