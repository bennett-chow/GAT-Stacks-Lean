/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeakTest
import HarmonicMaps.MeasureTheory.TwoNormalTube
import HarmonicMaps.Geometry.AffinePlaneCoordinates
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Same-gradient Sobolev removal across finite affine codimension-two planes

The actual weak identity is extended by the proved smooth cutoff and flux
argument. Finite induction allows intersecting planes. The natural affine
endpoint constructs its charts and preserves the representative, stored weak
gradient, and exact value and energy integrals. No boundedness or trace along
the planes is assumed.

Source: Chow--Jiang--Naber, Chapter3, proposed V140,
`l:minimizing:codimension_two_removal`. This supplies removal after local
assembly; it does not construct a compatible whole-cube comparison map.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal ContDiff

namespace DeGiorgi

open DifferentialGeometry.Analysis

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 2))
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "π₁" => ContinuousLinearMap.fst ℝ ℝ (ℝ × F)
local notation "π₂" =>
  (ContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℝ F)
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × F)))

/-- An actual two-normal affine plane is null in a measure-preserving chart. -/
theorem measure_twoNormalPlane_eq_zero
    (e : E ≃L[ℝ] ℝ × (ℝ × F))
    (he : MeasurePreserving e volume (volume.prod (volume.prod volume))) (a b : ℝ) :
    volume (e ⁻¹' ({a} ×ˢ ({b} ×ˢ (univ : Set F)))) = 0 := by
  rw [he.measure_preimage_emb e.toHomeomorph.measurableEmbedding]
  simp only [Measure.prod_prod, Real.volume_singleton, zero_mul]

private theorem restrict_sdiff_twoNormalPlane
    (e : E ≃L[ℝ] ℝ × (ℝ × F))
    (he : MeasurePreserving e volume (volume.prod (volume.prod volume)))
    (Ω : Set E) (a b : ℝ) :
    volume.restrict (Ω \ e ⁻¹' ({a} ×ˢ ({b} ×ˢ (univ : Set F)))) =
      volume.restrict Ω := by
  apply Measure.restrict_congr_set
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (measure_twoNormalPlane_eq_zero e he a b)] with x hx
  simp only [Set.mem_sdiff, hx, not_false_eq_true, and_true]

private theorem tendsto_integral_mul_twoNormalCutoff
    (e : E ≃L[ℝ] ℝ × (ℝ × F))
    (he : MeasurePreserving e volume (volume.prod (volume.prod volume)))
    {Ω : Set E} {q : E → ℝ} (hq : IntegrableOn q Ω) (a b : ℝ) :
    Tendsto (fun ε : ℝ => ∫ x in Ω, q x *
      twoNormalCutoff (ContinuousLinearMap.comp π₁ e.toContinuousLinearMap)
        (ContinuousLinearMap.comp π₂ e.toContinuousLinearMap) a b ε x)
      (𝓝[>] 0) (𝓝 (∫ x in Ω, q x)) := by
  let ℓ₁ := ContinuousLinearMap.comp π₁ e.toContinuousLinearMap
  let ℓ₂ := ContinuousLinearMap.comp π₂ e.toContinuousLinearMap
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict Ω)
    (f := q) (fun x => ‖q x‖)
    (Eventually.of_forall fun ε => hq.aestronglyMeasurable.mul
      (contDiff_twoNormalCutoff ℓ₁ ℓ₂ a b ε).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun ε => Eventually.of_forall fun x => by
      have hη := twoNormalCutoff_mem_Icc ℓ₁ ℓ₂ a b ε x
      change ‖q x * twoNormalCutoff ℓ₁ ℓ₂ a b ε x‖ ≤ ‖q x‖
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hη.1]
      exact mul_le_of_le_one_right (abs_nonneg (q x)) hη.2)
    hq.norm ?_
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
    (measure_twoNormalPlane_eq_zero e he a b))] with x hx
  have hnot : ℓ₁ x ≠ a ∨ ℓ₂ x ≠ b := by
    by_contra h
    push Not at h
    exact hx ⟨h.1, h.2, mem_univ _⟩
  simpa only [mul_one] using tendsto_const_nhds.mul
    (tendsto_twoNormalCutoff_one ℓ₁ ℓ₂ a b hnot)

/-- The actual weak gradient off an affine codimension-two plane is also the
weak gradient on the whole measurable source. The decisive boundary term is
derived from the L² data, not required as a premise. -/
theorem MemW1pWitness.hasWeakGrad_removeTwoNormalPlane
    (e : E ≃L[ℝ] ℝ × (ℝ × F))
    (he : MeasurePreserving e volume (volume.prod (volume.prod volume)))
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ} (a b : ℝ)
    (hf : MemW1pWitness 2 f (Ω \ e ⁻¹' ({a} ×ˢ ({b} ×ˢ (univ : Set F))))) :
    HasWeakGrad hf.weakGrad f Ω := by
  let P := e ⁻¹' ({a} ×ˢ ({b} ×ˢ (univ : Set F)))
  let ℓ₁ := ContinuousLinearMap.comp π₁ e.toContinuousLinearMap
  let ℓ₂ := ContinuousLinearMap.comp π₂ e.toContinuousLinearMap
  let η := fun ε => twoNormalCutoff ℓ₁ ℓ₂ a b ε
  have hmeasure : volume.restrict (Ω \ P) = volume.restrict Ω :=
    restrict_sdiff_twoNormalPlane e he Ω a b
  have hfΩ : MemLp f 2 (volume.restrict Ω) := by
    have hh : MemLp f 2 (volume.restrict (Ω \ P)) := hf.memLp
    rwa [hmeasure] at hh
  have hgΩ (i : Fin (d + 2)) : MemLp (fun x => hf.weakGrad x i) 2
      (volume.restrict Ω) := by
    have hh : MemLp (fun x => hf.weakGrad x i) 2 (volume.restrict (Ω \ P)) :=
      hf.weakGrad_component_memLp i
    rwa [hmeasure] at hh
  intro i φ hφ hφc hφs
  let v : E := EuclideanSpace.single i 1
  have hφdc : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have huI : IntegrableOn (fun x => f x * fderiv ℝ φ x v) Ω := by
    simpa only [IntegrableOn, smul_eq_mul] using
      (hfΩ.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
        hφdc (hφc.fderiv_apply (𝕜 := ℝ) v)
  have hgI : IntegrableOn (fun x => hf.weakGrad x i * φ x) Ω := by
    simpa only [IntegrableOn, smul_eq_mul] using
      ((hgΩ i).locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
        hφ.continuous hφc
  have hL2 : MemLp (fun x => f x * φ x) 2 volume := by
    have hprod : MemLp (fun x => f x * φ x) 2 (volume.restrict Ω) :=
      hfΩ.fun_mul (hφ.continuous.memLp_top_of_hasCompactSupport hφc _)
    have hind := (memLp_indicator_iff_restrict hΩ).mpr hprod
    have hid : Ω.indicator (fun x => f x * φ x) = fun x => f x * φ x := by
      apply indicator_eq_self.mpr
      intro x hx
      exact hφs (subset_tsupport φ (right_ne_zero_of_mul hx))
    rwa [hid] at hind
  have hflux0 := hL2.tendsto_integral_mul_twoNormalCutoff_fderiv_euclidean
    e he hφc.mul_left a b v
  have hflux : Tendsto (fun ε => ∫ x in Ω, f x * φ x * fderiv ℝ (η ε) x v)
      (𝓝[>] 0) (𝓝 0) := by
    apply hflux0.congr'
    apply Eventually.of_forall
    intro ε
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hφzero : φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hs => hx (hφs hs))
    rw [hφzero, mul_zero, zero_mul]
  have hU : Tendsto (fun ε => ∫ x in Ω, f x * fderiv ℝ φ x v * η ε x)
      (𝓝[>] 0) (𝓝 (∫ x in Ω, f x * fderiv ℝ φ x v)) :=
    tendsto_integral_mul_twoNormalCutoff e he huI a b
  have hG : Tendsto (fun ε => ∫ x in Ω, hf.weakGrad x i * φ x * η ε x)
      (𝓝[>] 0) (𝓝 (∫ x in Ω, hf.weakGrad x i * φ x)) :=
    tendsto_integral_mul_twoNormalCutoff e he hgI a b
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ x in Ω, f x * φ x * fderiv ℝ (η ε) x v) =
        -(∫ x in Ω, hf.weakGrad x i * φ x * η ε x) -
          ∫ x in Ω, f x * fderiv ℝ φ x v * η ε x := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    have hs : tsupport (fun x => φ x * η ε x) ⊆ Ω \ P := by
      intro x hx
      refine ⟨hφs (tsupport_mul_subset_left hx), ?_⟩
      intro hxP
      have heP : (e x).1 = a ∧ (e x).2.1 = b := ⟨hxP.1, hxP.2.1⟩
      have hn := tsupport_twoNormalCutoff_subset ℓ₁ ℓ₂ a b hε
        (tsupport_mul_subset_right hx)
      change ε ≤ |(e x).1 - a| ∨ ε ≤ |(e x).2.1 - b| at hn
      simp only [heP.1, heP.2, sub_self, abs_zero, or_self] at hn
      exact (not_le_of_gt hε) hn
    have hh := hf.integral_mul_smooth_cutoff i hφ hφc
      (contDiff_twoNormalCutoff ℓ₁ ℓ₂ a b ε) hs
    change (∫ x in Ω \ P, f x * φ x * fderiv ℝ (η ε) x v) =
      -(∫ x in Ω \ P, hf.weakGrad x i * φ x * η ε x) -
        ∫ x in Ω \ P, f x * fderiv ℝ φ x v * η ε x at hh
    rwa [hmeasure] at hh
  have hz : (0 : ℝ) = -(∫ x in Ω, hf.weakGrad x i * φ x) -
      ∫ x in Ω, f x * fderiv ℝ φ x v :=
    tendsto_nhds_unique hflux ((hG.neg.sub hU).congr' (heq.mono fun _ h => h.symm))
  change (∫ x in Ω, f x * fderiv ℝ φ x v) = -(∫ x in Ω, hf.weakGrad x i * φ x)
  linarith only [hz]

/-- Remove the actual codimension-two plane while retaining the supplied
function and exactly the same stored weak-gradient field. -/
def MemW1pWitness.removeTwoNormalPlane
    (e : E ≃L[ℝ] ℝ × (ℝ × F))
    (he : MeasurePreserving e volume (volume.prod (volume.prod volume)))
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ} (a b : ℝ)
    (hf : MemW1pWitness 2 f (Ω \ e ⁻¹' ({a} ×ˢ ({b} ×ˢ (univ : Set F))))) :
    MemW1pWitness 2 f Ω where
  memLp := by
    simpa only [restrict_sdiff_twoNormalPlane e he Ω a b] using hf.memLp
  weakGrad := hf.weakGrad
  weakGrad_component_memLp := fun i => by
    simpa only [restrict_sdiff_twoNormalPlane e he Ω a b] using hf.weakGrad_component_memLp i
  isWeakGrad := hf.hasWeakGrad_removeTwoNormalPlane e he hΩ a b

@[simp]
theorem MemW1pWitness.removeTwoNormalPlane_weakGrad
    (e : E ≃L[ℝ] ℝ × (ℝ × F))
    (he : MeasurePreserving e volume (volume.prod (volume.prod volume)))
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ} (a b : ℝ)
    (hf : MemW1pWitness 2 f (Ω \ e ⁻¹' ({a} ×ˢ ({b} ×ˢ (univ : Set F))))) :
    (hf.removeTwoNormalPlane e he hΩ a b).weakGrad = hf.weakGrad := rfl

/-- Value and energy integrals are unchanged; removal changes neither the
stored field nor the measure off a null plane. -/
theorem MemW1pWitness.removeTwoNormalPlane_integrals
    (e : E ≃L[ℝ] ℝ × (ℝ × F))
    (he : MeasurePreserving e volume (volume.prod (volume.prod volume)))
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ} (a b : ℝ)
    (hf : MemW1pWitness 2 f (Ω \ e ⁻¹' ({a} ×ˢ ({b} ×ˢ (univ : Set F))))) :
    (∫ x in Ω, |f x| ^ 2) =
      (∫ x in Ω \ e ⁻¹' ({a} ×ˢ ({b} ×ˢ (univ : Set F))), |f x| ^ 2) ∧
    (∫ x in Ω, ‖(hf.removeTwoNormalPlane e he hΩ a b).weakGrad x‖ ^ 2) =
      (∫ x in Ω \ e ⁻¹' ({a} ×ˢ ({b} ×ˢ (univ : Set F))), ‖hf.weakGrad x‖ ^ 2) := by
  simp only [restrict_sdiff_twoNormalPlane e he Ω a b,
    MemW1pWitness.removeTwoNormalPlane_weakGrad, and_self]

end DeGiorgi
end

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} {ι : Type*}
local notation "E" => EuclideanSpace ℝ (Fin (d + 2))
local notation "F" => EuclideanSpace ℝ (Fin d)

/-- The union of the actual two-normal affine planes indexed by a finite set. -/
def finiteTwoNormalPlanes (s : Finset ι)
    (e : ι → E ≃L[ℝ] ℝ × (ℝ × F)) (a b : ι → ℝ) : Set E :=
  ⋃ i ∈ s, e i ⁻¹' ({a i} ×ˢ ({b i} ×ˢ (univ : Set F)))

private theorem measurableSet_finiteTwoNormalPlanes (s : Finset ι)
    (e : ι → E ≃L[ℝ] ℝ × (ℝ × F)) (a b : ι → ℝ) :
    MeasurableSet (finiteTwoNormalPlanes s e a b) := by
  exact s.finite_toSet.measurableSet_biUnion fun i _ =>
    ((measurableSet_singleton (a i)).prod
      ((measurableSet_singleton (b i)).prod MeasurableSet.univ)).preimage
      (e i).continuous.measurable

/-- The finite union is null even when its members intersect. -/
theorem measure_finiteTwoNormalPlanes_eq_zero (s : Finset ι)
    (e : ι → E ≃L[ℝ] ℝ × (ℝ × F))
    (he : ∀ i ∈ s, MeasurePreserving (e i) volume (volume.prod (volume.prod volume)))
    (a b : ι → ℝ) : volume (finiteTwoNormalPlanes s e a b) = 0 := by
  apply le_antisymm _ zero_le
  apply (measure_biUnion_finset_le s _).trans
  have hz : ∑ i ∈ s, volume (e i ⁻¹' ({a i} ×ˢ ({b i} ×ˢ (univ : Set F)))) = 0 :=
    Finset.sum_eq_zero fun i hi => measure_twoNormalPlane_eq_zero (e i) (he i hi) (a i) (b i)
  exact hz.le

private theorem restrict_sdiff_finiteTwoNormalPlanes (s : Finset ι)
    (e : ι → E ≃L[ℝ] ℝ × (ℝ × F))
    (he : ∀ i ∈ s, MeasurePreserving (e i) volume (volume.prod (volume.prod volume)))
    (Ω : Set E) (a b : ι → ℝ) :
    volume.restrict (Ω \ finiteTwoNormalPlanes s e a b) = volume.restrict Ω := by
  apply Measure.restrict_congr_set
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (measure_finiteTwoNormalPlanes_eq_zero s e he a b)] with x hx
  simp only [Set.mem_sdiff, hx, not_false_eq_true, and_true]

/-- Remove finitely many actual affine planes from the weak-gradient identity.
The induction uses the proved one-plane cutoff argument on each intermediate
source; it does not infer weak differentiability from nullity alone. -/
theorem MemW1pWitness.hasWeakGrad_removeFiniteTwoNormalPlanes
    (s : Finset ι) (e : ι → E ≃L[ℝ] ℝ × (ℝ × F))
    (he : ∀ i ∈ s, MeasurePreserving (e i) volume (volume.prod (volume.prod volume)))
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ} (a b : ι → ℝ)
    (hf : MemW1pWitness 2 f (Ω \ finiteTwoNormalPlanes s e a b)) :
    HasWeakGrad hf.weakGrad f Ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [finiteTwoNormalPlanes, Finset.notMem_empty, iUnion_of_empty,
      iUnion_empty, sdiff_empty] using hf.isWeakGrad
  | @insert i s hi ih =>
    let U := Ω \ finiteTwoNormalPlanes s e a b
    let P := e i ⁻¹' ({a i} ×ˢ ({b i} ×ˢ (univ : Set F)))
    have hdomain : Ω \ finiteTwoNormalPlanes (insert i s) e a b = U \ P := by
      ext x
      simp only [finiteTwoNormalPlanes, Finset.mem_insert, Set.mem_sdiff, mem_iUnion,
        exists_prop, U, P, or_and_right, exists_or, exists_eq_left]
      constructor
      · rintro ⟨hx, hn⟩
        exact ⟨⟨hx, fun hs => hn (Or.inr hs)⟩, fun hp => hn (Or.inl hp)⟩
      · rintro ⟨⟨hx, hs⟩, hp⟩
        exact ⟨hx, fun h => h.elim hp hs⟩
    let hp : MemW1pWitness 2 f (U \ P) :=
      { memLp := by simpa only [← hdomain] using hf.memLp
        weakGrad := hf.weakGrad
        weakGrad_component_memLp := fun j => by
          simpa only [← hdomain] using hf.weakGrad_component_memLp j
        isWeakGrad := by simpa only [← hdomain] using hf.isWeakGrad }
    have hU : MeasurableSet U := hΩ.diff (measurableSet_finiteTwoNormalPlanes s e a b)
    let hu := hp.removeTwoNormalPlane (e i) (he i (Finset.mem_insert_self i s)) hU (a i) (b i)
    exact ih (fun j hj => he j (Finset.mem_insert_of_mem hj)) hu

/-- The actual original representative and stored weak gradient extend across
the finite union, without a boundedness or matching-trace assumption there. -/
def MemW1pWitness.removeFiniteTwoNormalPlanes
    (s : Finset ι) (e : ι → E ≃L[ℝ] ℝ × (ℝ × F))
    (he : ∀ i ∈ s, MeasurePreserving (e i) volume (volume.prod (volume.prod volume)))
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ} (a b : ι → ℝ)
    (hf : MemW1pWitness 2 f (Ω \ finiteTwoNormalPlanes s e a b)) :
    MemW1pWitness 2 f Ω where
  memLp := by simpa only [restrict_sdiff_finiteTwoNormalPlanes s e he Ω a b] using hf.memLp
  weakGrad := hf.weakGrad
  weakGrad_component_memLp := fun i => by
    simpa only [restrict_sdiff_finiteTwoNormalPlanes s e he Ω a b] using
      hf.weakGrad_component_memLp i
  isWeakGrad := hf.hasWeakGrad_removeFiniteTwoNormalPlanes s e he hΩ a b

@[simp]
theorem MemW1pWitness.removeFiniteTwoNormalPlanes_weakGrad
    (s : Finset ι) (e : ι → E ≃L[ℝ] ℝ × (ℝ × F))
    (he : ∀ i ∈ s, MeasurePreserving (e i) volume (volume.prod (volume.prod volume)))
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ} (a b : ι → ℝ)
    (hf : MemW1pWitness 2 f (Ω \ finiteTwoNormalPlanes s e a b)) :
    (hf.removeFiniteTwoNormalPlanes s e he hΩ a b).weakGrad = hf.weakGrad := rfl

/-- The exact value and energy integrals are retained by finite removal. -/
theorem MemW1pWitness.removeFiniteTwoNormalPlanes_integrals
    (s : Finset ι) (e : ι → E ≃L[ℝ] ℝ × (ℝ × F))
    (he : ∀ i ∈ s, MeasurePreserving (e i) volume (volume.prod (volume.prod volume)))
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ} (a b : ι → ℝ)
    (hf : MemW1pWitness 2 f (Ω \ finiteTwoNormalPlanes s e a b)) :
    (∫ x in Ω, |f x| ^ 2) = (∫ x in Ω \ finiteTwoNormalPlanes s e a b, |f x| ^ 2) ∧
    (∫ x in Ω, ‖(hf.removeFiniteTwoNormalPlanes s e he hΩ a b).weakGrad x‖ ^ 2) =
      (∫ x in Ω \ finiteTwoNormalPlanes s e a b, ‖hf.weakGrad x‖ ^ 2) := by
  simp only [restrict_sdiff_finiteTwoNormalPlanes s e he Ω a b,
    MemW1pWitness.removeFiniteTwoNormalPlanes_weakGrad, and_self]

end DeGiorgi
end

noncomputable section
open Set MeasureTheory Module
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} {ι : Type*}
local notation "E" => EuclideanSpace ℝ (Fin (d + 2))
local notation "F" => EuclideanSpace ℝ (Fin d)

private theorem finiteAffinePlanes_coordinates [Fintype ι]
    (P : ι → AffineSubspace ℝ E) (hne : ∀ i, (P i : Set E).Nonempty)
    (hdim : ∀ i, finrank ℝ (P i).direction = d) :
    ∃ (e : ι → E ≃L[ℝ] ℝ × (ℝ × F)) (a b : ι → ℝ),
      (∀ i, MeasurePreserving (e i) volume (volume.prod (volume.prod volume))) ∧
      (⋃ i, (P i : Set E)) = finiteTwoNormalPlanes Finset.univ e a b := by
  classical
  choose e a b he hP using fun i =>
    (P i).exists_measurePreserving_twoNormalCoordinates (hne i) (hdim i)
  refine ⟨e, a, b, he, ?_⟩
  simp only [finiteTwoNormalPlanes, Finset.mem_univ, iUnion_true, hP]

variable [Finite ι]

/-- A finite union of actual affine planes of codimension two is null. -/
theorem measure_iUnion_affinePlanes_codimensionTwo_eq_zero
    (P : ι → AffineSubspace ℝ E) (hne : ∀ i, (P i : Set E).Nonempty)
    (hdim : ∀ i, finrank ℝ (P i).direction = d) :
    volume (⋃ i, (P i : Set E)) = 0 := by
  let := Fintype.ofFinite ι
  obtain ⟨e, a, b, he, hP⟩ := finiteAffinePlanes_coordinates P hne hdim
  rw [hP]
  exact measure_finiteTwoNormalPlanes_eq_zero Finset.univ e (fun i _ => he i) a b

private theorem restrict_sdiff_iUnion_affinePlanes
    (P : ι → AffineSubspace ℝ E) (hne : ∀ i, (P i : Set E).Nonempty)
    (hdim : ∀ i, finrank ℝ (P i).direction = d) (Ω : Set E) :
    volume.restrict (Ω \ ⋃ i, (P i : Set E)) = volume.restrict Ω := by
  apply Measure.restrict_congr_set
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (measure_iUnion_affinePlanes_codimensionTwo_eq_zero P hne hdim)] with x hx
  simp only [Set.mem_sdiff, hx, not_false_eq_true, and_true]

/-- The actual weak identity extends across finitely many affine planes of
codimension two; no chart, boundary trace or boundedness of the function is
required from the caller. -/
theorem MemW1pWitness.hasWeakGrad_removeFiniteAffinePlanes
    (P : ι → AffineSubspace ℝ E) (hne : ∀ i, (P i : Set E).Nonempty)
    (hdim : ∀ i, finrank ℝ (P i).direction = d)
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ}
    (hf : MemW1pWitness 2 f (Ω \ ⋃ i, (P i : Set E))) :
    HasWeakGrad hf.weakGrad f Ω := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨e, a, b, he, hP⟩ := finiteAffinePlanes_coordinates P hne hdim
  let hp : MemW1pWitness 2 f (Ω \ finiteTwoNormalPlanes Finset.univ e a b) :=
    { memLp := by simpa only [← hP] using hf.memLp
      weakGrad := hf.weakGrad
      weakGrad_component_memLp := fun j => by
        simpa only [← hP] using hf.weakGrad_component_memLp j
      isWeakGrad := by simpa only [← hP] using hf.isWeakGrad }
  exact hp.hasWeakGrad_removeFiniteTwoNormalPlanes Finset.univ e (fun i _ => he i) hΩ a b

/-- Remove a finite family of actual affine codimension-two planes, retaining
the exact representative and stored weak gradient. -/
def MemW1pWitness.removeFiniteAffinePlanes
    (P : ι → AffineSubspace ℝ E) (hne : ∀ i, (P i : Set E).Nonempty)
    (hdim : ∀ i, finrank ℝ (P i).direction = d)
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ}
    (hf : MemW1pWitness 2 f (Ω \ ⋃ i, (P i : Set E))) :
    MemW1pWitness 2 f Ω where
  memLp := by simpa only [restrict_sdiff_iUnion_affinePlanes P hne hdim Ω] using hf.memLp
  weakGrad := hf.weakGrad
  weakGrad_component_memLp := fun i => by
    simpa only [restrict_sdiff_iUnion_affinePlanes P hne hdim Ω] using
      hf.weakGrad_component_memLp i
  isWeakGrad := hf.hasWeakGrad_removeFiniteAffinePlanes P hne hdim hΩ

@[simp]
theorem MemW1pWitness.removeFiniteAffinePlanes_weakGrad
    (P : ι → AffineSubspace ℝ E) (hne : ∀ i, (P i : Set E).Nonempty)
    (hdim : ∀ i, finrank ℝ (P i).direction = d)
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ}
    (hf : MemW1pWitness 2 f (Ω \ ⋃ i, (P i : Set E))) :
    (hf.removeFiniteAffinePlanes P hne hdim hΩ).weakGrad = hf.weakGrad := rfl

/-- The original value and gradient energy integrals are exactly preserved. -/
theorem MemW1pWitness.removeFiniteAffinePlanes_integrals
    (P : ι → AffineSubspace ℝ E) (hne : ∀ i, (P i : Set E).Nonempty)
    (hdim : ∀ i, finrank ℝ (P i).direction = d)
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → ℝ}
    (hf : MemW1pWitness 2 f (Ω \ ⋃ i, (P i : Set E))) :
    (∫ x in Ω, |f x| ^ 2) = (∫ x in Ω \ ⋃ i, (P i : Set E), |f x| ^ 2) ∧
    (∫ x in Ω, ‖(hf.removeFiniteAffinePlanes P hne hdim hΩ).weakGrad x‖ ^ 2) =
      (∫ x in Ω \ ⋃ i, (P i : Set E), ‖hf.weakGrad x‖ ^ 2) := by
  simp only [restrict_sdiff_iUnion_affinePlanes P hne hdim Ω,
    MemW1pWitness.removeFiniteAffinePlanes_weakGrad, and_self]

end DeGiorgi
end
