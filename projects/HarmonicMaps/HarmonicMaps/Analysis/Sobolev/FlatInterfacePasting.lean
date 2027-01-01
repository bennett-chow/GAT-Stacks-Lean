/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.BoundaryLayer
import HarmonicMaps.Analysis.Sobolev.WeakTest
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Sobolev pasting across a flat interface

The genuine smooth cutoff produces weak half-space identities and their flux
limits from the supplied Sobolev witnesses. Actual common one-sided L² traces
cancel the opposite boundary terms. The resulting witness retains the same
function and the literal piecewise weak gradient, with exact energy addition.
No agreement of normal derivatives or of neighborhoods of the interface is
required.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.CutoffProfile

/-- The derivative of the existing cutoff profile is a genuine compactly
supported continuous boundary-layer weight on `[1,2]`. -/
private theorem neg_deriv_boundaryLayer_properties :
    Continuous (fun t : ℝ => -deriv value t) ∧
      HasCompactSupport (fun t : ℝ => -deriv value t) ∧
      tsupport (fun t : ℝ => -deriv value t) ⊆ Icc (1 : ℝ) 2 := by
  have hc : Continuous (fun t : ℝ => -deriv value t) :=
    (contDiff.continuous_deriv (by simp)).neg
  have hs : tsupport (fun t : ℝ => -deriv value t) ⊆ Icc (1 : ℝ) 2 := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hout
    rcases not_and_or.mp hout with hlo | hhi
    · apply ht
      change -deriv value t = 0
      rw [deriv_zero_of_le (le_of_not_ge hlo), neg_zero]
    · apply ht
      change -deriv value t = 0
      rw [deriv_zero_of_ge (le_of_not_ge hhi), neg_zero]
  exact ⟨hc, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

end DifferentialGeometry.Analysis.CutoffProfile

namespace DeGiorgi

open DifferentialGeometry.Analysis

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem contDiff_interfaceCutoff (ℓ : E →L[ℝ] ℝ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E => 1 - CutoffProfile.value (ℓ x / ε)) :=
  contDiff_const.sub (CutoffProfile.contDiff.comp (ℓ.contDiff.div_const ε))

private theorem fderiv_interfaceCutoff (ℓ : E →L[ℝ] ℝ) (ε : ℝ) (x v : E) :
    fderiv ℝ (fun x : E => 1 - CutoffProfile.value (ℓ x / ε)) x v =
      ε⁻¹ * (-deriv CutoffProfile.value (ℓ x / ε)) * ℓ v := by
  have hlin : HasFDerivAt (fun x : E => ε⁻¹ * ℓ x) (ε⁻¹ • ℓ) x := by
    exact (ε⁻¹ • ℓ).hasFDerivAt
  have hd : HasFDerivAt
      (fun y : E => 1 - CutoffProfile.value (ε⁻¹ * ℓ y))
      (-(deriv CutoffProfile.value (ε⁻¹ * ℓ x) • (ε⁻¹ • ℓ))) x := by
    have hs : HasDerivAt CutoffProfile.value
        (deriv CutoffProfile.value (ε⁻¹ * ℓ x)) (ε⁻¹ * ℓ x) :=
      ((CutoffProfile.contDiff.differentiable (by simp)) (ε⁻¹ * ℓ x)).hasDerivAt
    simpa only [Function.comp_def] using (hs.comp_hasFDerivAt x hlin).const_sub 1
  have heq : (fun y : E => 1 - CutoffProfile.value (ℓ y / ε)) =
      (fun y : E => 1 - CutoffProfile.value (ε⁻¹ * ℓ y)) := by
    funext y
    rw [div_eq_mul_inv, mul_comm (ℓ y) ε⁻¹]
  rw [heq, hd.fderiv]
  simp only [neg_apply, smul_apply,
    smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm (ℓ x) ε⁻¹]
  ring

private theorem tsupport_interfaceCutoff_subset (ℓ : E →L[ℝ] ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    tsupport (fun x : E => 1 - CutoffProfile.value (ℓ x / ε)) ⊆
      {x | ε ≤ ℓ x} := by
  apply closure_minimal _ (isClosed_le continuous_const ℓ.continuous)
  intro x hx
  by_contra hout
  have hratio : ℓ x / ε ≤ 1 := (div_le_one hε).mpr (le_of_not_ge hout)
  apply hx
  change 1 - CutoffProfile.value (ℓ x / ε) = 0
  rw [CutoffProfile.one_of_le_one hratio, sub_self]

private theorem interfaceCutoff_mem_Icc (ℓ : E →L[ℝ] ℝ) (ε : ℝ) (x : E) :
    0 ≤ 1 - CutoffProfile.value (ℓ x / ε) ∧
      1 - CutoffProfile.value (ℓ x / ε) ≤ 1 := by
  have h := CutoffProfile.mem_Icc (ℓ x / ε)
  constructor <;> linarith [h.1, h.2]

private theorem tendsto_interfaceCutoff_one (ℓ : E →L[ℝ] ℝ) {x : E}
    (hx : 0 < ℓ x) :
    Tendsto (fun ε : ℝ => 1 - CutoffProfile.value (ℓ x / ε))
      (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hx))] with ε hε hsmall
  change 0 < ε at hε
  change ε < ℓ x / 2 at hsmall
  have hratio : 2 ≤ ℓ x / ε := (le_div_iff₀ hε).mpr (by linarith)
  rw [CutoffProfile.zero_of_two_le hratio, sub_zero]

private theorem tendsto_integral_mul_interfaceCutoff (ℓ : E →L[ℝ] ℝ)
    {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ)
    (hpos : ∀ᵐ x ∂μ, 0 < ℓ x) :
    Tendsto (fun ε : ℝ => ∫ x, f x * (1 - CutoffProfile.value (ℓ x / ε)) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
  · exact Eventually.of_forall fun ε => hf.aestronglyMeasurable.mul
      (contDiff_interfaceCutoff ℓ ε).continuous.aestronglyMeasurable
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (1 - _),
        abs_of_nonneg (interfaceCutoff_mem_Icc ℓ ε x).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (interfaceCutoff_mem_Icc ℓ ε x).2
  · exact hf.norm
  · filter_upwards [hpos] with x hx
    simpa only [mul_one] using (tendsto_interfaceCutoff_one ℓ hx).const_mul (f x)

/-- Test an actual half-domain H1 witness with the constructed cutoff. The
normal linear functional may be replaced by its negative for the other side.
Its value on the coordinate vector records the actual sign of the layer. -/
theorem MemW1pWitness.interface_cutoff_weak_identity
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {u φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (ℓ : E →L[ℝ] ℝ) (hu : MemW1pWitness 2 u (Ω ∩ {x | 0 < ℓ x}))
    (i : Fin d) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ε⁻¹ * (∫ x in Ω ∩ {x | 0 < ℓ x},
      u x * φ x * (-deriv CutoffProfile.value (ℓ x / ε)) *
        ℓ (EuclideanSpace.single i 1)) =
      -(∫ x in Ω ∩ {x | 0 < ℓ x},
        hu.weakGrad x i * φ x * (1 - CutoffProfile.value (ℓ x / ε))) -
      ∫ x in Ω ∩ {x | 0 < ℓ x},
        u x * fderiv ℝ φ x (EuclideanSpace.single i 1) *
          (1 - CutoffProfile.value (ℓ x / ε)) := by
  let η : E → ℝ := fun x => 1 - CutoffProfile.value (ℓ x / ε)
  have hη := contDiff_interfaceCutoff ℓ ε
  have hs : tsupport (fun x => φ x * η x) ⊆ Ω ∩ {x | 0 < ℓ x} := by
    intro x hx
    refine ⟨hφs (tsupport_mul_subset_left hx), ?_⟩
    exact lt_of_lt_of_le hε
      (tsupport_interfaceCutoff_subset ℓ hε (tsupport_mul_subset_right hx))
  have h := hu.integral_mul_smooth_cutoff i hφ hφc hη hs
  have heq : (∫ x in Ω ∩ {x | 0 < ℓ x},
        u x * φ x * fderiv ℝ η x (EuclideanSpace.single i 1)) =
      ε⁻¹ * (∫ x in Ω ∩ {x | 0 < ℓ x},
        u x * φ x * (-deriv CutoffProfile.value (ℓ x / ε)) *
          ℓ (EuclideanSpace.single i 1)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      rw [show fderiv ℝ η x (EuclideanSpace.single i 1) =
          ε⁻¹ * (-deriv CutoffProfile.value (ℓ x / ε)) *
            ℓ (EuclideanSpace.single i 1) from fderiv_interfaceCutoff ℓ ε x _]
      ring
  rw [heq] at h
  exact h

/-- The actual smooth-cutoff flux tends to the uncut weak residual. Ordinary
bulk terms converge from the supplied H1 witness and compact smooth test alone.
The theorem does not assume or conclude an interface trace or a pasted gradient. -/
theorem MemW1pWitness.tendsto_interface_cutoff_flux
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u φ : EuclideanSpace ℝ (Fin d) → ℝ} (ℓ : E →L[ℝ] ℝ)
    (hu : MemW1pWitness 2 u (Ω ∩ {x | 0 < ℓ x}))
    (i : Fin d) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    Tendsto (fun ε : ℝ => ε⁻¹ *
      (∫ x in Ω ∩ {x | 0 < ℓ x},
        u x * φ x * (-deriv CutoffProfile.value (ℓ x / ε)) *
          ℓ (EuclideanSpace.single i 1)))
      (𝓝[>] 0)
      (𝓝 (-(∫ x in Ω ∩ {x | 0 < ℓ x}, hu.weakGrad x i * φ x) -
        ∫ x in Ω ∩ {x | 0 < ℓ x},
          u x * fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
  have hpos : ∀ᵐ x ∂volume.restrict (Ω ∩ {x | 0 < ℓ x}), 0 < ℓ x := by
    filter_upwards [ae_restrict_mem
      (hΩ.inter (isOpen_lt continuous_const ℓ.continuous)).measurableSet] with x hx
    exact hx.2
  have hI : IntegrableOn
      (fun x => u x * fderiv ℝ φ x (EuclideanSpace.single i 1))
      (Ω ∩ {x | 0 < ℓ x}) :=
    (hu.memLp.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) _)
  have hJ : IntegrableOn (fun x => hu.weakGrad x i * φ x)
      (Ω ∩ {x | 0 < ℓ x}) :=
    ((hu.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
      |>.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have hlim := (tendsto_integral_mul_interfaceCutoff ℓ hJ hpos).neg.sub
    (tendsto_integral_mul_interfaceCutoff ℓ hI hpos)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hu.interface_cutoff_weak_identity ℓ i hφ hφc hφs hε).symm

/-- Tangential coordinate weak identities pass across the artificial cutoff
without a boundary term; no trace hypothesis is required for this direction. -/
theorem MemW1pWitness.integral_tangential_test_eq_neg
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u φ : EuclideanSpace ℝ (Fin d) → ℝ} (ℓ : E →L[ℝ] ℝ)
    (hu : MemW1pWitness 2 u (Ω ∩ {x | 0 < ℓ x}))
    (i : Fin d) (hi : ℓ (EuclideanSpace.single i 1) = 0)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    (∫ x in Ω ∩ {x | 0 < ℓ x},
      u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      -∫ x in Ω ∩ {x | 0 < ℓ x}, hu.weakGrad x i * φ x := by
  have hlim := hu.tendsto_interface_cutoff_flux hΩ ℓ i hφ hφc hφs
  simp only [hi, mul_zero, integral_zero] at hlim
  have hz := tendsto_nhds_unique hlim tendsto_const_nhds
  linarith only [hz]

end DeGiorgi

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

private theorem cylinder_measurePreserving {d : ℕ}
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d))
    (he : MeasurePreserving e) (a b : ℝ) (B : Set (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving e (volume.restrict (e ⁻¹' (Ioo a b ×ˢ B)))
      ((volume.restrict (Ioo a b)).prod (volume.restrict B)) := by
  have h := he.restrict_preimage_emb e.toHomeomorph.measurableEmbedding (Ioo a b ×ˢ B)
  simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using h

private theorem cylinder_measure_split {d : ℕ}
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d))
    (he : MeasurePreserving e) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (B : Set (EuclideanSpace ℝ (Fin d))) :
    volume.restrict (e ⁻¹' (Ioo (-a) b ×ˢ B)) =
      volume.restrict (e ⁻¹' (Ioo (-a) 0 ×ˢ B)) +
        volume.restrict (e ⁻¹' (Ioo 0 b ×ˢ B)) := by
  have hs : (volume : Measure ℝ).restrict (Ioo (-a) b) =
      volume.restrict (Ioo (-a) 0) + volume.restrict (Ioo 0 b) := by
    simp only [restrict_Ioo_eq_restrict_Ioc]
    rw [← Ioc_union_Ioc_eq_Ioc (show -a ≤ 0 by linarith) hb.le,
      Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  apply e.toHomeomorph.measurableEmbedding.map_injective
  change Measure.map e (volume.restrict (e ⁻¹' (Ioo (-a) b ×ˢ B))) =
    Measure.map e (volume.restrict (e ⁻¹' (Ioo (-a) 0 ×ˢ B)) +
      volume.restrict (e ⁻¹' (Ioo 0 b ×ˢ B)))
  have heMeas : Measurable e := e.continuous.measurable
  rw [Measure.map_add _ _ heMeas,
    (cylinder_measurePreserving e he (-a) b B).map_eq,
    (cylinder_measurePreserving e he (-a) 0 B).map_eq,
    (cylinder_measurePreserving e he 0 b B).map_eq,
    hs, Measure.add_prod]

private theorem memLp_two_add_measure {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp f 2 ν) :
    MemLp f 2 (μ + ν) := by
  apply (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.add_measure hg.aestronglyMeasurable)).2
  exact hf.integrable_sq.add_measure hg.integrable_sq

private theorem common_trace_sum_weak_identity
    {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsOpen B)
    [IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict B)]
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d))
    (he : MeasurePreserving e) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (huMinus : MemW1pWitness 2 u (e ⁻¹' (Ioo (-a) 0 ×ˢ B)))
    (huPlus : MemW1pWitness 2 u (e ⁻¹' (Ioo 0 b ×ˢ B)))
    {τ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hτ : MemLp τ 2 (volume.restrict B))
    (hsMinus : ∀ t ∈ Ioo 0 a,
      MemLp (fun x => u (e.symm (-t, x))) 2 (volume.restrict B))
    (hsPlus : ∀ t ∈ Ioo 0 b,
      MemLp (fun x => u (e.symm (t, x))) 2 (volume.restrict B))
    (htraceMinus : Tendsto
      (fun t => eLpNorm (fun x => u (e.symm (-t, x)) - τ x) 2 (volume.restrict B))
      (𝓝[>] 0) (𝓝 0))
    (htracePlus : Tendsto
      (fun t => eLpNorm (fun x => u (e.symm (t, x)) - τ x) 2 (volume.restrict B))
      (𝓝[>] 0) (𝓝 0))
    (i : Fin (d + 1)) {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ e ⁻¹' (Ioo (-a) b ×ˢ B)) :
    (∫ x in e ⁻¹' (Ioo (-a) 0 ×ˢ B),
      u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) +
      (∫ x in e ⁻¹' (Ioo 0 b ×ˢ B),
        u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      -((∫ x in e ⁻¹' (Ioo (-a) 0 ×ˢ B), huMinus.weakGrad x i * φ x) +
        ∫ x in e ⁻¹' (Ioo 0 b ×ˢ B), huPlus.weakGrad x i * φ x) := by
  let Ω := e ⁻¹' (Ioo (-a) b ×ˢ B)
  let ℓ : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp e.toContinuousLinearMap
  have hΩ : IsOpen Ω := (isOpen_Ioo.prod hB).preimage e.continuous
  have hPeq : Ω ∩ {x | 0 < ℓ x} = e ⁻¹' (Ioo 0 b ×ˢ B) := by
    ext x
    change (((-a < (e x).1 ∧ (e x).1 < b) ∧ (e x).2 ∈ B) ∧ 0 < (e x).1) ↔
      ((0 < (e x).1 ∧ (e x).1 < b) ∧ (e x).2 ∈ B)
    constructor
    · intro hx
      exact ⟨⟨hx.2, hx.1.1.2⟩, hx.1.2⟩
    · intro hx
      exact ⟨⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩, hx.1.1⟩
  have hMeq : Ω ∩ {x | 0 < (-ℓ) x} = e ⁻¹' (Ioo (-a) 0 ×ˢ B) := by
    ext x
    change (((-a < (e x).1 ∧ (e x).1 < b) ∧ (e x).2 ∈ B) ∧ 0 < -(e x).1) ↔
      ((-a < (e x).1 ∧ (e x).1 < 0) ∧ (e x).2 ∈ B)
    constructor
    · intro hx
      exact ⟨⟨hx.1.1.1, by linarith [hx.2]⟩, hx.1.2⟩
    · intro hx
      exact ⟨⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩, by linarith [hx.1.2]⟩
  have hpWeak := MemW1pWitness.tendsto_interface_cutoff_flux hΩ ℓ
    (huPlus.restrict (hΩ.inter (isOpen_lt continuous_const ℓ.continuous)) hPeq.subset)
    i hφ hφc hφs
  have hmWeak := MemW1pWitness.tendsto_interface_cutoff_flux hΩ (-ℓ)
    (huMinus.restrict (hΩ.inter (isOpen_lt continuous_const (-ℓ).continuous)) hMeq.subset)
    i hφ hφc hφs
  simp only [MemW1pWitness.restrict, hPeq] at hpWeak
  simp only [MemW1pWitness.restrict, hMeq] at hmWeak
  let k : ℝ → ℝ := fun t => -deriv DifferentialGeometry.Analysis.CutoffProfile.value t
  obtain ⟨hk, hkc, hkt⟩ :=
    DifferentialGeometry.Analysis.CutoffProfile.neg_deriv_boundaryLayer_properties
  have hks : Function.support k ⊆ Icc (1 : ℝ) 2 :=
    (subset_tsupport k).trans hkt
  let r : (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _)
  let er := e.trans r
  have hr : MeasurePreserving r := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have her : MeasurePreserving er := hr.comp he
  have her_apply (x) : er x = (-(e x).1, (e x).2) := rfl
  have her_symm (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      er.symm p = e.symm (-p.1, p.2) := rfl
  have hR : er ⁻¹' (Ioo 0 a ×ˢ B) = e ⁻¹' (Ioo (-a) 0 ×ˢ B) := by
    ext x
    rw [mem_preimage, her_apply]
    change ((0 < -(e x).1 ∧ -(e x).1 < a) ∧ (e x).2 ∈ B) ↔
      ((-a < (e x).1 ∧ (e x).1 < 0) ∧ (e x).2 ∈ B)
    constructor <;> intro hx <;> refine ⟨?_, hx.2⟩ <;> constructor <;>
      linarith [hx.1.1, hx.1.2]
  have huR : MemLp u 2 (volume.restrict (er ⁻¹' (Ioo 0 a ×ˢ B))) := by
    rw [hR]
    exact huMinus.memLp
  have hsR : ∀ t ∈ Ioo 0 a,
      MemLp (fun x => u (er.symm (t, x))) 2 (volume.restrict B) := by
    simpa only [her_symm] using hsMinus
  have htR : Tendsto
      (fun t => eLpNorm (fun x => u (er.symm (t, x)) - τ x) 2 (volume.restrict B))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [her_symm] using htraceMinus
  have hp := tendsto_euclideanCylinder_boundaryLayer e he hb huPlus.memLp
    hsPlus hτ htracePlus (hφ.of_le (by simp)) hφc hk hkc hks
  have hm := tendsto_euclideanCylinder_boundaryLayer er her ha huR
    hsR hτ htR (hφ.of_le (by simp)) hφc hk hkc hks
  simp only [hR, her_apply, her_symm, neg_zero] at hm
  let T : ℝ := (∫ s, k s) * ∫ x in B, τ x * φ (e.symm (0, x))
  have hpFlux : Tendsto (fun ε : ℝ => ε⁻¹ *
      (∫ x in e ⁻¹' (Ioo 0 b ×ˢ B), u x * φ x * k (ℓ x / ε) *
        ℓ (EuclideanSpace.single i 1))) (𝓝[>] 0) (𝓝 (T * ℓ (EuclideanSpace.single i 1))) := by
    apply (hp.mul_const (ℓ (EuclideanSpace.single i 1))).congr'
    exact Eventually.of_forall fun ε => by
      change (ε⁻¹ * ∫ x in e ⁻¹' (Ioo 0 b ×ˢ B),
        u x * φ x * k ((e x).1 / ε)) * ℓ (EuclideanSpace.single i 1) =
        ε⁻¹ * (∫ x in e ⁻¹' (Ioo 0 b ×ˢ B),
          u x * φ x * k ((e x).1 / ε) * ℓ (EuclideanSpace.single i 1))
      rw [integral_mul_const]
      ring
  have hmFlux : Tendsto (fun ε : ℝ => ε⁻¹ *
      (∫ x in e ⁻¹' (Ioo (-a) 0 ×ˢ B), u x * φ x * k ((-ℓ) x / ε) *
        (-ℓ) (EuclideanSpace.single i 1))) (𝓝[>] 0)
      (𝓝 (T * (-ℓ) (EuclideanSpace.single i 1))) := by
    apply (hm.mul_const ((-ℓ) (EuclideanSpace.single i 1))).congr'
    exact Eventually.of_forall fun ε => by
      change (ε⁻¹ * ∫ x in e ⁻¹' (Ioo (-a) 0 ×ˢ B),
        u x * φ x * k (-(e x).1 / ε)) * (-ℓ) (EuclideanSpace.single i 1) =
        ε⁻¹ * (∫ x in e ⁻¹' (Ioo (-a) 0 ×ˢ B),
          u x * φ x * k (-(e x).1 / ε) * (-ℓ) (EuclideanSpace.single i 1))
      rw [integral_mul_const]
      ring
  have hpEq := tendsto_nhds_unique hpWeak hpFlux
  have hmEq := tendsto_nhds_unique hmWeak hmFlux
  have hsign : T * (-ℓ) (EuclideanSpace.single i 1) =
      -(T * ℓ (EuclideanSpace.single i 1)) := by
    rw [neg_apply, mul_neg]
  rw [hsign] at hmEq
  linarith only [hpEq, hmEq]

private theorem pasted_gradient_ae_minus {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsOpen B)
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d))
    (a : ℝ) (gMinus gPlus : EuclideanSpace ℝ (Fin (d + 1)) →
      EuclideanSpace ℝ (Fin (d + 1))) :
    (fun x => if (e x).1 < 0 then gMinus x else gPlus x) =ᵐ[
      volume.restrict (e ⁻¹' (Ioo (-a) 0 ×ˢ B))] gMinus := by
  filter_upwards [ae_restrict_mem ((isOpen_Ioo.prod hB).preimage e.continuous).measurableSet]
    with x hx
  exact ite_eq_left (show (e x).1 < 0 from hx.1.2)

private theorem pasted_gradient_ae_plus {d : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsOpen B)
    (e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d))
    (b : ℝ) (gMinus gPlus : EuclideanSpace ℝ (Fin (d + 1)) →
      EuclideanSpace ℝ (Fin (d + 1))) :
    (fun x => if (e x).1 < 0 then gMinus x else gPlus x) =ᵐ[
      volume.restrict (e ⁻¹' (Ioo 0 b ×ˢ B))] gPlus := by
  filter_upwards [ae_restrict_mem ((isOpen_Ioo.prod hB).preimage e.continuous).measurableSet]
    with x hx
  exact ite_eq_right (not_lt.mpr (show 0 ≤ (e x).1 from hx.1.1.le))

private theorem integrable_mul_compact_test {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) : IntegrableOn (fun x => f x * φ x) Ω := by
  have hfLoc := hf.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simpa only [IntegrableOn, smul_eq_mul] using
    hfLoc.integrable_smul_right_of_hasCompactSupport hφ hφc

namespace MemW1pWitness

variable {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsOpen B)
  [IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict B)]
  (e : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d))
  (he : MeasurePreserving e) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
  {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
  (huMinus : MemW1pWitness 2 u (e ⁻¹' (Ioo (-a) 0 ×ˢ B)))
  (huPlus : MemW1pWitness 2 u (e ⁻¹' (Ioo 0 b ×ˢ B)))
  {τ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hτ : MemLp τ 2 (volume.restrict B))
  (hsMinus : ∀ t ∈ Ioo 0 a,
    MemLp (fun x => u (e.symm (-t, x))) 2 (volume.restrict B))
  (hsPlus : ∀ t ∈ Ioo 0 b,
    MemLp (fun x => u (e.symm (t, x))) 2 (volume.restrict B))
  (htraceMinus : Tendsto
    (fun t => eLpNorm (fun x => u (e.symm (-t, x)) - τ x) 2 (volume.restrict B))
    (𝓝[>] 0) (𝓝 0))
  (htracePlus : Tendsto
    (fun t => eLpNorm (fun x => u (e.symm (t, x)) - τ x) 2 (volume.restrict B))
    (𝓝[>] 0) (𝓝 0))

/-- Two actual Sobolev witnesses for the same representative paste across a flat
interface when their inward slices converge in L² to the same trace. The stored
gradient is the literal piecewise choice of the supplied gradients. -/
def pasteCylinder : MemW1pWitness 2 u (e ⁻¹' (Ioo (-a) b ×ˢ B)) where
  memLp := by
    rw [cylinder_measure_split e he ha hb B]
    exact memLp_two_add_measure huMinus.memLp huPlus.memLp
  weakGrad := fun x => if (e x).1 < 0 then huMinus.weakGrad x else huPlus.weakGrad x
  weakGrad_component_memLp := by
    intro i
    rw [cylinder_measure_split e he ha hb B]
    apply memLp_two_add_measure
    · apply MemLp.ae_eq _ (huMinus.weakGrad_component_memLp i)
      filter_upwards [pasted_gradient_ae_minus hB e a huMinus.weakGrad huPlus.weakGrad]
        with x hx
      exact (congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v i) hx).symm
    · apply MemLp.ae_eq _ (huPlus.weakGrad_component_memLp i)
      filter_upwards [pasted_gradient_ae_plus hB e b huMinus.weakGrad huPlus.weakGrad]
        with x hx
      exact (congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v i) hx).symm
  isWeakGrad := by
    intro i φ hφ hφc hφs
    have hdc : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdcomp := hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    have hIM := integrable_mul_compact_test huMinus.memLp hdc hdcomp
    have hIP := integrable_mul_compact_test huPlus.memLp hdc hdcomp
    have hJM := integrable_mul_compact_test
      (huMinus.weakGrad_component_memLp i) hφ.continuous hφc
    have hJP := integrable_mul_compact_test
      (huPlus.weakGrad_component_memLp i) hφ.continuous hφc
    have hGM : (fun x => (if (e x).1 < 0 then huMinus.weakGrad x else
        huPlus.weakGrad x) i * φ x) =ᵐ[volume.restrict (e ⁻¹' (Ioo (-a) 0 ×ˢ B))]
        (fun x => huMinus.weakGrad x i * φ x) := by
      filter_upwards [pasted_gradient_ae_minus hB e a huMinus.weakGrad huPlus.weakGrad]
        with x hx
      rw [hx]
    have hGP : (fun x => (if (e x).1 < 0 then huMinus.weakGrad x else
        huPlus.weakGrad x) i * φ x) =ᵐ[volume.restrict (e ⁻¹' (Ioo 0 b ×ˢ B))]
        (fun x => huPlus.weakGrad x i * φ x) := by
      filter_upwards [pasted_gradient_ae_plus hB e b huMinus.weakGrad huPlus.weakGrad]
        with x hx
      rw [hx]
    change (∫ x in e ⁻¹' (Ioo (-a) b ×ˢ B),
      u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      -(∫ x in e ⁻¹' (Ioo (-a) b ×ˢ B),
        (if (e x).1 < 0 then huMinus.weakGrad x else huPlus.weakGrad x) i * φ x)
    rw [cylinder_measure_split e he ha hb B, integral_add_measure hIM hIP,
      integral_add_measure (hJM.congr hGM.symm) (hJP.congr hGP.symm),
      integral_congr_ae hGM, integral_congr_ae hGP]
    exact common_trace_sum_weak_identity hB e he ha hb huMinus huPlus
      hτ hsMinus hsPlus htraceMinus htracePlus i hφ hφc hφs

/-- The pasted witness retains the supplied weak-gradient values on each side. -/
theorem pasteCylinder_weakGrad (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (pasteCylinder hB e he ha hb huMinus huPlus hτ hsMinus hsPlus
      htraceMinus htracePlus).weakGrad x =
      if (e x).1 < 0 then huMinus.weakGrad x else huPlus.weakGrad x := rfl

/-- Pasting with a common L² trace adds the two actual Dirichlet energies. -/
theorem integral_sq_norm_weakGrad_pasteCylinder :
    (∫ x in e ⁻¹' (Ioo (-a) b ×ˢ B),
      ‖(pasteCylinder hB e he ha hb huMinus huPlus hτ hsMinus hsPlus
        htraceMinus htracePlus).weakGrad x‖ ^ 2) =
      (∫ x in e ⁻¹' (Ioo (-a) 0 ×ˢ B), ‖huMinus.weakGrad x‖ ^ 2) +
        ∫ x in e ⁻¹' (Ioo 0 b ×ˢ B), ‖huPlus.weakGrad x‖ ^ 2 := by
  have hM : (fun x => ‖(pasteCylinder hB e he ha hb huMinus huPlus hτ hsMinus hsPlus
      htraceMinus htracePlus).weakGrad x‖ ^ 2) =ᵐ[
      volume.restrict (e ⁻¹' (Ioo (-a) 0 ×ˢ B))]
      (fun x => ‖huMinus.weakGrad x‖ ^ 2) := by
    filter_upwards [pasted_gradient_ae_minus hB e a huMinus.weakGrad huPlus.weakGrad]
      with x hx
    rw [pasteCylinder_weakGrad, hx]
  have hP : (fun x => ‖(pasteCylinder hB e he ha hb huMinus huPlus hτ hsMinus hsPlus
      htraceMinus htracePlus).weakGrad x‖ ^ 2) =ᵐ[
      volume.restrict (e ⁻¹' (Ioo 0 b ×ˢ B))]
      (fun x => ‖huPlus.weakGrad x‖ ^ 2) := by
    filter_upwards [pasted_gradient_ae_plus hB e b huMinus.weakGrad huPlus.weakGrad]
      with x hx
    rw [pasteCylinder_weakGrad, hx]
  rw [cylinder_measure_split e he ha hb B,
    integral_add_measure (huMinus.weakGrad_memLp.norm.integrable_sq.congr hM.symm)
      (huPlus.weakGrad_memLp.norm.integrable_sq.congr hP.symm),
    integral_congr_ae hM, integral_congr_ae hP]

end MemW1pWitness
end DeGiorgi

end
