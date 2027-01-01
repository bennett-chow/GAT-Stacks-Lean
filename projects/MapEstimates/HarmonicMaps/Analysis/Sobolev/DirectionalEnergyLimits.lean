/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import HarmonicMaps.MeasureTheory.DirectionalEnergy
import DifferentialGeometry.External.DeGiorgi.WeakFormulation.SmoothTests

/-!
# Directional energy vanishing in weak Sobolev limits

For actual weakly convergent coordinate gradients, bounded measurable directions
preserve lower semicontinuity of directional energy. If these energies tend to
zero, the limiting weak directional derivative vanishes almost everywhere.

Source: Chow--Jiang--Naber, `Chapter4.tex`, `t:stationary_tangents`(2), especially
`eq 4.16 04202025`, snapshot `received-2026-10-23`. This proves the weak-limit
step; it does not assert pointwise radial invariance of an arbitrary representative
or stationarity of the limit map.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {us : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
  {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Directional Dirichlet energy is lower semicontinuous under actual weak H¹ convergence. -/
theorem integral_norm_weakDifferential_sq_le_liminf
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (hweak : ∀ a (F : Lp E 2 (volume.restrict Ω) →L[ℝ] ℝ),
      Tendsto (fun i => F (gradLpOfWitness (hus i a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a)))))
    {W : E → E} (hW : AEStronglyMeasurable W (volume.restrict Ω))
    {C : ℝ} (hC : ∀ᵐ x ∂volume.restrict Ω, ‖W x‖ ≤ C) :
    (∫ x in Ω, ‖weakDifferential hv x (W x)‖ ^ 2) ≤
      liminf (fun i => ∫ x in Ω, ‖weakDifferential (hus i) x (W x)‖ ^ 2) atTop := by
  have heq {w : E → EuclideanSpace ℝ (Fin n)}
      (hw : ∀ a, MemW1pWitness 2 (fun x => w x a) Ω) :
      (∫ x in Ω, ∑ a, (inner ℝ (gradLpOfWitness (hw a) x) (W x)) ^ 2) =
        ∫ x in Ω, ‖weakDifferential hw x (W x)‖ ^ 2 := by
    apply integral_congr_ae
    have hae (a : Fin n) : (fun x => gradLpOfWitness (hw a) x) =ᵐ[volume.restrict Ω]
        (hw a).weakGrad := (hw a).weakGrad_memLp.coeFn_toLp
    filter_upwards [ae_all_iff.mpr hae] with x hx
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro a _
    rw [hx a, weakDifferential_apply_component]
    simp only [Real.norm_eq_abs, sq_abs]
  simpa only [heq] using integral_sum_inner_sq_le_liminf_of_weak
    (fun i a => gradLpOfWitness (hus i a)) (fun a => gradLpOfWitness (hv a)) hweak hW hC

/-- Vanishing directional energy passes to the weak limit, as an a.e. derivative identity. -/
theorem weakDifferential_ae_eq_zero_of_tendsto_energy
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (hweak : ∀ a (F : Lp E 2 (volume.restrict Ω) →L[ℝ] ℝ),
      Tendsto (fun i => F (gradLpOfWitness (hus i a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a)))))
    {W : E → E} (hW : AEStronglyMeasurable W (volume.restrict Ω))
    {C : ℝ} (hC : ∀ᵐ x ∂volume.restrict Ω, ‖W x‖ ≤ C)
    (hzero : Tendsto (fun i => ∫ x in Ω, ‖weakDifferential (hus i) x (W x)‖ ^ 2)
      atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict Ω, weakDifferential hv x (W x) = 0 := by
  have hle := integral_norm_weakDifferential_sq_le_liminf hus hv hweak hW hC
  rw [hzero.liminf_eq] at hle
  have heq : (∫ x in Ω, ‖weakDifferential hv x (W x)‖ ^ 2) = 0 :=
    le_antisymm hle (integral_nonneg fun _ => sq_nonneg _)
  have hi := (memLp_weakDifferential_apply_of_memLp_top hv
    (memLp_top_of_bound hW C hC)).norm.integrable_sq
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp heq
  filter_upwards [hae] with x hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- On a bounded domain, vanishing radial energies pass to the weak limit map. -/
theorem weakDifferential_radial_ae_eq_zero_of_tendsto_energy
    (hΩb : Bornology.IsBounded Ω)
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (hweak : ∀ a (F : Lp E 2 (volume.restrict Ω) →L[ℝ] ℝ),
      Tendsto (fun i => F (gradLpOfWitness (hus i a))) atTop
        (𝓝 (F (gradLpOfWitness (hv a)))))
    (b : E)
    (hzero : Tendsto (fun i => ∫ x in Ω, ‖weakDifferential (hus i) x (x - b)‖ ^ 2)
      atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict Ω, weakDifferential hv x (x - b) = 0 := by
  obtain ⟨R, hR⟩ := hΩb.exists_norm_le
  apply weakDifferential_ae_eq_zero_of_tendsto_energy hus hv hweak (by fun_prop)
    (C := R + ‖b‖) _ hzero
  apply (ae_restrict_iff (measurableSet_le (by fun_prop) measurable_const)).mpr
  exact Eventually.of_forall fun x hx =>
    (norm_sub_le x b).trans (by gcongr; exact hR x hx)
end DeGiorgi
