/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.External.DeGiorgi.WeakFormulation.ExistenceTheory

/-! Poincare control for all zero-trace Sobolev functions on bounded open sets. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

/-- A bounded open Euclidean domain has one finite Poincare constant for
all actual H01 functions and every weak-gradient representative. No boundary
regularity is assumed; zero trace means the canonical smooth approximation. -/
theorem exists_poincare_bound_for_memH01 {Ω : Set E}
    (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → ℝ}, MemH01 u Ω →
      ∀ hu : MemW1pWitness 2 u Ω,
        ‖hu.memLp.toLp u‖ ≤ C * ‖gradLpOfWitness hu‖ := by
  obtain ⟨Cp, hCp, hP⟩ := smoothCompactSupport_L2_bound_on_bounded_ge_two hd hΩbdd
  refine ⟨Cp.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro u hu0 hu
  let μ := volume.restrict Ω
  obtain ⟨_, hw, φ, hφs, hφc, hφΩ, hφu, hφg⟩ := hu0
  let ht : ∀ n : ℕ, IsSmoothTestOn Ω (φ n) := fun n => ⟨hφs n, hφc n, hφΩ n⟩
  let hwφ : ∀ n : ℕ, MemW1pWitness 2 (φ n) Ω := fun n => smoothTestWitness hΩ (ht n)
  have hfun : Tendsto (fun n => (hwφ n).memLp.toLp (φ n)) atTop
      (𝓝 (hw.memLp.toLp u)) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := φ)
      (f_ℒp := fun n => (hwφ n).memLp) (f_lim := u) (f_lim_ℒp := hw.memLp)).2 hφu
  have hgradvec : Tendsto (fun n => eLpNorm (fun x => (hwφ n).weakGrad x - hw.weakGrad x)
      2 μ) atTop (𝓝 0) := by
    apply tendsto_eLpNorm_vector_of_componentwise
      (fun n i => ((hwφ n).weakGrad_component_memLp i).sub (hw.weakGrad_component_memLp i))
    intro i
    refine Tendsto.congr' (Eventually.of_forall fun n => ?_) (hφg i)
    apply eLpNorm_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [hwφ, smoothTestWitness, smoothGradField, PiLp.toLp_apply]
  have hgrad : Tendsto (fun n => gradLpOfWitness (hwφ n)) atTop
      (𝓝 (gradLpOfWitness hw)) := by
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (f := fun n => (hwφ n).weakGrad) (f_ℒp := fun n => (hwφ n).weakGrad_memLp)
      (f_lim := hw.weakGrad) (f_lim_ℒp := hw.weakGrad_memLp)).2 hgradvec
  have hbound (n : ℕ) : ‖(hwφ n).memLp.toLp (φ n)‖ ≤
      Cp.toReal * ‖gradLpOfWitness (hwφ n)‖ := by
    have hg : eLpNorm (smoothGradNorm (φ n)) 2 μ =
        eLpNorm (hwφ n).weakGrad 2 μ := by
      rw [← eLpNorm_norm (hwφ n).weakGrad (hwφ n).weakGrad_memLp.aestronglyMeasurable]
      congr 1
    have hh := hP (hφs n) (hφc n) (hφΩ n)
    change eLpNorm (φ n) 2 μ ≤ Cp * eLpNorm (smoothGradNorm (φ n)) 2 μ at hh
    rw [hg] at hh
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hCp.ne (hwφ n).weakGrad_memLp.eLpNorm_ne_top) hh
    rw [ENNReal.toReal_mul] at hr
    simpa only [gradLpOfWitness, Lp.norm_toLp] using hr
  have hh := le_of_tendsto_of_tendsto hfun.norm (hgrad.norm.const_mul Cp.toReal)
    (Eventually.of_forall hbound)
  have hfe : hw.memLp.toLp u = hu.memLp.toLp u := rfl
  have hge : gradLpOfWitness hw = gradLpOfWitness hu := by
    exact MemLp.toLp_congr hw.weakGrad_memLp hu.weakGrad_memLp (MemW1pWitness.ae_eq hΩ hw hu)
  rwa [hfe, hge] at hh
end DeGiorgi
