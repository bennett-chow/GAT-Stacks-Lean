/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Localizing the characteristic cutoff in physical time and calibrated potential -/
noncomputable section
open Function Filter Set DifferentialGeometry
open scoped ContDiff Manifold Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- On a closed time slab the localization contributes exactly zero to the
characteristic derivative. The nonzero set of the multiplier is exactly the larger
open slab intersected with the strict potential sublevel. -/
theorem exists_time_potential_cutoff_on_characteristic
    (τ F : M → ℝ) (sτ : ContMDiff I 𝓘(ℝ) ∞ τ) (sF : ContMDiff I 𝓘(ℝ) ∞ F)
    (Z : (x : M) → TangentSpace I x) (conserved : ∀ x, mvfderiv I F x (Z x) = 0)
    {l a b u : ℝ} (la : l < a) (bu : b < u) (k : ℝ) :
    ∃ m : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ m ∧ (∀ x, m x ∈ Icc 0 1) ∧
      support m = τ ⁻¹' Ioo l u ∩ F ⁻¹' Iio (k+1) ∧
      (∀ x, τ x ∈ Icc a b → F x ≤ k → m x = 1) ∧
      ∀ (χ : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ χ → ∀ x, τ x ∈ Icc a b →
        mvfderiv I (fun y => m y * χ y) x (Z x) = m x * mvfderiv I χ x (Z x) := by
  obtain ⟨a',la',a'a⟩ := exists_between la
  obtain ⟨b',bb',b'u⟩ := exists_between bu
  have slab : Icc a' b' ⊆ Ioo l u := fun _ h => ⟨la'.trans_le h.1,h.2.trans_lt b'u⟩
  obtain ⟨θ,sθ,rθ,hθ,oneθ⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_Ioo isClosed_Icc slab
  obtain ⟨ψ,sψ,rψ,hψ,oneψ⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_Iio isClosed_Iic (show Iic k ⊆ Iio (k+1) from fun _ h =>
      lt_of_le_of_lt h (lt_add_of_pos_right k zero_lt_one))
  let m (x : M) := θ (τ x) * ψ (F x)
  have sm : ContMDiff I 𝓘(ℝ) ∞ m :=
    (sθ.contMDiff.comp sτ).mul (sψ.contMDiff.comp sF)
  refine ⟨m,sm,?_,?_,?_,?_⟩
  · intro x
    have ht := rθ (mem_range_self (τ x))
    have hp := rψ (mem_range_self (F x))
    exact ⟨mul_nonneg ht.1 hp.1,(mul_le_mul_of_nonneg_right ht.2 hp.1).trans
      (by simpa only [one_mul] using hp.2)⟩
  · ext x
    change θ (τ x) * ψ (F x) ≠ 0 ↔ τ x ∈ Ioo l u ∧ F x ∈ Iio (k+1)
    rw [← hθ,← hψ]
    exact mul_ne_zero_iff
  · intro x hx hk
    have h := (oneθ _).mp (show τ x ∈ Icc a' b' from ⟨a'a.le.trans hx.1,hx.2.trans bb'.le⟩)
    simp only [m,h,(oneψ _).mp hk,one_mul]
  · intro χ sχ x hx
    have core : τ x ∈ Ioo a' b' := ⟨a'a.trans_le hx.1,hx.2.trans_lt bb'⟩
    have eqNear : m =ᶠ[𝓝 x] ψ ∘ F := by
      filter_upwards [sτ.continuous.continuousAt (isOpen_Ioo.mem_nhds core)] with y hy
      simp only [m,(oneθ _).mp (Ioo_subset_Icc_self hy),one_mul,comp_apply]
    have deriv := DFunLike.congr_fun (eqNear.mfderiv_eq (I := I) (I' := 𝓘(ℝ))) (Z x)
    change mvfderiv I m x (Z x) = mvfderiv I (ψ ∘ F) x (Z x) at deriv
    have zero : mfderiv I 𝓘(ℝ) F x (Z x) = 0 := conserved x
    rw [mvfderiv_comp_apply x (sψ.differentiable (by simp) _).mdifferentiableAt
      (sF.mdifferentiableAt (by simp)),zero,map_zero] at deriv
    rw [DifferentialGeometry.Geometry.Operator.mvfderiv_mul (Z x)
      (sm.mdifferentiableAt (by simp)) (sχ.mdifferentiableAt (by simp)),deriv,zero_mul,add_zero]

end RicciFlow.VolumeDichotomy
