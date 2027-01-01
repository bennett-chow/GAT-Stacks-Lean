/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBuffer

/-! # Simultaneously varying compact errors and finite kernel densities

The first error is controlled by the actual mass, and the density error by
compact reference volume. This works for signed Gram corrections as well as
nonnegative heat errors, without discarding the mass outside the compact set.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Quantitative compact test transfer. The approximating density needs only
mass at most one, so no pointwise density upper bound is assumed. -/
theorem compact_weighted_error_le
    {X : Type*} [MeasurableSpace X] (m : Measure X) {C : Set X}
    (hC : MeasurableSet C) (hm : m C < ∞) (f f' ρ ρ' : X → ℝ)
    (hi : IntegrableOn (fun x => f x * ρ x) C m)
    (hi' : IntegrableOn (fun x => f' x * ρ' x) C m)
    (hcross : IntegrableOn (fun x => f x * ρ' x) C m)
    (hrint : IntegrableOn ρ' C m)
    (hrpos : ∀ x ∈ C, 0 ≤ ρ' x) (hmass : (∫ x in C, ρ' x ∂m) ≤ 1)
    {A η : ℝ} (hη : 0 ≤ η)
    (hbound : ∀ x ∈ C, |f x| ≤ A)
    (hf : ∀ x ∈ C, |f' x - f x| ≤ η)
    (hρ : ∀ x ∈ C, |ρ' x - ρ x| ≤ η) :
    |(∫ x in C, f' x * ρ' x ∂m) - ∫ x in C, f x * ρ x ∂m| ≤
      η + A * η * m.real C := by
  have hfirst : |(∫ x in C, f' x * ρ' x ∂m) -
      ∫ x in C, f x * ρ' x ∂m| ≤ η := by
    rw [← integral_sub hi' hcross]
    apply abs_integral_le_integral_abs.trans
    calc
      (∫ x in C, |f' x * ρ' x - f x * ρ' x| ∂m) ≤
          ∫ x in C, η * ρ' x ∂m := by
        apply integral_mono_ae (hi'.sub hcross).abs (hrint.const_mul η)
        filter_upwards [ae_restrict_mem hC] with x hx
        change |f' x * ρ' x - f x * ρ' x| ≤ η * ρ' x
        rw [← sub_mul, abs_mul, abs_of_nonneg (hrpos x hx)]
        exact mul_le_mul_of_nonneg_right (hf x hx) (hrpos x hx)
      _ = η * ∫ x in C, ρ' x ∂m := integral_const_mul _ _
      _ ≤ η := by simpa using mul_le_mul_of_nonneg_left hmass hη
  have hsecond := compact_kernel_integral_error_le m hm f ρ ρ' hi hcross hbound hρ
  calc
    _ = |((∫ x in C, f' x * ρ' x ∂m) - ∫ x in C, f x * ρ' x ∂m) +
        ((∫ x in C, f x * ρ' x ∂m) - ∫ x in C, f x * ρ x ∂m)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hfirst hsecond

end RicciFlow.VolumeDichotomy
