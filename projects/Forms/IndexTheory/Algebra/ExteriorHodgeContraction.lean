import IndexTheory.Algebra.ExteriorHodgeIsometry
import DifferentialGeometry.Tensor.Alternating.Wedge

/-! # Hodge-star contraction in arbitrary complementary degrees

This extracts the degree-independent exterior-power calculation used by the
existing three-dimensional star. The normalization is exactly `1 / k!`.
-/
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace exteriorPower
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem sum_smul_exterior_tuple {ι : Type*} [Fintype ι]
    (k : ℕ) (e : OrthonormalBasis ι ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    (∑ j : Fin k → ι, α (fun i => e (j i)) •
      exteriorPower.ιMulti ℝ k (fun i => e (j i))) =
        (k.factorial : ℝ) • (exteriorPower.musicalEquiv k).symm α := by
  apply ext_inner_right ℝ
  intro w
  have h := exteriorPower.sum_mul_eq_factorial_mul_inner k e α
    (exteriorPower.musicalEquiv k w)
  simpa only [sum_inner, real_inner_smul_left, real_inner_smul_right,
    exteriorPower.musicalEquiv_apply, real_inner_comm,
    ContinuousLinearEquiv.symm_apply_apply] using h

omit [FiniteDimensional ℝ V] in
private theorem wedge_ιMulti {k l : ℕ} (u : Fin k → V) (v : Fin l → V) :
    exteriorPower.wedge ℝ V k l (exteriorPower.ιMulti ℝ k u)
      (exteriorPower.ιMulti ℝ l v) = exteriorPower.ιMulti ℝ (k+l) (Fin.append u v) := by
  ext
  exact ExteriorAlgebra.ιMulti_mul_ιMulti u v

/-- Hodge star is contraction against the volume form, divided by the input
factorial. This is valid in all finite dimensions, including dimension zero. -/
theorem musical_hodgeStar_contraction {ι : Type*} [Fintype ι] {k l : ℕ}
    (e : OrthonormalBasis ι ℝ V) (hB : Function.Bijective (innerₗ V))
    (vol : (⋀[ℝ]^(Module.finrank ℝ V) V) ≃ₗ[ℝ] ℝ)
    (hkl : k+l = Module.finrank ℝ V)
    (volForm : V [⋀^Fin (k+l)]→L[ℝ] ℝ)
    (hvolForm : ∀ w, (hkl ▸ vol.toLinearMap) (exteriorPower.ιMulti ℝ (k+l) w) = volForm w)
    (α : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin l → V) :
    exteriorPower.musicalEquiv l
      (exteriorPower.hodgeStar (innerₗ V) hB vol hkl
        ((exteriorPower.musicalEquiv k).symm α)) v =
      (k.factorial : ℝ)⁻¹ * ∑ j : Fin k → ι,
        α (fun i => e (j i)) * volForm (Fin.append (fun i => e (j i)) v) := by
  rw [exteriorPower.musicalEquiv_apply, exteriorPower.hodgeStar_inner]
  have h := congrArg
    (fun u => exteriorPower.wedgePairing vol hkl u (exteriorPower.ιMulti ℝ l v))
    (sum_smul_exterior_tuple k e α)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at h
  have hterm (j : Fin k → ι) :
      exteriorPower.wedgePairing vol hkl
        (exteriorPower.ιMulti ℝ k (fun i => e (j i))) (exteriorPower.ιMulti ℝ l v) =
      volForm (Fin.append (fun i => e (j i)) v) := by
    change (hkl ▸ vol.toLinearMap) (exteriorPower.wedge ℝ V k l _ _) = _
    rw [wedge_ιMulti, hvolForm]
  simp_rw [hterm] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero), one_mul]


end exteriorPower
