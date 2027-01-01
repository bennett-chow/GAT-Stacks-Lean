/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFlatTarget

/-! # Centering a holomorphic lift without changing its Levi form -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

open scoped InnerProductSpace ComplexConjugate

/-- Center a holomorphic lift at an arbitrary nonzero value.
Removing one scalar factor preserves every Levi direction locally. -/
def nativeDiscFlatChartContract : Prop :=
  ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (Z : E → F) (z : E),
    Z z ≠ 0 → (∀ᶠ x in 𝓝 z, ContDiffAt ℂ ∞ Z x) →
    ∃ f : E → F, f z = 0 ∧
      ∀ᶠ x in 𝓝 z, ContDiffAt ℂ ∞ f x ∧
        ∀ w, nativeDiscLevi (fun y => Real.log (‖Z y‖ ^ 2)) x w =
          nativeDiscLevi (fun y => Real.log (1 + ‖f y‖ ^ 2)) x w

open private single_log_zero from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSectionLevi

/-- Split the lift into its component along the center and the
orthogonal displacement, dividing only where the component is nonzero. -/
theorem native_disc_flat_chart : nativeDiscFlatChartContract := by
  intro E F _ _ _ _ Z z hz hs
  let r := (‖Z z‖ : ℂ)
  have hr : r ≠ 0 := by simpa [r] using hz
  let a := r⁻¹ • Z z
  have ha : ‖a‖ = 1 := by
    rw [show a = r⁻¹ • Z z from rfl, norm_smul, norm_inv]
    simp [r, hz]
  have ha' : inner ℂ a a = 1 := by rw [inner_self_eq_norm_sq_to_K, ha]; norm_num
  let d := fun x => inner ℂ a (Z x)
  have hd : d z = r := by
    have eq : Z z = r • a := (smul_inv_smul₀ hr (Z z)).symm
    change inner ℂ a (Z z) = r
    rw [eq, inner_smul_right, ha', mul_one]
  have hds (x) (hx : ContDiffAt ℂ ∞ Z x) : ContDiffAt ℂ ∞ d x :=
    (innerSL ℂ a).contDiff.contDiffAt.comp x hx
  have hn : ∀ᶠ x in 𝓝 z, d x ≠ 0 :=
    (hds z hs.self_of_nhds).continuousAt.eventually (eventually_ne_nhds (hd.trans_ne hr))
  let f := fun x => (d x)⁻¹ • Z x - a
  have he (x) (hx : d x ≠ 0) : ‖Z x‖ ^ 2 = ‖d x‖ ^ 2 * (1 + ‖f x‖ ^ 2) := by
    have hp : inner ℂ a (f x) = 0 := by
      unfold f
      rw [inner_sub_right, inner_smul_right, ha']
      exact sub_eq_zero.mpr (inv_mul_cancel₀ hx)
    have hZ : d x • (a + f x) = Z x := by
      unfold f
      rw [add_sub_cancel, smul_inv_smul₀ hx]
    have hu := congrArg (fun b => ‖b‖ ^ 2) hZ
    have hp' := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hp
    simp only [← sq, ha, one_pow] at hp'
    rw [norm_smul, mul_pow, hp'] at hu
    exact hu.symm
  refine ⟨f, by simp only [f, hd, a, sub_self], ?_⟩
  filter_upwards [hs, hn, hn.eventually_nhds] with x hx hdx hloc
  have hf : ContDiffAt ℂ ∞ f x := ((hds x hx).inv hdx).smul hx |>.sub contDiffAt_const
  refine ⟨hf, fun w => ?_⟩
  let u := fun y => Real.log (1 + ‖f y‖ ^ 2)
  let v := fun y => Real.log (‖d y‖ ^ 2)
  have hu : ContDiffAt ℝ 2 u x :=
    (contDiffAt_const.add ((hf.restrict_scalars ℝ).norm_sq ℂ)).log
      (by positivity) |>.of_le (by simp)
  obtain ⟨hv, hzero⟩ := single_log_zero d x (hds x hx) hdx
  have hag : (fun y => Real.log (‖Z y‖ ^ 2)) =ᶠ[𝓝 x] fun y => u y + 1 * v y + 0 := by
    filter_upwards [hloc] with y hy
    rw [he y hy, Real.log_mul (by positivity) (by positivity), one_mul, add_zero]
    exact add_comm _ _
  have hc : nativeDiscLevi (fun y => Real.log (‖Z y‖ ^ 2)) x w =
      nativeDiscLevi (fun y => u y + 1 * v y + 0) x w := by
    unfold nativeDiscLevi
    rw [(hag.fderiv (𝕜 := ℝ)).fderiv_eq]
  have h₀ : nativeDiscLevi v x w = 0 := hzero w
  rw [hc, (native_disc_affine_levi u v x 1 0 hu hv).2 w, h₀, mul_zero, add_zero]

end DifferentialGeometry.PDE.RicciFlow
end
