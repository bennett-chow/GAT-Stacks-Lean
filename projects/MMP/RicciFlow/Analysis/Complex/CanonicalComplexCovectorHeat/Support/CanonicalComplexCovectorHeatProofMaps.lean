/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofTransport

/-! Uncompiled whole-proof SOURCE. The complex maps are the SAME real conjugates;
complex linearity is derived from canonical J commutation. The target graph's inherited
real scalar multiplication is bound explicitly rather than silently replaced. -/
noncomputable section
open Filter Set DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open scoped Topology
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
section Maps
variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]

/-- Refinement of an actual real transported map, preserving both existing real modules. -/
def complexTransportBetween (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W)
    (J : X →L[ℝ] X) (H : Z →L[ℝ] Z)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (hW : ∀ (r : ℝ) (w : W), (r : ℂ) • w = r • w)
    (hT : ∀ x, T (J x) = Complex.I • T x)
    (hV : ∀ u, V (H u) = Complex.I • V u)
    (U : X →L[ℝ] Z) (hU : ∀ x, U (J x) = H (U x)) : Y →L[ℂ] W :=
  complexMapOfReal (isometricLift T V U) hY hW (by
    intro y
    obtain ⟨x, rfl⟩ := T.surjective y
    rw [← hT, isometricLift_apply, isometricLift_apply, hU, hV])

/-- Exact normalized intertwining for the produced complex map. -/
theorem complexTransportBetween_apply (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W)
    (J : X →L[ℝ] X) (H : Z →L[ℝ] Z)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (hW : ∀ (r : ℝ) (w : W), (r : ℂ) • w = r • w)
    (hT : ∀ x, T (J x) = Complex.I • T x)
    (hV : ∀ u, V (H u) = Complex.I • V u)
    (U : X →L[ℝ] Z) (hU : ∀ x, U (J x) = H (U x)) (x : X) :
    complexTransportBetween T V J H hY hW hT hV U hU (T x) = V (U x) :=
  isometricLift_apply T V U x

/-- The exact unnormalized physical map intertwines as well, including the factor sqrt(2). -/
theorem physical_intertwining_of_normalized (T : X ≃ₗᵢ[ℝ] Y) (V : Z ≃ₗᵢ[ℝ] W)
    (F : X →L[ℝ] Y) (K : Z →L[ℝ] W)
    (hF : ∀ x, T x = ((Real.sqrt 2)⁻¹ : ℝ) • F x)
    (hK : ∀ u, V u = ((Real.sqrt 2)⁻¹ : ℝ) • K u)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (hW : ∀ (r : ℝ) (w : W), (r : ℂ) • w = r • w)
    (U : X →L[ℝ] Z) (Uc : Y →L[ℂ] W)
    (hU : ∀ x, Uc (T x) = V (U x)) (x : X) : Uc (F x) = K (U x) := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hx : F x = (Real.sqrt 2 : ℝ) • T x := by
    rw [hF, smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [hx, ← hY, Uc.map_smul, hW, hU, hK, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- Powers of the original and complex refinements agree on all inputs. -/
theorem transported_powers (T : X ≃ₗᵢ[ℝ] Y) (U : X →L[ℝ] X)
    (Uc : Y →L[ℂ] Y) (hU : ∀ x, Uc (T x) = T (U x)) (n : ℕ) (x : X) :
    (Uc ^ n) (T x) = T ((U ^ n) x) := by
  induction n generalizing x with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, hU, ih]

/-- Complex resolvent bounds use the same physical isometry, with the exact real constant. -/
theorem complex_transport_norm_le (T : X ≃ₗᵢ[ℝ] Y)
    (R : X →L[ℝ] X) (Rc : Y →L[ℂ] Y) (hR : ∀ x, Rc (T x) = T (R x))
    {c : ℝ} (hc : 0 ≤ c) (hbound : ‖R‖ ≤ c) : ‖Rc‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro y
  obtain ⟨x, rfl⟩ := T.surjective y
  rw [hR, T.norm_map, T.norm_map]
  exact R.le_of_opNorm_le hbound x

/-- Actual injectivity is preserved by the same onto physical realization. -/
theorem complex_transport_injective (T : X ≃ₗᵢ[ℝ] Y)
    (R : X →L[ℝ] X) (Rc : Y →L[ℂ] Y) (hR : ∀ x, Rc (T x) = T (R x))
    (hinj : Function.Injective R) : Function.Injective Rc := by
  intro a b hab
  obtain ⟨x, rfl⟩ := T.surjective a
  obtain ⟨y, rfl⟩ := T.surjective b
  rw [hR, hR] at hab
  exact congrArg T (hinj (T.injective hab))

/-- Dense resolvent range is inherited without a new closure hypothesis. -/
theorem complex_transport_denseRange (T : X ≃ₗᵢ[ℝ] Y)
    (R : X →L[ℝ] X) (Rc : Y →L[ℂ] Y) (hR : ∀ x, Rc (T x) = T (R x))
    (hdense : DenseRange R) : DenseRange Rc := by
  have hd := T.surjective.denseRange.comp hdense T.continuous
  apply hd.mono
  rintro _ ⟨x, rfl⟩
  exact ⟨T x, hR x⟩

/-- The literal resolvent identity has the same sign and order of multiplication. -/
theorem complex_resolvent_identity (T : X ≃ₗᵢ[ℝ] Y)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (R S : X →L[ℝ] X) (Rc Sc : Y →L[ℂ] Y)
    (hR : ∀ x, Rc (T x) = T (R x)) (hS : ∀ x, Sc (T x) = T (S x))
    (r : ℝ) (hrs : R - S = r • R.comp S) : Rc - Sc = (r : ℂ) • Rc.comp Sc := by
  ext y
  obtain ⟨x, rfl⟩ := T.surjective y
  have hx := congrArg (fun A : X →L[ℝ] X => T (A x)) hrs
  simpa only [sub_apply, map_sub, smul_apply,
    map_smul, ContinuousLinearMap.comp_apply, hR, hS, hY] using hx
/-- The first shift-inverse law is transported as an actual graph membership. -/
theorem complex_shift_graph_inverse (T : X ≃ₗᵢ[ℝ] Y)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (A : X →ₗ.[ℝ] X) (Ac : Y →ₗ.[ℂ] Y)
    (hg : ∀ x y, (T x, T y) ∈ Ac.graph ↔ (x, y) ∈ A.graph)
    (R : X →L[ℝ] X) (Rc : Y →L[ℂ] Y) (hR : ∀ x, Rc (T x) = T (R x))
    (r : ℝ) (hi : ∀ x, (R x, x - r • R x) ∈ A.graph) :
    ∀ y, (Rc y, y - (r : ℂ) • Rc y) ∈ Ac.graph := by
  intro y
  obtain ⟨x, rfl⟩ := T.surjective y
  rw [hR, hY, ← map_smul, ← map_sub]
  exact (hg _ _).mpr (hi x)

/-- The converse inverse law holds on the full transported domain, not merely a core. -/
theorem complex_shift_domain_inverse (T : X ≃ₗᵢ[ℝ] Y)
    (hY : ∀ (r : ℝ) (y : Y), (r : ℂ) • y = r • y)
    (A : X →ₗ.[ℝ] X) (Ac : Y →ₗ.[ℂ] Y)
    (hg : ∀ x y, (T x, T y) ∈ Ac.graph ↔ (x, y) ∈ A.graph)
    (R : X →L[ℝ] X) (Rc : Y →L[ℂ] Y) (hR : ∀ x, Rc (T x) = T (R x))
    (r : ℝ) (hi : ∀ u : A.domain, R (r • u.val + A u) = u.val) :
    ∀ v : Ac.domain, Rc ((r : ℂ) • v.val + Ac v) = v.val := by
  intro v
  obtain ⟨x, hx⟩ := T.surjective v.val
  obtain ⟨y, hy⟩ := T.surjective (Ac v)
  have hxy : (x, y) ∈ A.graph := (hg x y).mp (by rw [hx, hy]; exact Ac.mem_graph v)
  obtain ⟨u, hu, huy⟩ := (A.mem_graph_iff).mp hxy
  have hv : T u.val = v.val := (congrArg T hu).trans hx
  have hAv : T (A u) = Ac v := (congrArg T huy).trans hy
  calc
    Rc ((r : ℂ) • v.val + Ac v) = Rc (T (r • u.val + A u)) := by
      apply congrArg Rc
      rw [map_add, map_smul, hv, hAv, hY]
    _ = T (R (r • u.val + A u)) := hR _
    _ = T u.val := congrArg T (hi u)
    _ = v.val := hv

end Maps
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
