/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Analysis.Normed.Module.FiniteDimension
import RicciFlow.Analysis.Calculus.CylinderDifferential
import RicciFlow.Analysis.Calculus.LinearDerivativeRecursion

/-!
# Joint smoothness of a function of two variables

Calculus input for the joint smoothness of the heat kernel on the regular part (journal proof of
Theorem 9.12(f), l.5124–5129). For `G : E₁ → E₂ → F` on open sets `U ⊆ E₁`, `V ⊆ E₂`:

- `hasFDerivAt_partial_flip`: if the partial derivatives `A = D₁ f`, `B = D₂ f` exist and `B` has
  a partial derivative `C = D₁ B` continuous on `U × V`, then `D₂ A` exists and is the flip of `C`
  (two mean value inequalities and a limit in the first variable);
- `contDiffOn_of_jetFamily`: a family of continuous fields `g n m` on `U × V` whose partial
  derivatives are fixed linear images of the next fields is `C^∞`;
- `contDiffOn_uncurry_of_partial_jets`: **`G` is jointly `C^∞` on `U × V` if `G(w, ·)` is `C^∞`
  for every `w`, every `w ↦ D₂ᵐ G(w, z)` is `C^∞`, and every `(w, z) ↦ D₁ⁿ D₂ᵐ G(w, z)` is
  continuous**;
- evaluation lemmas: smoothness or continuity of a multilinear-map-valued function (finite
  dimensions) follows from that of its values at finitely many tuples;
- uniform bounds of the mixed time/space jets on a cylinder `J × U` bound the full jets
  (`exists_bound_iteratedFDerivWithin_of_mixed_jets`).
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Bamler.MetricFlow.TwoVariableCalculus

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Exchanging two partial derivatives.** Let `f : E₁ → E₂ → F` have partial derivatives
`A w z = D₁ f(w, z)` and `B w z = D₂ f(w, z)` on open `U × V`, and let `B` have a partial
derivative `C w z = D₁ B(w, z)` that is continuous on `U × V`. Then `z ↦ A w₀ z` is
differentiable at `z₀` with derivative the flip of `C w₀ z₀`. -/
theorem hasFDerivAt_partial_flip {U : Set E₁} {V : Set E₂} (hU : IsOpen U) (hV : IsOpen V)
    {f : E₁ → E₂ → F} {A : E₁ → E₂ → E₁ →L[ℝ] F} {B : E₁ → E₂ → E₂ →L[ℝ] F}
    {C : E₁ → E₂ → E₁ →L[ℝ] E₂ →L[ℝ] F}
    (hA : ∀ w ∈ U, ∀ z ∈ V, HasFDerivAt (fun w => f w z) (A w z) w)
    (hB : ∀ w ∈ U, ∀ z ∈ V, HasFDerivAt (f w) (B w z) z)
    (hC : ∀ w ∈ U, ∀ z ∈ V, HasFDerivAt (fun w => B w z) (C w z) w)
    (hCc : ContinuousOn (Function.uncurry C) (U ×ˢ V)) {w₀ : E₁} {z₀ : E₂} (hw₀ : w₀ ∈ U)
    (hz₀ : z₀ ∈ V) : HasFDerivAt (A w₀) (C w₀ z₀).flip z₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont : ContinuousAt (Function.uncurry C) (w₀, z₀) :=
    hCc.continuousAt ((hU.prod hV).mem_nhds ⟨hw₀, hz₀⟩)
  obtain ⟨δ₁, hδ₁, hδ₁C⟩ := (Metric.continuousAt_iff (α := E₁ × E₂)
    (β := E₁ →L[ℝ] E₂ →L[ℝ] F) (f := Function.uncurry C) (a := (w₀, z₀))).1 hcont ε hε
  obtain ⟨δ₂, hδ₂, hδ₂U⟩ := Metric.isOpen_iff.1 hU w₀ hw₀
  obtain ⟨δ₃, hδ₃, hδ₃V⟩ := Metric.isOpen_iff.1 hV z₀ hz₀
  set δ := min δ₁ (min δ₂ δ₃) with hδdef
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hbU : ball w₀ δ ⊆ U :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hδ₂U
  have hbV : ball z₀ δ ⊆ V :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hδ₃V
  have hCb : ∀ w ∈ ball w₀ δ, ∀ z ∈ ball z₀ δ, ‖C w z - C w₀ z₀‖ ≤ ε := by
    intro w hw z hz
    have h := hδ₁C (x := (w, z)) (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le hw hδ1, lt_of_lt_of_le hz hδ1⟩)
    have h' : dist (C w z) (C w₀ z₀) ≤ ε := h.le
    rw [dist_eq_norm (C w z) (C w₀ z₀)] at h'
    exact h'
  filter_upwards [ball_mem_nhds (0 : E₂) hδ] with k hk
  have hk' : z₀ + k ∈ ball z₀ δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rwa [mem_ball, dist_zero_right] at hk
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hev : (A w₀ (z₀ + k) - A w₀ z₀ - (C w₀ z₀).flip k) h =
      A w₀ (z₀ + k) h - A w₀ z₀ h - C w₀ z₀ h k := rfl
  rw [hev]
  -- the difference quotients in the first variable, for small `t > 0`
  set Q : ℝ → F := fun t => t⁻¹ • (f (w₀ + t • h) (z₀ + k) - f w₀ (z₀ + k)) -
    t⁻¹ • (f (w₀ + t • h) z₀ - f w₀ z₀) - C w₀ z₀ h k with hQ
  have hpath : HasDerivAt (fun t : ℝ => w₀ + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add w₀
  have hslope : ∀ z ∈ V, Tendsto (fun t : ℝ => t⁻¹ • (f (w₀ + t • h) z - f w₀ z)) (𝓝[>] 0)
      (𝓝 (A w₀ z h)) := by
    intro z hz
    have h1 : HasDerivAt (fun t : ℝ => f (w₀ + t • h) z) (A w₀ z h) 0 :=
      (hA w₀ hw₀ z hz).comp_hasDerivAt_of_eq (f := fun t : ℝ => w₀ + t • h) (0 : ℝ) hpath
        (by simp)
    simpa using h1.tendsto_slope_zero_right
  have hlim : Tendsto Q (𝓝[>] 0) (𝓝 (A w₀ (z₀ + k) h - A w₀ z₀ h - C w₀ z₀ h k)) :=
    ((hslope _ (hbV hk')).sub (hslope _ hz₀)).sub tendsto_const_nhds
  have hbound : ∀ t ∈ Ioo (0 : ℝ) (δ / (‖h‖ + 1)), ‖Q t‖ ≤ ε * ‖k‖ * ‖h‖ := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hth : ‖t • h‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have h2 := ht.2
      rw [lt_div_iff₀ (by positivity)] at h2
      nlinarith [norm_nonneg h]
    set w₁ := w₀ + t • h with hw₁
    have hw₁b : w₁ ∈ ball w₀ δ := by
      rw [mem_ball, dist_eq_norm, hw₁, add_sub_cancel_left]
      exact hth
    -- the `z`-derivative of `ℓ` is small
    have hℓ' : ∀ z ∈ ball z₀ δ, ‖B w₁ z - B w₀ z - t • C w₀ z₀ h‖ ≤ ε * ‖t • h‖ := by
      intro z hz
      have hmv := (convex_ball w₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun w => B w z - C w₀ z₀ w) (f' := fun w => C w z - C w₀ z₀)
        (fun w hw => ((hC w (hbU hw) z (hbV hz)).sub
          (C w₀ z₀).hasFDerivAt).hasFDerivWithinAt)
        (fun w hw => hCb w hw z hz) (mem_ball_self hδ) hw₁b
      have he : B w₁ z - C w₀ z₀ w₁ - (B w₀ z - C w₀ z₀ w₀) =
          B w₁ z - B w₀ z - t • C w₀ z₀ h := by
        rw [hw₁, map_add, map_smul]
        abel
      rw [he, hw₁, add_sub_cancel_left] at hmv
      exact hmv
    have hmv2 := (convex_ball z₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => f w₁ z - f w₀ z - t • C w₀ z₀ h z)
      (f' := fun z => B w₁ z - B w₀ z - t • C w₀ z₀ h)
      (fun z hz => (((hB w₁ (hbU hw₁b) z (hbV hz)).sub (hB w₀ hw₀ z (hbV hz))).sub
        ((C w₀ z₀ h).hasFDerivAt.const_smul t)).hasFDerivWithinAt)
      hℓ' (mem_ball_self hδ) hk'
    have he2 : f w₁ (z₀ + k) - f w₀ (z₀ + k) - t • C w₀ z₀ h (z₀ + k) -
        (f w₁ z₀ - f w₀ z₀ - t • C w₀ z₀ h z₀) = t • Q t := by
      rw [hQ, map_add]
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, smul_add]
      abel
    rw [he2, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, norm_smul,
      Real.norm_of_nonneg ht0.le] at hmv2
    have : t * ‖Q t‖ ≤ t * (ε * ‖k‖ * ‖h‖) := by nlinarith
    exact le_of_mul_le_mul_left this ht0
  have hlim' := le_of_tendsto hlim.norm
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < δ / (‖h‖ + 1)))
      hbound)
  exact hlim'

/-- **Joint smoothness of a compatible jet family.** Let `T n m` be normed spaces and `g n m`
fields on open `U × V` with values in `T n m`, all continuous, such that the partial derivative of
`g n m` in the first variable is `Ψ n m (g (n + 1) m)` for continuous linear equivalences `Ψ n m`,
and the partial derivative of `g 0 m` in the second variable is a continuous linear image of
`g 0 (m + 1)`. Then `g 0 0` is `C^∞` on `U × V`. The partial derivatives of every `g n m` in the
second variable are obtained by exchanging partial derivatives (`hasFDerivAt_partial_flip`). -/
theorem contDiffOn_of_jetFamily {T : ℕ → ℕ → Type*} [∀ n m, NormedAddCommGroup (T n m)]
    [∀ n m, NormedSpace ℝ (T n m)] {U : Set E₁} {V : Set E₂} (hU : IsOpen U) (hV : IsOpen V)
    (g : ∀ n m : ℕ, E₁ × E₂ → T n m) (hc : ∀ n m, ContinuousOn (g n m) (U ×ˢ V))
    (Ψ : ∀ n m, T (n + 1) m ≃L[ℝ] (E₁ →L[ℝ] T n m))
    (hw : ∀ n m, ∀ p ∈ U ×ˢ V, HasFDerivAt (fun w => g n m (w, p.2)) (Ψ n m (g (n + 1) m p)) p.1)
    (Φ₀ : ∀ m, T 0 (m + 1) →L[ℝ] (E₂ →L[ℝ] T 0 m))
    (hz : ∀ m, ∀ p ∈ U ×ˢ V, HasFDerivAt (fun z => g 0 m (p.1, z)) (Φ₀ m (g 0 (m + 1) p)) p.2) :
    ContDiffOn ℝ ∞ (g 0 0) (U ×ˢ V) := by
  have hUV := hU.prod hV
  -- the partial derivatives in the second variable, by exchanging partial derivatives
  have hzd : ∀ n m, ∃ Φ : T n (m + 1) →L[ℝ] (E₂ →L[ℝ] T n m),
      ∀ p ∈ U ×ˢ V, HasFDerivAt (fun z => g n m (p.1, z)) (Φ (g n (m + 1) p)) p.2 := by
    intro n
    induction n with
    | zero => exact fun m => ⟨Φ₀ m, hz m⟩
    | succ n ih =>
      intro m
      obtain ⟨Φ, hΦ⟩ := ih m
      refine ⟨(ContinuousLinearMap.compL ℝ E₂ _ _ (Ψ n m).symm.toContinuousLinearMap).comp
        ((ContinuousLinearMap.flipₗᵢ ℝ E₁ E₂
          (T n m)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ContinuousLinearMap.compL ℝ E₁ _ _ Φ).comp (Ψ n (m + 1)).toContinuousLinearMap)),
        fun p hp => ?_⟩
      have hs := hasFDerivAt_partial_flip hU hV (f := fun w z => g n m (w, z))
        (A := fun w z => Ψ n m (g (n + 1) m (w, z)))
        (B := fun w z => Φ (g n (m + 1) (w, z)))
        (C := fun w z => Φ.comp (Ψ n (m + 1) (g (n + 1) (m + 1) (w, z))))
        (fun w hw' z hz' => hw n m (w, z) ⟨hw', hz'⟩)
        (fun w hw' z hz' => hΦ (w, z) ⟨hw', hz'⟩)
        (fun w hw' z hz' => Φ.hasFDerivAt.comp w (hw n (m + 1) (w, z) ⟨hw', hz'⟩))
        (((ContinuousLinearMap.compL ℝ E₁ _ _ Φ).continuous.comp
          (Ψ n (m + 1)).continuous).comp_continuousOn (hc (n + 1) (m + 1)))
        hp.1 hp.2
      have h2 := (Ψ n m).symm.toContinuousLinearMap.hasFDerivAt.comp p.2 hs
      have e1 : (fun z => g (n + 1) m (p.1, z)) =
          (Ψ n m).symm.toContinuousLinearMap ∘ fun z => Ψ n m (g (n + 1) m (p.1, z)) := by
        funext z
        simp
      rw [e1]
      exact h2
  have key : ∀ q : ℕ, ∀ n m, ContDiffOn ℝ q (g n m) (U ×ˢ V) := by
    intro q
    induction q with
    | zero => exact fun n m => contDiffOn_zero.2 (hc n m)
    | succ q ih =>
      intro n m
      obtain ⟨Φ, hΦ⟩ := hzd n m
      have hd : ∀ p ∈ U ×ˢ V, HasFDerivAt (g n m)
          ((Ψ n m (g (n + 1) m p)).coprod (Φ (g n (m + 1) p))) p := by
        intro p hp
        have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p)
          (f := fun (w : E₁) (z : E₂) => g n m (w, z))
          (f₁ := fun (w : E₁) (z : E₂) => Ψ n m (g (n + 1) m (w, z)))
          (f₂ := fun (w : E₁) (z : E₂) => Φ (g n (m + 1) (w, z)))
          (Filter.eventually_of_mem (hUV.mem_nhds hp) fun v hv => hw n m v hv)
          (Filter.eventually_of_mem (hUV.mem_nhds hp) fun v hv => hΦ v hv)
          ((Ψ n m).continuous.continuousAt.comp
            ((hc (n + 1) m).continuousAt (hUV.mem_nhds hp)))
          (Φ.continuous.continuousAt.comp ((hc n (m + 1)).continuousAt (hUV.mem_nhds hp)))
        exact h.hasFDerivAt
      rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hUV.uniqueDiffOn]
      refine ⟨by simp, fun p => ContinuousLinearMap.coprodEquivL (S := ℝ)
        (Ψ n m (g (n + 1) m p), Φ (g n (m + 1) p)), ?_, fun p hp => (hd p hp).hasFDerivWithinAt⟩
      exact (ContinuousLinearMap.coprodEquivL (S := ℝ)).contDiff.comp_contDiffOn
        (((Ψ n m).contDiff.comp_contDiffOn (ih (n + 1) m)).prodMk
          (Φ.contDiff.comp_contDiffOn (ih n (m + 1))))
  exact contDiffOn_infty.2 fun q => key q 0 0

/-- **Joint smoothness from smoothness in each variable with continuous mixed jets.** Let
`G : E₁ → E₂ → F` on open `U × V`. If `G(w, ·)` is `C^∞` on `V` for every `w ∈ U`, every
`w ↦ D₂ᵐ G(w, z)` is `C^∞` on `U`, and every `(w, z) ↦ D₁ⁿ D₂ᵐ G(w, z)` is continuous on
`U × V`, then `G` is jointly `C^∞` on `U × V`. -/
theorem contDiffOn_uncurry_of_partial_jets {U : Set E₁} {V : Set E₂} (hU : IsOpen U)
    (hV : IsOpen V) {G : E₁ → E₂ → F}
    (hz : ∀ w ∈ U, ContDiffOn ℝ ∞ (G w) V)
    (hw : ∀ m : ℕ, ∀ z ∈ V, ContDiffOn ℝ ∞ (fun w => iteratedFDeriv ℝ m (G w) z) U)
    (hc : ∀ n m : ℕ, ContinuousOn
      (fun p : E₁ × E₂ => iteratedFDeriv ℝ n (fun w => iteratedFDeriv ℝ m (G w) p.2) p.1)
      (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (Function.uncurry G) (U ×ˢ V) := by
  have hall := contDiffOn_of_jetFamily (T := fun n m => E₁ [×n]→L[ℝ] (E₂ [×m]→L[ℝ] F)) hU hV
    (fun n m p => iteratedFDeriv ℝ n (fun w => iteratedFDeriv ℝ m (G w) p.2) p.1) hc
    (fun n m => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E₁)
      (E₂ [×m]→L[ℝ] F)).toContinuousLinearEquiv)
    (fun n m p hp => by
      have hd := ((hw m p.2 hp.2).contDiffAt (hU.mem_nhds hp.1)).differentiableAt_iteratedFDeriv
        (m := n) (by exact_mod_cast ENat.natCast_lt_top n)
      have h := hd.hasFDerivAt
      rw [fderiv_iteratedFDeriv, Function.comp_apply] at h
      exact h)
    (fun m => (ContinuousLinearMap.compL ℝ E₂ _ _ (continuousMultilinearCurryFin0 ℝ E₁
        (E₂ [×m]→L[ℝ] F)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E₂)
        F).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (continuousMultilinearCurryFin0 ℝ E₁
          (E₂ [×m + 1]→L[ℝ] F)).toContinuousLinearEquiv.toContinuousLinearMap))
    (fun m p hp => by
      have hd := ((hz p.1 hp.1).contDiffAt (hV.mem_nhds hp.2)).differentiableAt_iteratedFDeriv
        (m := m) (by exact_mod_cast ENat.natCast_lt_top m)
      have h := hd.hasFDerivAt
      rw [fderiv_iteratedFDeriv, Function.comp_apply] at h
      have h2 := (continuousMultilinearCurryFin0 ℝ E₁ (E₂ [×m]→L[ℝ] F)).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap.hasFDerivAt.comp p.2 h
      refine h2.congr_fderiv ?_
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.apply_symm_apply])
  refine (((continuousMultilinearCurryFin0 ℝ E₂ F).toContinuousLinearEquiv.contDiff.comp
    (continuousMultilinearCurryFin0 ℝ E₁ (E₂ [×0]→L[ℝ] F)).toContinuousLinearEquiv.contDiff
    ).comp_contDiffOn hall).congr fun p _ => ?_
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
  rfl

section Evaluation

variable {E Y X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In finite dimensions a continuous multilinear map is recovered, by one continuous linear map,
from its values at the finitely many tuples of basis vectors. -/
theorem exists_multilinear_apply_leftInverse (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin m → E) (L : (ι → Y) →L[ℝ] (E [×m]→L[ℝ] Y)),
      ∀ M : E [×m]→L[ℝ] Y, L (fun i => M (v i)) = M := by
  set b := Module.finBasis ℝ E
  set d := Module.finrank ℝ E
  let T : (E [×m]→L[ℝ] Y) →ₗ[ℝ] ((Fin m → Fin d) → Y) :=
    { toFun := fun M j => M fun i => b (j i)
      map_add' := fun M N => by ext; simp
      map_smul' := fun c M => by ext; simp }
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro M hM
    have h : M.toMultilinearMap = 0 := Module.Basis.ext_multilinear (fun _ => b) fun j => by
      have := congrFun hM j
      simpa [T] using this
    ext x
    simpa using congrArg (fun N : MultilinearMap ℝ (fun _ : Fin m => E) Y => N x) h
  obtain ⟨L₀, hL₀⟩ := T.exists_leftInverse_of_injective hT
  refine ⟨Fin m → Fin d, inferInstance, fun j i => b (j i),
    LinearMap.toContinuousLinearMap L₀, fun M => ?_⟩
  have := LinearMap.congr_fun hL₀ M
  simpa [T] using this

/-- In finite dimensions the space of continuous multilinear maps is finite dimensional. -/
theorem finiteDimensional_multilinear (m : ℕ) : FiniteDimensional ℝ (E [×m]→L[ℝ] Y) := by
  obtain ⟨ι, _, v, L, hL⟩ := exists_multilinear_apply_leftInverse (E := E) (Y := Y) m
  exact Module.Finite.of_surjective L.toLinearMap fun M => ⟨_, hL M⟩

/-- A multilinear-map-valued function is `C^n` on `s` if all its values at fixed tuples are. -/
theorem contDiffOn_multilinear_of_apply {m : ℕ} {f : X → E [×m]→L[ℝ] Y} {s : Set X}
    {n : WithTop ℕ∞} (h : ∀ v : Fin m → E, ContDiffOn ℝ n (fun x => f x v) s) :
    ContDiffOn ℝ n f s := by
  obtain ⟨ι, _, v, L, hL⟩ := exists_multilinear_apply_leftInverse (E := E) (Y := Y) m
  exact (L.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun i => h (v i))).congr
    fun x _ => (hL (f x)).symm

/-- A multilinear-map-valued function is continuous on `s` if all its values at fixed tuples
are. -/
theorem continuousOn_multilinear_of_apply {X' : Type*} [TopologicalSpace X'] {m : ℕ}
    {f : X' → E [×m]→L[ℝ] Y} {s : Set X'} (h : ∀ v : Fin m → E, ContinuousOn (fun x => f x v) s) :
    ContinuousOn f s := by
  obtain ⟨ι, _, v, L, hL⟩ := exists_multilinear_apply_leftInverse (E := E) (Y := Y) m
  exact (L.continuous.comp_continuousOn (continuousOn_pi.2 fun i => h (v i))).congr
    fun x _ => (hL (f x)).symm

end Evaluation

/-- **Joint continuity from uniform convergence.** If `Φ z → Φ z₀` uniformly on a neighbourhood
of `x₀` as `z → z₀`, and `Φ z₀` is continuous at `x₀`, then `(x, z) ↦ Φ z x` is continuous at
`(x₀, z₀)`. -/
theorem continuousAt_of_tendstoUniformlyOn {X Z Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] [PseudoMetricSpace Y] {Φ : Z → X → Y} {z₀ : Z} {x₀ : X} {S : Set X}
    (hS : S ∈ 𝓝 x₀) (h : TendstoUniformlyOn Φ (Φ z₀) (𝓝 z₀) S) (hc : ContinuousAt (Φ z₀) x₀) :
    ContinuousAt (fun q : X × Z => Φ q.2 q.1) (x₀, z₀) := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.1 hc (ε / 2) (half_pos hε)
  rw [nhds_prod_eq]
  filter_upwards [(h2.and hS).prod_mk h1] with q ⟨⟨hq1, hqS⟩, hq2⟩
  calc dist (Φ q.2 q.1) (Φ z₀ x₀) ≤ dist (Φ q.2 q.1) (Φ z₀ q.1) + dist (Φ z₀ q.1) (Φ z₀ x₀) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact hq2 q.1 hqS) hq1
    _ = ε := add_halves ε

section MixedJets

open DifferentialGeometry.Analysis RicciFlow.Analysis.Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Uniform bounds of mixed jets bound the full jets.** For a family of functions `f i`, `C^∞`
on a cylinder `J × U` (`J` a time set with unique differentiability and dense interior, `U` open),
uniform bounds on a set `S ⊆ J × U` of all mixed jets (time derivatives within `J`, then spatial
derivatives) give uniform bounds on `S` of all full jets within `J × U`. -/
theorem exists_bound_iteratedFDerivWithin_of_mixed_jets {ι : Type*} {J : Set ℝ} {U : Set E}
    (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    (f : ι → ℝ → E → F) (hf : ∀ i, ContDiffOn ℝ ∞ (Function.uncurry (f i)) (J ×ˢ U))
    {S : Set (ℝ × E)} (hS : S ⊆ J ×ˢ U)
    (hb : ∀ k j, ∃ B : ℝ, ∀ i, ∀ p ∈ S, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin k (fun t => f i t y) J p.1) p.2‖ ≤ B) (n : ℕ) :
    ∃ B : ℝ, ∀ i, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ n (Function.uncurry (f i)) (J ×ˢ U) p‖ ≤ B := by
  let H (v : ℝ → E → F) (k j : ℕ) (p : ℝ × E) :=
    iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k (fun t => v t y) J p.1) p.2
  let (j : ℕ) : NormedAddCommGroup ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let (j : ℕ) : NormedSpace ℝ ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.toNormedSpace
  let T (j : ℕ) : (E [×j]→L[ℝ] F) →L[ℝ] ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × E) (E [×j]→L[ℝ] F)
      (ContinuousLinearMap.fst ℝ ℝ E)
  let X (j : ℕ) : (E [×j + 1]→L[ℝ] F) →L[ℝ] ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × E) E (E [×j]→L[ℝ] F)).flip
      (ContinuousLinearMap.snd ℝ ℝ E)).comp
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => E) F).toContinuousLinearEquiv.toContinuousLinearMap
  have hu : UniqueDiffOn ℝ (J ×ˢ U) := hJ.prod hU.uniqueDiffOn
  have hs (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (k j : ℕ) : ContDiffOn ℝ ∞ (H v k j) (J ×ˢ U) :=
    spatial_iteratedFDeriv_contDiffOn
      (G := fun t y => iteratedDerivWithin k (fun s => v s y) J t) hU
      (time_iteratedDerivWithin_contDiffOn hJ hU hv k) j
  have hd (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (k j : ℕ) : EqOn (fderivWithin ℝ (H v k j) (J ×ˢ U))
      (fun p => T j (H v (k + 1) j p) + X j (H v k (j + 1) p)) (J ×ˢ U) := by
    intro p hp
    exact fderivWithin_mixed_jet hJ hacc hU hv k j hp
  have hsucc (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (m k j : ℕ) (p : ℝ × E) (hp : p ∈ J ×ˢ U) :
      iteratedFDerivWithin ℝ (m + 1) (H v k j) (J ×ˢ U) p =
        (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × E) (E [×j]→L[ℝ] F)).symm
          ((T j).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ m (H v (k + 1) j) (J ×ˢ U) p) +
          (X j).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ m (H v k (j + 1)) (J ×ˢ U) p)) := by
    exact iteratedFDerivWithin_succ_of_linear_decomposition hu (H v k j)
      (H v (k + 1) j) (H v k (j + 1)) (T j) (X j) m hp
      ((hs v hv (k + 1) j p hp).of_le (by exact_mod_cast le_top))
      ((hs v hv k (j + 1) p hp).of_le (by exact_mod_cast le_top)) (hd v hv k j)
  have hall (m : ℕ) : ∀ k j, ∃ B : ℝ, ∀ i, ∀ p ∈ S,
      ‖iteratedFDerivWithin ℝ m (H (f i) k j) (J ×ˢ U) p‖ ≤ B := by
    induction m with
    | zero =>
      intro k j
      obtain ⟨B, hB⟩ := hb k j
      exact ⟨B, fun i p hp => by rw [norm_iteratedFDerivWithin_zero]; exact hB i p hp⟩
    | succ m ih =>
      intro k j
      obtain ⟨B₁, hB₁⟩ := ih (k + 1) j
      obtain ⟨B₂, hB₂⟩ := ih k (j + 1)
      refine ⟨‖T j‖ * B₁ + ‖X j‖ * B₂, fun i p hp => ?_⟩
      rw [hsucc (f i) (hf i) m k j p (hS hp), LinearIsometryEquiv.norm_map]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((T j).norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_left (hB₁ i p hp) (norm_nonneg _))
      · exact ((X j).norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_left (hB₂ i p hp) (norm_nonneg _))
  let L : (E [×0]→L[ℝ] F) →L[ℝ] F :=
    (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨B, hB⟩ := hall n 0 0
  refine ⟨‖L‖ * B, fun i p hp => ?_⟩
  have he : iteratedFDerivWithin ℝ n (Function.uncurry (f i)) (J ×ˢ U) p =
      L.compContinuousMultilinearMap (iteratedFDerivWithin ℝ n (H (f i) 0 0) (J ×ˢ U) p) := by
    rw [← L.iteratedFDerivWithin_comp_left
      ((hs (f i) (hf i) 0 0 p (hS hp)).of_le (by exact_mod_cast le_top)) hu (hS hp) le_rfl]
    rfl
  rw [he]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (hB i p hp) (norm_nonneg _))

end MixedJets

end Bamler.MetricFlow.TwoVariableCalculus
