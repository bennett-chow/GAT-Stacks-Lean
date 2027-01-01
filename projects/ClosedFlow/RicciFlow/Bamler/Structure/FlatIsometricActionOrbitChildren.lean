/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Local one-parameter families of affine isometries are differentiable

The analytic leaf of (β1a-1c) and (β1a-1d) (`FlatIsometricActionGeneratorChildren.lean`), Bamler
III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138.

`flatIsoOrbit_affineFamily_hasDerivAt`: let `t ↦ A t` be a family of affine isometries of a
finite-dimensional normed space with `A 0 = id`, the local group law
`A (s + t) = A s ∘ A t` for `|s|, |t| < δ`, and `s ↦ A s p` continuous on `(-δ, δ)`. Then every
orbit `t ↦ A t p` has derivative `D p + b` at `0`, for one continuous linear `D` and one `b`.

*Proof* (mollification, avoiding Lie theory). Write `L t` for the linear part. For `0 < h` small,
`L t (∫₀ʰ L s u ds) = ∫ₜ^{t+h} L s u ds` is differentiable in `t`, so the submodule `W` of
directions `u` with `t ↦ L t u` differentiable at `0` contains `h⁻¹ ∫₀ʰ L s u ds → u`; being
finite-dimensional it is closed, hence `W = ⊤`. For the translation part,
`∫ₜ^{t+h} A s 0 ds = L t (∫₀ʰ A s 0 ds) + h • A t 0`. Then `D u = (d/dt)|₀ L t u` is linear.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace RicciFlow.Bamler.Structure
namespace FlatIsoOrbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- A function continuous on `[-c, c]` agrees there with a globally continuous function. -/
private theorem exists_continuous_eqOn_Icc {c : ℝ} (hc : 0 ≤ c) {f : ℝ → E}
    (hf : ContinuousOn f (Icc (-c) c)) :
    ∃ g : ℝ → E, Continuous g ∧ EqOn g f (Icc (-c) c) := by
  refine ⟨fun s => f (max (-c) (min c s)), ?_, ?_⟩
  · exact hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s => ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · intro s hs
    change f (max (-c) (min c s)) = f s
    rw [min_eq_right hs.2, max_eq_right hs.1]

omit [FiniteDimensional ℝ E] in
/-- The sliding integral `t ↦ ∫ₜ^{t+h} g` of a continuous function is differentiable. -/
private theorem hasDerivAt_slide {g : ℝ → E} (hg : Continuous g) (h : ℝ) :
    HasDerivAt (fun t => ∫ s in t..t + h, g s) (g h - g 0) 0 := by
  have h1 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t + h, g s) (g h) 0 := by
    have := ((hg.integral_hasStrictDerivAt 0 (0 + h)).hasDerivAt).comp_add_const 0 h
    simpa only [zero_add] using this
  have h2 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g 0) 0 :=
    (hg.integral_hasStrictDerivAt 0 0).hasDerivAt
  refine (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact (intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)).symm

/-- `|t| < c` holds near `0`. -/
private theorem eventually_abs_lt {c : ℝ} (hc : 0 < c) : ∀ᶠ t : ℝ in 𝓝 0, |t| < c := by
  filter_upwards [(isOpen_Ioo (a := -c) (b := c)).mem_nhds ⟨by linarith, hc⟩] with t ht
  exact abs_lt.mpr ht

/-- **Analytic leaf.** A continuous local one-parameter family of affine isometries of a
finite-dimensional space has orbits differentiable at `0`, with affine velocity `D p + b`. -/
theorem flatIsoOrbit_affineFamily_hasDerivAt (A : ℝ → E →ᵃⁱ[ℝ] E) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ p, A 0 p = p)
    (hmul : ∀ s t, |s| < δ → |t| < δ → ∀ p, A (s + t) p = A s (A t p))
    (hc : ∀ p, ContinuousOn (fun s => A s p) (Ioo (-δ) δ)) :
    ∃ (D : E →L[ℝ] E) (b : E), ∀ p, HasDerivAt (fun t => A t p) (D p + b) 0 := by
  obtain ⟨c, hc0, hcδ⟩ : ∃ c : ℝ, 0 < c ∧ c < δ := ⟨δ / 2, by positivity, by linarith⟩
  have hIcc : Icc (-c) c ⊆ Ioo (-δ) δ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the linear parts
  have hL : ∀ t u, (A t).linearIsometry u = A t u - A t 0 := by
    intro t u
    have := (A t).map_vsub u 0
    simpa only [vsub_eq_sub, sub_zero] using this
  have hLmul : ∀ s t, |s| < δ → |t| < δ → ∀ u,
      (A (s + t)).linearIsometry u = (A s).linearIsometry ((A t).linearIsometry u) := by
    intro s t hs ht u
    rw [hL (s + t) u, hL t u, hmul s t hs ht u, hmul s t hs ht 0, ← vsub_eq_sub (A s (A t u)),
      ← (A s).map_vsub, vsub_eq_sub]
  have hL0 : ∀ u, (A 0).linearIsometry u = u := by
    intro u
    rw [hL, h0, h0, sub_zero]
  have hLc : ∀ u, ContinuousOn (fun s => (A s).linearIsometry u) (Icc (-c) c) := by
    intro u
    refine (((hc u).sub (hc 0)).mono hIcc).congr fun s _ => ?_
    exact hL s u
  -- the submodule of differentiable directions
  let W : Submodule ℝ E :=
    { carrier := {u | DifferentiableAt ℝ (fun t => (A t).linearIsometry u) 0}
      add_mem' := by
        intro u w hu hw
        simp only [mem_ofPred_eq, map_add] at hu hw ⊢
        exact hu.add hw
      zero_mem' := by
        simp only [mem_ofPred_eq, map_zero]
        exact differentiableAt_const _
      smul_mem' := by
        intro a u hu
        simp only [mem_ofPred_eq, map_smul] at hu ⊢
        exact hu.const_smul a }
  have hmemW : ∀ u, u ∈ W ↔ DifferentiableAt ℝ (fun t => (A t).linearIsometry u) 0 :=
    fun u => Iff.rfl
  -- integrating along the orbit lands in `W`
  have hint : ∀ u, ∃ g : ℝ → E, Continuous g ∧ g 0 = u ∧
      ∀ h, 0 ≤ h → h < c / 2 → (∫ s in (0 : ℝ)..h, g s) ∈ W := by
    intro u
    obtain ⟨g, hg, hgeq⟩ := exists_continuous_eqOn_Icc hc0.le (hLc u)
    have hgeq' : ∀ s ∈ Icc (-c) c, g s = (A s).linearIsometry u := fun s hs => hgeq hs
    have hg0 : g 0 = u := by
      rw [hgeq' 0 ⟨by linarith, hc0.le⟩, hL0]
    refine ⟨g, hg, hg0, fun h hh0 hh => ?_⟩
    rw [hmemW]
    have key : ∀ t, |t| < c / 2 →
        (A t).linearIsometry (∫ s in (0 : ℝ)..h, g s) = ∫ s in t..t + h, g s := by
      intro t ht
      rw [← (A t).linearIsometry.intervalIntegral_comp_comm]
      have hsh := intervalIntegral.integral_comp_add_left g t (a := 0) (b := h)
      rw [add_zero] at hsh
      rw [← hsh]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hh0] at hs
      obtain ⟨hs1, hs2⟩ := hs
      obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
      have hsI : s ∈ Icc (-c) c := ⟨by linarith, by linarith⟩
      have htsI : t + s ∈ Icc (-c) c := ⟨by linarith, by linarith⟩
      change (A t).linearIsometry (g s) = g (t + s)
      rw [hgeq' s hsI, hgeq' (t + s) htsI, hLmul t s (by rw [abs_lt]; constructor <;> linarith)
        (by rw [abs_lt]; constructor <;> linarith)]
    refine (hasDerivAt_slide hg h).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_abs_lt (half_pos hc0)] with t ht
    exact key t ht
  -- `W` is everything
  have hW : ∀ u, DifferentiableAt ℝ (fun t => (A t).linearIsometry u) 0 := by
    intro u
    obtain ⟨g, hg, hg0, hgW⟩ := hint u
    have hT : Tendsto (fun h : ℝ => h⁻¹ • ∫ s in (0 : ℝ)..h, g s) (𝓝[>] 0) (𝓝 u) := by
      have := (hg.integral_hasStrictDerivAt 0 0).hasDerivAt.tendsto_slope_zero_right
      simp only [zero_add, intervalIntegral.integral_same, sub_zero] at this
      rwa [hg0] at this
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h⁻¹ • (∫ s in (0 : ℝ)..h, g s) ∈ (W : Set E) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hc0)] with h hh
      exact W.smul_mem _ (hgW h hh.1.le hh.2)
    have hcl := mem_closure_of_tendsto hT hev
    rw [W.closed_of_finiteDimensional.closure_eq] at hcl
    exact (hmemW u).1 hcl
  -- the translation part
  have hb : DifferentiableAt ℝ (fun t => A t 0) 0 := by
    obtain ⟨g, hg, hgeq⟩ := exists_continuous_eqOn_Icc hc0.le (((hc 0).mono hIcc))
    have hgeq' : ∀ s ∈ Icc (-c) c, g s = A s 0 := fun s hs => hgeq hs
    obtain ⟨h, hh0, hhc⟩ : ∃ h : ℝ, 0 < h ∧ h < c / 2 := ⟨c / 4, by positivity, by linarith⟩
    have key : ∀ t, |t| < c / 2 → A t 0 =
        h⁻¹ • ((∫ s in t..t + h, g s) - (A t).linearIsometry (∫ s in (0 : ℝ)..h, g s)) := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
      have hsh := intervalIntegral.integral_comp_add_left g t (a := 0) (b := h)
      rw [add_zero] at hsh
      rw [← hsh, ← (A t).linearIsometry.intervalIntegral_comp_comm]
      have hcongr : EqOn (fun s => g (t + s))
          (fun s => (A t).linearIsometry (g s) + A t 0) (uIcc 0 h) := by
        intro s hs
        rw [uIcc_of_le hh0.le] at hs
        obtain ⟨hs1, hs2⟩ := hs
        have hsI : s ∈ Icc (-c) c := ⟨by linarith, by linarith⟩
        have htsI : t + s ∈ Icc (-c) c := ⟨by linarith, by linarith⟩
        change g (t + s) = (A t).linearIsometry (g s) + A t 0
        rw [hgeq' s hsI, hgeq' (t + s) htsI, hmul t s (by rw [abs_lt]; constructor <;> linarith)
          (by rw [abs_lt]; constructor <;> linarith), hL t, sub_add_cancel]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add
        (f := fun x => (A t).linearIsometry (g x)) (g := fun _ => A t 0)
        (((A t).linearIsometry.continuous.comp hg).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, add_sub_cancel_left,
        smul_smul, inv_mul_cancel₀ hh0.ne', one_smul]
    have hd : DifferentiableAt ℝ (fun t =>
        h⁻¹ • ((∫ s in t..t + h, g s) - (A t).linearIsometry (∫ s in (0 : ℝ)..h, g s))) 0 :=
      ((hasDerivAt_slide hg h).differentiableAt.sub (hW _)).const_smul h⁻¹
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_abs_lt (half_pos hc0)] with t ht
    exact key t ht
  -- the velocity
  let Dl : E →ₗ[ℝ] E :=
    { toFun := fun u => deriv (fun t => (A t).linearIsometry u) 0
      map_add' := by
        intro u w
        simp only [map_add]
        exact deriv_add (hW u) (hW w)
      map_smul' := by
        intro a u
        simp only [map_smul, RingHom.id_apply]
        exact deriv_const_smul a (hW u) }
  refine ⟨LinearMap.toContinuousLinearMap Dl, deriv (fun t => A t 0) 0, fun p => ?_⟩
  have hfun : (fun t => A t p) = fun t => (A t).linearIsometry p + A t 0 := by
    funext t
    rw [hL, sub_add_cancel]
  rw [hfun, LinearMap.coe_toContinuousLinearMap']
  exact (hW p).hasDerivAt.add hb.hasDerivAt

end FlatIsoOrbit
end RicciFlow.Bamler.Structure
