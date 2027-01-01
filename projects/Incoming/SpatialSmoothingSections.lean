/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu restart argument.
-/
import RicciFlow.Analysis.Elliptic.KltSmoothing
import Mathlib.MeasureTheory.Group.Arithmetic

/-! # From one collection of defining sections to the smoothing envelope

On each chart the vanishing components occupy distinct coordinate slots.
Unused slots may be filled by dummy sections of exponent zero. The factors
outside those slots stay positive on the closed polydisk, so their product
is jointly continuous up to smoothing parameter zero.
-/

open Filter Set Metric Real MeasureTheory
open scoped Topology

namespace MMPCheck

/-- In the active slots the squared norm is a positive unit times a
squared coordinate. The complementary factors, with either sign of
exponent, are included in a varying positive coefficient. -/
theorem spatial_smoothing_sections
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (V : Measure Z) {N n r : ℕ} (φ : Fin N → (Fin n → ℂ) → Z)
    (maps : ∀ k, Measurable (φ k))
    (cover : V ≤ ∑ k, (polydiskArea (Fin n)).map (φ k))
    (b : Z → ℝ) (a : Fin r → ℝ) (t : Fin r → Z → ℝ)
    (cb : Continuous b) (hb : ∀ x, 0 < b x) (ha : ∀ i, -1 < a i)
    (ct : ∀ i, Continuous (t i)) (slot : Fin N → Fin n ↪ Fin r)
    (w : Fin N → Fin n → (Fin n → ℂ) → ℝ)
    {δ : ℕ → ℝ} (hδ : ∀ j, δ j ∈ Ioc 0 1) (lim : Tendsto δ atTop (𝓝 0)) :
    let K := closedBall (0 : Fin n → ℂ) 1
    (∀ k, ContinuousOn (φ k) K) →
    (∀ k i, ContinuousOn (w k i) K) →
    (∀ k i, ∀ z ∈ K, 0 < w k i z) →
    (∀ k i, a (slot k i) = 0 ∨
      ∀ z ∈ K, t (slot k i) (φ k z) = w k i z * ‖z i‖ ^ 2) →
    (∀ k i, i ∉ range (slot k) → ∀ z ∈ K, 0 < t i (φ k z)) →
    HasKltSmoothing V
      (fun j x => b x * ∏ i, (t i x + δ j) ^ a i)
      (fun x => b x * ∏ i, t i x ^ a i) := by
  intro K charts cw hw axes off
  let S := fun k => Finset.univ.map (slot k)
  let P := K ×ˢ Icc (0 : ℝ) 1
  let U := fun k (y : (Fin n → ℂ) × ℝ) =>
    b (φ k y.1) * ∏ i ∈ (S k)ᶜ, (t i (φ k y.1) + y.2) ^ a i
  have pos (k i) (hi : i ∈ (S k)ᶜ) (y : (Fin n → ℂ) × ℝ) (hy : y ∈ P) :
      0 < t i (φ k y.1) + y.2 := by
    have out : i ∉ range (slot k) := by
      rintro ⟨l, rfl⟩
      exact (Finset.mem_compl.mp hi) (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)
    exact add_pos_of_pos_of_nonneg (off k i out y.1 hy.1) hy.2.1
  have hu (k) : ContinuousOn (U k) P := by
    have hφ : ContinuousOn (fun y : (Fin n → ℂ) × ℝ => φ k y.1) P :=
      (charts k).comp continuous_fst.continuousOn (fun _ hy => hy.1)
    refine (cb.comp_continuousOn hφ).mul (continuousOn_finsetProd _ fun i hi => ?_)
    exact (((ct i).comp_continuousOn hφ).add continuous_snd.continuousOn).rpow_const
      (fun y hy => Or.inl (pos k i hi y hy).ne')
  have positive (k) (y) (hy : y ∈ P) : 0 < U k y :=
    mul_pos (hb _) (Finset.prod_pos fun i hi => rpow_pos_of_pos (pos k i hi y hy) _)
  have ck : IsCompact K := isCompact_closedBall _ _
  have ne : K.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have cp : IsCompact P := ck.prod isCompact_Icc
  have nep : P.Nonempty := ne.prod ⟨0, le_rfl, zero_le_one⟩
  choose m hm lower using fun k i => ck.exists_isMinOn ne (cw k i)
  choose M _hM upper using fun k i => ck.exists_isMaxOn ne (cw k i)
  choose y hy bound using fun k => cp.exists_isMaxOn nep (hu k)
  refine ⟨?_, ?_, N, n, φ, fun k i => a (slot k i), fun k i => w k i (m k i),
    fun k i => w k i (M k i), fun k => U k (y k), δ, maps, cover,
    fun _ _ => ha _, fun k i => hw k i _ (hm k i), fun k => (positive k _ (hy k)).le,
    fun j => ⟨(hδ j).1.le, (hδ j).2⟩, lim, ?_⟩
  · intro j
    exact cb.measurable.mul (Finset.measurable_prod _ fun i _ =>
      ((ct i).measurable.add measurable_const).pow_const _)
  · exact cb.measurable.mul (Finset.measurable_prod _ fun i _ => (ct i).measurable.pow_const _)
  intro k
  filter_upwards [ae_polydisk_area] with z hz
  have mem : z ∈ K := by
    rw [show K = closedBall 0 1 from rfl, mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hz i).2.le
  have pm (j) : (z, δ j) ∈ P := ⟨mem, (hδ j).1.le, (hδ j).2⟩
  have pm₀ : (z, (0 : ℝ)) ∈ P := ⟨mem, le_rfl, zero_le_one⟩
  have fac (s : ℝ) :
      b (φ k z) * ∏ i, (t i (φ k z) + s) ^ a i =
      U k (z, s) * ∏ i, (w k i z * ‖z i‖ ^ 2 + s) ^ a (slot k i) := by
    rw [← Finset.prod_compl_mul_prod (S k), ← mul_assoc]
    refine congrArg (U k (z, s) * ·) ?_
    unfold S
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases axes k i with h | h
    · rw [h, rpow_zero, rpow_zero]
    rw [h z mem]
  refine ⟨fun i => w k i z, fun j => U k (z, δ j), U k (z, 0),
    fun i => ⟨lower k i mem, upper k i mem⟩,
    fun j => ⟨positive k _ (pm j), bound k (pm j)⟩, positive k _ pm₀, ?_, ?_, fun j => fac (δ j)⟩
  · have tend : Tendsto (fun j => (z, δ j)) atTop (𝓝[P] (z, (0 : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds lim) (Eventually.of_forall pm)
    exact (hu k _ pm₀).tendsto.comp tend
  simpa only [add_zero] using fac 0

end MMPCheck
