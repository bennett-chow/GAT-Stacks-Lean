/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import SpatialSmoothingDyadic
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates

/-! # Smooth comparison functions without an exact prescribed-volume solve

The contact calculation is adapted from Peng Lu's OriginalDyadicComparisonSources.
Retaining the full maximum removes any normalization requirement on the implicit
step. Only the auxiliary potential needs to have supremum zero.
-/

noncomputable section
open Set MeasureTheory Filter Manifold DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff

namespace MMPCheck

open FCapacityCanonicalApproximation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [CompactSpace M] [Nonempty M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [FiniteDimensional ℂ E] [CompactSpace M] [Nonempty M] in
private lemma semipos_of_positive {η : DifferentialForm II M 2} {x : M}
    (h : PosAt η x) : SemiposAt η x := by
  intro w
  by_cases hw : w = 0
  · subst w
    exact le_of_eq ((η x).map_coord_zero 0 rfl).symm
  exact (h w hw).le

/-- At a maximum of v minus c times u the determinant ratio is at most
c to the complex dimension. The last inequality retains the value of v. -/
theorem spatial_smoothing_max (θ h : DifferentialForm II M 2) (u v : Sc) (c : ℝ)
    (hc : 1 ≤ c) (hθ : IsReal11 θ) (hh : IsReal11 h)
    (hθp : ∀ x, PosAt θ x) (hhp : ∀ x, PosAt h x) :
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
    let Ω := fun w : Sc => θ + manifoldDdc J w w.contMDiff
    (∀ x, PosAt (Ω u) x) → (∀ x, PosAt (Ω v) x) →
    ∃ y, volumeRatio (Ω v) h y ≤ c ^ Module.finrank ℂ E * volumeRatio (Ω u) h y ∧
      ∀ x, c * (-u x) - (-v x) ≤ c * (-u y) - (-v y) := by
  intro J Ω hu hv'
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have hd := contMDiff_affine v.contMDiff u.contMDiff (-c) 0
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hd.continuous.continuousOn
  refine ⟨y, ?_, ?_⟩
  · have hsemi : SemiposAt (c • Ω u - Ω v) y := by
      intro w
      have hm := manifoldDdc_nonpos_of_isLocalMax E M _ hd y
        (hy.isLocalMax (Filter.univ_mem)) w
      rw [manifoldDdc_affine_apply v.contMDiff u.contMDiff (-c) 0 hd] at hm
      have h0 := mul_nonneg (sub_nonneg.mpr hc) (semipos_of_positive (hθp y) w)
      dsimp only [Ω]
      rw [form_sub_apply, form_smul_apply, form_add_apply, form_add_apply]
      linarith only [hm, h0]
    have ht (w : Sc) : IsReal11 (Ω w) :=
      isReal11_add hθ (isReal11_manifoldDdc w.contMDiff)
    rw [← (pointwise_scaling E M (Ω u) h h y c hc').1]
    exact (form_trace_volume E M (Ω v) (c • Ω u) h h y (ht v) (isReal11_smul c (ht u))
      hh hh (hv' y) (posAt_smul hc' (hu y)) (hhp y)).2.1 hsemi
  · intro x
    have hxy : v x + -c * u x + 0 ≤ v y + -c * u y + 0 := hy (mem_univ x)
    linarith only [hxy]

/-- A smooth upper determinant bound and auxiliary lower determinant
bounds suffice for uniform oscillation, with no lower bound on L. -/
theorem spatial_smoothing_oscillation (μ : Measure M) (θ h : DifferentialForm II M 2) :
  IsProbabilityMeasure μ → μ.IsOpenPosMeasure →
  let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
  let Ω := fun v : Sc => θ + manifoldDdc J v v.contMDiff
  let normalized := fun v : Sc => (∀ x, v x ≤ 0) ∧ ∃ x, v x = 0
  let good := fun v : Sc => normalized v ∧ ∀ x, PosAt (Ω v) x
  ∀ (m : ℕ) (p q H K C L : ℝ) (F u : Sc),
    0 < m → 2 * Module.finrank ℂ E ≤ m → p.HolderConjugate q → 0 ≤ K →
    0 ≤ C → 0 < L →
    IsReal11 θ → IsReal11 h → (∀ x, PosAt θ x) → (∀ x, PosAt h x) →
    (∀ x, SemiposAt (H • h - θ) x) →
    (∀ v : Sc, normalized v → (∀ x, SemiposAt (H • h + manifoldDdc J v v.contMDiff) x) →
      (∫ x, (-v x) ^ ((m : ℝ) * q) ∂μ) ^ (1 / q) ≤ C) →
    (∀ G : Sc, (∀ x, 0 < G x) → (∫ x, G x ∂μ) = 1 →
      ∃ v, good v ∧ ∀ x, L * G x / 2 ≤ volumeRatio (Ω v) h x) →
    (∀ x, 0 < F x) → (∫ x, F x ∂μ) = 1 → (∫ x, F x ^ p ∂μ) ^ (1 / p) ≤ K →
    good u → (∀ x, volumeRatio (Ω u) h x ≤ 3 * L * F x / 2) →
      ∀ x, -u x ≤ 4 * (3 * (1 + K * C)) ^ (1 / (m : ℝ)) := by
  intro hμ hopen J Ω normalized good m p q H K C L F u hm hmn hpq hK hC hL hθ hh
    hθp hhp hle hmom solve hf hmass hnorm hu hvol
  let P := fun Y : M → ℝ => ∃ v : Sc, good v ∧ Y = fun x => -v x
  have hkc : 0 ≤ 3 * (1 + K * C) := by positivity
  refine spatial_dyadic_comparison μ (Module.finrank ℂ E) m p q K C
    ((3 * (1 + K * C)) ^ (1 / (m : ℝ))) F (fun x => -u x) P hm hmn hpq hK
    (Real.rpow_nonneg hkc _) ?_ F.contMDiff.continuous hf hmass hnorm ⟨u, hu, rfl⟩ ?_ ?_
  · rw [one_div, Real.rpow_inv_natCast_pow hkc hm.ne']
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨v.contMDiff.continuous.neg, fun x => neg_nonneg.mpr (hv.1.1 x), hmom v hv.1 ?_⟩
    intro x
    have hd := semiposAt_add (hle x) (semipos_of_positive (hv.2 x))
    dsimp only [Ω] at hd
    rwa [← add_assoc, sub_add_cancel] at hd
  rintro _ ⟨v, hv, rfl⟩
  let R := fun x => F x * (1 + (-v x) ^ m)
  let Z := ∫ x, R x ∂μ
  have hp (x) : 0 < R x :=
    mul_pos (hf x) (add_pos_of_pos_of_nonneg zero_lt_one
      (pow_nonneg (neg_nonneg.mpr (hv.1.1 x)) m))
  have hr : ContMDiff II 𝓘(ℝ) ∞ R :=
    F.contMDiff.mul (contMDiff_const.add (v.contMDiff.neg.pow m))
  have hz : 0 < Z := by
    have hi : Integrable R μ :=
      hr.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfi : Integrable (F : M → ℝ) μ :=
      F.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : (∫ x, F x ∂μ) ≤ Z := by
      apply integral_mono hfi hi
      intro x
      exact le_mul_of_one_le_right (hf x).le
        (le_add_of_nonneg_right (pow_nonneg (neg_nonneg.mpr (hv.1.1 x)) m))
    rw [hmass] at h1
    exact zero_lt_one.trans_le h1
  let G : Sc := ⟨fun x => Z⁻¹ * R x, contMDiff_const.mul hr⟩
  have hg : (∫ x, G x ∂μ) = 1 := by
    change (∫ x, Z⁻¹ * R x ∂μ) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hz.ne'
  obtain ⟨w, hw, he⟩ := solve G (fun x => mul_pos (inv_pos.mpr hz) (hp x)) hg
  refine ⟨fun x => -w x, ⟨w, hw, rfl⟩, fun c hc => ?_⟩
  obtain ⟨y, hy, hxy⟩ := spatial_smoothing_max θ h u w c hc hθ hh hθp hhp hu.2 hw.2
  refine ⟨y, ?_, fun x => (hxy x).trans (sub_le_self _ (neg_nonneg.mpr (hw.1.1 y)))⟩
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have cmp : L * G y / 2 ≤ c ^ Module.finrank ℂ E * (3 * L * F y / 2) :=
    (he y).trans (hy.trans (mul_le_mul_of_nonneg_left (hvol y) (by positivity)))
  apply le_of_mul_le_mul_right _ (mul_pos hL (hf y))
  change (1 + (-v y) ^ m) * (L * F y) ≤ c ^ Module.finrank ℂ E * (3 * Z) * (L * F y)
  calc
    _ = (2 * Z) * (L * G y / 2) := by
      change _ = (2 * Z) * (L * (Z⁻¹ * (F y * (1 + (-v y) ^ m))) / 2)
      field_simp
    _ ≤ (2 * Z) * (c ^ Module.finrank ℂ E * (3 * L * F y / 2)) :=
      mul_le_mul_of_nonneg_left cmp (by positivity)
    _ = _ := by ring

end MMPCheck
end
