/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Normed.UniformPacking
import HarmonicMaps.Geometry.AffineDistance
import HarmonicMaps.Topology.MetricSpace.SeparatedCover
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fintype.Prod

/-!
# Packing near a lower-dimensional affine subspace

Actual finite nets in the tangential and normal projection images control the
inventory. No separation of projected centers is assumed. Centers may lie in
the radius-three ball, so the same estimate applies after a nearby change of
anchor. The content estimate supports every exponent above the plane rank.

Book application: Chapter9 `p:annular_decomp:symmetry_energy`, corrected v62.
-/

open Set Metric Module
open scoped NNReal ENNReal
noncomputable section

private theorem exists_finite_net_card_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset E) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (hball : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∃ A : Finset E,
      (∀ x ∈ S, ∃ y ∈ A, dist x y ≤ δ) ∧
      (A.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ E := by
  classical
  let ε : ℝ≥0 := ⟨δ, hδ.le⟩
  obtain ⟨C, hCS, hC, hsep, hcover⟩ :=
    Metric.exists_finite_separated_cover_of_totallyBounded
      (ε := ε) (show 0 < ε from hδ) S.finite_toSet.totallyBounded
  refine ⟨hC.toFinset, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover hx
    refine ⟨y, hC.mem_toFinset.mpr hy, ?_⟩
    change edist x y ≤ (ε : ℝ≥0∞) at hxy
    rw [edist_nndist] at hxy
    exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hxy)
  · apply Finset.card_le_pow_of_separated_closedBall _ 0 hR hδ
    · intro x hx
      rw [dist_zero_right]
      exact hball x (hCS (hC.mem_toFinset.mp hx))
    · intro x hx y hy hxy
      have hh := hsep (hC.mem_toFinset.mp hx) (hC.mem_toFinset.mp hy) hxy
      change (ε : ℝ≥0∞) < edist x y at hh
      rw [edist_nndist] at hh
      exact (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hh)).le

namespace Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A separated finite set near a lower-dimensional affine plane has an
inventory controlled by that plane's dimension. The centers may lie within
radius three of the chosen plane anchor. -/
theorem card_mul_pow_finrank_le_of_separated_near_affine
    (J : Finset E) (a : E) (L : Submodule ℝ E) {τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hball : ∀ z ∈ J, dist z a ≤ 3)
    (hsep : ∀ z ∈ J, ∀ w ∈ J, z ≠ w → τ ≤ dist z w)
    (hnear : ∀ z ∈ J, infDist z (AffineSubspace.mk' a L : Set E) ≤ 3 * τ) :
    (J.card : ℝ) * τ ^ finrank ℝ L ≤ (49 : ℝ) ^ finrank ℝ E := by
  classical
  let p : E → L := fun z => L.orthogonalProjectionOnto (z - a)
  let q : E → Lᗮ := fun z => Lᗮ.orthogonalProjectionOnto (z - a)
  have hp (z : E) (hz : z ∈ J) : ‖p z‖ ≤ 3 :=
    (L.norm_orthogonalProjectionOnto_apply_le (z - a)).trans (by
      simpa only [dist_eq_norm] using hball z hz)
  have hq (z : E) (hz : z ∈ J) : ‖q z‖ ≤ 3 * τ := by
    change ‖Lᗮ.starProjection (z - a)‖ ≤ 3 * τ
    rw [← AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal]
    exact hnear z hz
  obtain ⟨A, hAcov, hAcard⟩ := exists_finite_net_card_le (J.image p)
    (R := 3) (δ := τ / 8) (by norm_num) (by positivity)
    (by rintro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx; exact hp z hz)
  obtain ⟨B, hBcov, hBcard⟩ := exists_finite_net_card_le (J.image q)
    (R := 3 * τ) (δ := τ / 8) (by positivity) (by positivity)
    (by rintro x hx; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx; exact hq z hz)
  have hAratio : 1 + 2 * (3 : ℝ) / (τ / 8) = 1 + 48 / τ := by
    field_simp [hτ.ne']
    ring
  have hBratio : 1 + 2 * (3 * τ) / (τ / 8) = (49 : ℝ) := by
    field_simp [hτ.ne']
    ring
  rw [hAratio] at hAcard
  rw [hBratio] at hBcard
  have hAchoose (z : J) : ∃ v : A, dist (p z) v ≤ τ / 8 := by
    obtain ⟨v, hv, hdist⟩ := hAcov (p z) (Finset.mem_image.mpr ⟨z, z.property, rfl⟩)
    exact ⟨⟨v, hv⟩, hdist⟩
  have hBchoose (z : J) : ∃ v : B, dist (q z) v ≤ τ / 8 := by
    obtain ⟨v, hv, hdist⟩ := hBcov (q z) (Finset.mem_image.mpr ⟨z, z.property, rfl⟩)
    exact ⟨⟨v, hv⟩, hdist⟩
  choose f hf using hAchoose
  choose g hg using hBchoose
  let T : J → A × B := fun z => (f z, g z)
  have hrec (z : E) : (p z : E) + (q z : E) = z - a :=
    L.starProjection_add_starProjection_orthogonal (z - a)
  have hTi : Function.Injective T := by
    intro z w hzw
    apply Subtype.ext
    by_contra hne
    have hfst : f z = f w := congrArg Prod.fst hzw
    have hsnd : g z = g w := congrArg Prod.snd hzw
    have hpw : dist (f z : L) (p w) ≤ τ / 8 := by
      rw [hfst, dist_comm]
      exact hf w
    have hqw : dist (g z : Lᗮ) (q w) ≤ τ / 8 := by
      rw [hsnd, dist_comm]
      exact hg w
    have hpdist : dist (p z) (p w) ≤ τ / 4 := by
      have hh := dist_triangle (p z) (f z) (p w)
      linarith only [hh, hf z, hpw]
    have hqdist : dist (q z) (q w) ≤ τ / 4 := by
      have hh := dist_triangle (q z) (g z) (q w)
      linarith only [hh, hg z, hqw]
    have heq : (z : E) - (w : E) =
        ((p z : E) - (p w : E)) + ((q z : E) - (q w : E)) := by
      calc
        (z : E) - (w : E) = ((z : E) - a) - ((w : E) - a) := by abel
        _ = ((p z : E) + (q z : E)) - ((p w : E) + (q w : E)) := by
          rw [hrec, hrec]
        _ = _ := by abel
    have hdist : dist (z : E) (w : E) ≤ τ / 2 := by
      calc
        dist (z : E) (w : E) =
            ‖((p z : E) - (p w : E)) + ((q z : E) - (q w : E))‖ := by
          rw [dist_eq_norm, heq]
        _ ≤ ‖(p z : E) - (p w : E)‖ + ‖(q z : E) - (q w : E)‖ := norm_add_le _ _
        _ = dist (p z) (p w) + dist (q z) (q w) := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          rfl
        _ ≤ τ / 2 := by linarith only [hpdist, hqdist]
    have hh := hsep z z.property w w.property hne
    linarith only [hh, hdist, hτ]
  have hcard : J.card ≤ A.card * B.card := by
    simpa only [Fintype.card_coe, Fintype.card_prod] using Fintype.card_le_of_injective T hTi
  have hcardreal : (J.card : ℝ) ≤
      (1 + 48 / τ) ^ finrank ℝ L * (49 : ℝ) ^ finrank ℝ Lᗮ := by
    calc
      (J.card : ℝ) ≤ (A.card : ℝ) * B.card := by exact_mod_cast hcard
      _ ≤ (1 + 48 / τ) ^ finrank ℝ L * (49 : ℝ) ^ finrank ℝ Lᗮ := by
        gcongr
  have hmul : (1 + 48 / τ) * τ = τ + 48 := by
    field_simp [hτ.ne']
  calc
    (J.card : ℝ) * τ ^ finrank ℝ L ≤
        ((1 + 48 / τ) ^ finrank ℝ L * (49 : ℝ) ^ finrank ℝ Lᗮ) *
          τ ^ finrank ℝ L := mul_le_mul_of_nonneg_right hcardreal (pow_nonneg hτ.le _)
    _ = ((1 + 48 / τ) * τ) ^ finrank ℝ L * (49 : ℝ) ^ finrank ℝ Lᗮ := by
      rw [mul_pow]
      ring
    _ = (τ + 48) ^ finrank ℝ L * (49 : ℝ) ^ finrank ℝ Lᗮ := by rw [hmul]
    _ ≤ (49 : ℝ) ^ finrank ℝ L * (49 : ℝ) ^ finrank ℝ Lᗮ := by
      gcongr
      linarith only [hτ1]
    _ = (49 : ℝ) ^ finrank ℝ E := by
      rw [← pow_add, L.finrank_add_finrank_orthogonal]

/-- Exceptional cells of radius `2τ` around separated centers near a plane of
rank strictly below `k` have dimension-only small `k`-content. No upper bound on
`k` is required. -/
theorem sum_pow_le_of_separated_near_lower_rank_affine
    (J : Finset E) (a : E) (L : Submodule ℝ E) {τ : ℝ} {k : ℕ}
    (hτ : 0 < τ) (hτhalf : τ ≤ 1 / 2) (hLk : finrank ℝ L < k)
    (hball : ∀ z ∈ J, dist z a ≤ 3)
    (hsep : ∀ z ∈ J, ∀ w ∈ J, z ≠ w → τ ≤ dist z w)
    (hnear : ∀ z ∈ J, infDist z (AffineSubspace.mk' a L : Set E) ≤ 3 * τ) :
    ∑ _z ∈ J, (2 * τ) ^ k ≤ 2 * (98 : ℝ) ^ finrank ℝ E * τ := by
  have hτ1 : τ ≤ 1 := by linarith only [hτhalf]
  have hinventory := J.card_mul_pow_finrank_le_of_separated_near_affine
    a L hτ hτ1 hball hsep hnear
  have hcell : (2 * τ) ^ k ≤ (2 * τ) ^ (finrank ℝ L + 1) :=
    pow_le_pow_of_le_one (by positivity) (by linarith only [hτhalf]) (by omega)
  have hdim : finrank ℝ L ≤ finrank ℝ E := by
    have hh := L.finrank_add_finrank_orthogonal
    omega
  have htwo : (2 : ℝ) ^ (finrank ℝ L + 1) ≤
      (2 : ℝ) ^ (finrank ℝ E + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hdim 1)
  calc
    (∑ _z ∈ J, (2 * τ) ^ k) = (J.card : ℝ) * (2 * τ) ^ k := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J.card : ℝ) * (2 * τ) ^ (finrank ℝ L + 1) := by gcongr
    _ = (2 : ℝ) ^ (finrank ℝ L + 1) *
        ((J.card : ℝ) * τ ^ finrank ℝ L) * τ := by
      rw [mul_pow, pow_succ, pow_succ]
      ring
    _ ≤ (2 : ℝ) ^ (finrank ℝ L + 1) * (49 : ℝ) ^ finrank ℝ E * τ := by gcongr
    _ ≤ (2 : ℝ) ^ (finrank ℝ E + 1) * (49 : ℝ) ^ finrank ℝ E * τ := by gcongr
    _ = 2 * (98 : ℝ) ^ finrank ℝ E * τ := by
      rw [pow_succ]
      calc
        (2 : ℝ) ^ finrank ℝ E * 2 * 49 ^ finrank ℝ E * τ =
            2 * ((2 : ℝ) ^ finrank ℝ E * 49 ^ finrank ℝ E) * τ := by ring
        _ = 2 * (98 : ℝ) ^ finrank ℝ E * τ := by rw [← mul_pow]; norm_num

end Finset
