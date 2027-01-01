/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.HausdorffScaling
import HarmonicMaps.Geometry.Reifenberg.SubspaceFamily
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import HarmonicMaps.QuantitativeStratification.SymmetryComparison
import HarmonicMaps.QuantitativeStratification.AnnularStopping
import HarmonicMaps.QuantitativeStratification.WindowedAnnularStopping
import HarmonicMaps.QuantitativeStratification.AnnularGramSelection
import HarmonicMaps.Geometry.AffinePlaneComparison
import HarmonicMaps.QuantitativeStratification.AnnularLocalization
import HarmonicMaps.Topology.MetricSpace.WitnessRadiusEnvelope

/-!
# Actual annular subspace families, including selected Gram planes

One four-case comparison handles normal shifts and preserves the old raw
family contracts as zero-shift specializations. The new bounded-window
family uses the same Good predicate and query rule, with one Gram choice at
each fine query. Stronger scalar budgets and the larger source margin are
explicit. No old/new image identity or new-family pinching is asserted.
Source: working2026-10-26-v84, Chapter9, `l:annular_decomp:gram_subspace_family`.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section



namespace AffineSubspace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem image_half_inter_ball (P : AffineSubspace ℝ E) (x : E) (r : ℝ) :
    (fun y : E => (1 / 2 : ℝ) • y) '' ((P : Set E) ∩ ball ((2 : ℝ) • x) (2 * r)) =
      (P.map (AffineMap.homothety (0 : E) (1 / 2)) : Set E) ∩ ball x r := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzP, hzb⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact ⟨z, hzP, by simp [AffineMap.homothety_apply]⟩
    · have hd : dist ((1 / 2 : ℝ) • z) x = (1 / 2 : ℝ) * dist z ((2 : ℝ) • x) := by
        calc
          dist ((1 / 2 : ℝ) • z) x =
              dist ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • ((2 : ℝ) • x)) := by
            simp [smul_smul]
          _ = (1 / 2 : ℝ) * dist z ((2 : ℝ) • x) := by
            rw [dist_smul₀]
            norm_num
      rw [mem_ball, hd]
      linarith only [mem_ball.mp hzb]
  · rintro ⟨⟨z, hzP, hzy⟩, hyb⟩
    have hzy' : (1 / 2 : ℝ) • z = y := by
      simpa only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero,
        vadd_eq_add, add_zero] using hzy
    refine ⟨z, ⟨hzP, ?_⟩, hzy'⟩
    have hzy'' : z = (2 : ℝ) • y := by
      rw [← hzy', smul_smul]
      norm_num
    rw [mem_ball, hzy'', dist_smul₀]
    norm_num only [Real.norm_ofNat]
    exact mul_lt_mul_of_pos_left (mem_ball.mp hyb) (by norm_num)

/-- The same open clipping ball is preserved exactly by the physical-to-unit
dilation. No source-domain symmetry assumption is changed. -/
private theorem hausdorffEDist_half_inter_ball (P Q : AffineSubspace ℝ E) (x : E) (r : ℝ) :
    hausdorffEDist
      ((P.map (AffineMap.homothety (0 : E) (1 / 2)) : Set E) ∩ ball x r)
      ((Q.map (AffineMap.homothety (0 : E) (1 / 2)) : Set E) ∩ ball x r) =
      (1 / 2 : ℝ≥0∞) * hausdorffEDist
        ((P : Set E) ∩ ball ((2 : ℝ) • x) (2 * r))
        ((Q : Set E) ∩ ball ((2 : ℝ) • x) (2 * r)) := by
  rw [← image_half_inter_ball P x r, ← image_half_inter_ball Q x r]
  have hf (y z : E) : edist ((1 / 2 : ℝ) • y) ((1 / 2 : ℝ) • z) =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * edist y z := by
    rw [edist_dist, edist_dist, dist_smul₀,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  simpa using Metric.hausdorffEDist_image_of_edist_eq_mul
    (fun y : E => (1 / 2 : ℝ) • y) (K := (1 / 2 : ℝ≥0)) (by norm_num) hf
    ((P : Set E) ∩ ball ((2 : ℝ) • x) (2 * r))
    ((Q : Set E) ∩ ball ((2 : ℝ) • x) (2 * r))

end AffineSubspace

/- One-use record transport. The geometric inputs concern physical centers B2
and physical partner scales below4. All base radii remain unrestricted above.
This helper does not change the underlying Sobolev map or any score domain. -/
private theorem isReifenbergSubspaceFamily_half_of_physical_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} {Δ : ℝ≥0} (c : E → ℝ) (L : E → ℝ → AffineSubspace ℝ E)
    (hLip : LipschitzWith 2 c)
    (hcut : ∀ x ∈ ball (0 : E) 2, c x ∈ Ico 0 4)
    (hdim : ∀ x ∈ ball (0 : E) 2, ∀ r, 0 < r → c x ≤ r → r ≤ 4 →
      Module.finrank ℝ (L x r).direction = k)
    (hinter : ∀ x ∈ ball (0 : E) 2, ∀ r, 0 < r → c x ≤ r → r ≤ 4 →
      ((L x r : Set E) ∩ ball x r).Nonempty)
    (hcoh : ∀ x ∈ ball (0 : E) 2, ∀ r, 0 < r → c x ≤ r →
      ∀ y₁ ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 2,
      ∀ y₂ ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 2, ∀ s₁ s₂,
      max (c y₁) (r / (10 : ℝ) ^ 13) < s₁ → s₁ < min ((10 : ℝ) ^ 13 * r) 4 →
      max (c y₂) (r / (10 : ℝ) ^ 13) < s₂ → s₂ < min ((10 : ℝ) ^ 13 * r) 4 →
      hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball x ((10 : ℝ) ^ 13 * r))
        ((L y₂ s₂ : Set E) ∩ ball x ((10 : ℝ) ^ 13 * r)) ≤
        ENNReal.ofReal ((Δ : ℝ) * r)) :
    IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
      (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
        (AffineMap.homothety (0 : E) (1 / 2))) := by
  have hcenter {x : E} (hx : x ∈ ball (0 : E) 1) :
      (2 : ℝ) • x ∈ ball (0 : E) 2 := by
    rw [mem_ball, dist_zero_right, norm_smul]
    norm_num only [Real.norm_ofNat]
    have hh : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    linarith only [hh]
  have hdir (P : AffineSubspace ℝ E) :
      (P.map (AffineMap.homothety (0 : E) (1 / 2))).direction = P.direction := by
    rw [AffineSubspace.map_direction, AffineMap.homothety_linear,
      Submodule.map_smul _ _ _ (by norm_num), Submodule.map_id]
  constructor
  · have hh : LipschitzWith 10 (fun x => c ((2 : ℝ) • x) / 2) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hd := hLip.dist_le_mul ((2 : ℝ) • x) ((2 : ℝ) • y)
      norm_num only [NNReal.coe_ofNat, dist_smul₀, Real.norm_ofNat] at hd
      rw [Real.dist_eq, ← sub_div, abs_div]
      norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2), NNReal.coe_ofNat]
      rw [Real.dist_eq] at hd
      nlinarith only [hd, dist_nonneg (x := x) (y := y)]
    exact hh.lipschitzOnWith
  · intro x hx
    have hh := hcut ((2 : ℝ) • x) (hcenter hx)
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  · intro x hx r hr hcr hr2
    refine ⟨inferInstance, ?_⟩
    rw [hdir]
    exact hdim _ (hcenter hx) _ (by linarith only [hr])
      (by linarith only [hcr]) (by linarith only [hr2])
  · intro x hx r hr hcr hr2
    have hh := hinter ((2 : ℝ) • x) (hcenter hx) (2 * r)
      (by linarith only [hr]) (by linarith only [hcr]) (by linarith only [hr2])
    rw [← AffineSubspace.image_half_inter_ball]
    exact hh.image _
  · intro x hx r hr hcr y₁ hy₁ y₂ hy₂ s₁ s₂ hs₁ hs₁' hs₂ hs₂'
    have hpartner {y : E}
        (hy : y ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 1) :
        (2 : ℝ) • y ∈ ball ((2 : ℝ) • x) ((10 : ℝ) ^ 13 * (2 * r)) ∩ ball 0 2 := by
      refine ⟨?_, hcenter hy.2⟩
      rw [mem_ball, dist_smul₀]
      norm_num only [Real.norm_ofNat]
      have hh := mul_lt_mul_of_pos_left (mem_ball.mp hy.1) (by norm_num : (0 : ℝ) < 2)
      nlinarith only [hh]
    have hlower {y : E} {s : ℝ}
        (hs : max (c ((2 : ℝ) • y) / 2) (r / (10 : ℝ) ^ 13) < s) :
        max (c ((2 : ℝ) • y)) ((2 * r) / (10 : ℝ) ^ 13) < 2 * s := by
      apply max_lt
      · linarith only [(max_lt_iff.mp hs).1]
      · have hh := (max_lt_iff.mp hs).2
        calc
          (2 * r) / (10 : ℝ) ^ 13 = 2 * (r / (10 : ℝ) ^ 13) := by ring
          _ < 2 * s := mul_lt_mul_of_pos_left hh (by norm_num)
    have hupper {s : ℝ} (hs : s < min ((10 : ℝ) ^ 13 * r) 2) :
        2 * s < min ((10 : ℝ) ^ 13 * (2 * r)) 4 := by
      apply lt_min
      · nlinarith only [(lt_min_iff.mp hs).1]
      · linarith only [(lt_min_iff.mp hs).2]
    have hh := hcoh ((2 : ℝ) • x) (hcenter hx) (2 * r)
      (by linarith only [hr]) (by linarith only [hcr])
      ((2 : ℝ) • y₁) (hpartner hy₁) ((2 : ℝ) • y₂) (hpartner hy₂)
      (2 * s₁) (2 * s₂) (hlower hs₁) (hupper hs₁') (hlower hs₂) (hupper hs₂')
    rw [AffineSubspace.hausdorffEDist_half_inter_ball]
    have hballscale : 2 * ((10 : ℝ) ^ 13 * r) = (10 : ℝ) ^ 13 * (2 * r) := by ring
    rw [hballscale]
    apply (mul_le_mul_right hh (1 / 2 : ℝ≥0∞)).trans
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num)]
    apply le_of_eq
    congr 1
    ring

open Set Metric EuclideanGeometry
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem annular_common_ball_clipped_comparison
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (P Q : Submodule ℝ E) {k : ℕ}
    (hP : Module.finrank ℝ P = k) (hQ : Module.finrank ℝ Q = k)
    {a b z x a₀ : E} {ℓ R S ρ K δ ε : ℝ}
    (hℓR : ℓ ≤ R) (hℓS : ℓ ≤ S)
    (hballP : ball a R ⊆ Ω) (hballQ : ball b S ⊆ Ω)
    (hcontainP : ball z ℓ ⊆ ball a R) (hcontainQ : ball z ℓ ⊆ ball b S)
    (hscoreP : weakSymmetryEnergy hu P a R < δ)
    (hscoreQ : weakSymmetryEnergy hu Q b S < δ)
    (hlocal : IsQuantitativelySymmetric hu k δ z ℓ)
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε z ℓ)
    (hcenter : z = a ∨ z = b)
    (hRK : (R / ℓ) ^ d ≤ K) (hSK : (S / ℓ) ^ d ≤ K)
    (hbudget : (20000 : ℝ) ^ 2 * K * δ ≤ ε)
    (hρ : 0 < ρ) (hℓρ : ℓ ≤ 500 * ρ) (hxz : dist x z ≤ 2 * ρ)
    (ha₀ : a₀ ∈ AffineSubspace.mk' a P) (ha₀x : dist a₀ x ≤ ρ / 4) :
    hausdorffEDist ((AffineSubspace.mk' a P : Set E) ∩ ball x ρ)
      ((AffineSubspace.mk' b Q : Set E) ∩ ball x ρ) ≤
      ENNReal.ofReal (20000 * Real.sqrt (K * δ / ε) * ρ) := by
  have hδ : 0 < δ := hlocal.tolerance_pos
  have hK1 : 1 ≤ K := (one_le_pow₀
    ((le_div_iff₀ hlocal.1).mpr (by simpa only [one_mul] using hℓR))).trans hRK
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hε : 0 < ε := (by positivity : 0 < (20000 : ℝ) ^ 2 * K * δ).trans_le hbudget
  have htiny : Real.sqrt (K * δ / ε) ≤ 1 / 20000 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 20000)).mp
    rw [Real.sq_sqrt (by positivity)]
    apply (div_le_iff₀ hε).mpr
    nlinarith only [hbudget]
  have hmargin : 5000 * Real.sqrt (K * δ / ε) + 0 ≤ 1 / 4 := by
    linarith only [htiny]
  have hh := hausdorffEDist_inter_ball_le_of_symmetry_and_normal_shifts
    (v := (0 : E)) (w := (0 : E)) (σ := (0 : ℝ))
    hu P Q hP hQ hℓR hℓS hballP hballQ hcontainP hcontainQ hscoreP hscoreQ
    hlocal hn hcenter hRK hSK hbudget hρ hℓρ hxz
    (by simpa only [add_zero] using ha₀) ha₀x (by simp) hmargin
  simpa only [add_zero, mul_zero] using hh

/- One actual partner is compared with the same base plane in the same base
clipping ball. The strict partner window is used only through its two scale
ratios. The base radius has no upper bound. -/
private theorem annular_shifted_plane_choice_base_partner
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (Good : E → ℝ → Prop)
    (P₀ : Submodule ℝ E) {k : ℕ} (hP₀ : Module.finrank ℝ P₀ = k)
    {δ ε A H R χ : ℝ} (hcert : ∀ z q, Good z q → z ∈ ball (0 : E) 3 ∧
      ∀ σ : ℝ, q / 2 ≤ σ → σ ≤ 1 → ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k δ z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ)
    (hA : 3 ≤ A) (hH : 2 * A + 3 ≤ H)
    (hHA : H ≤ 1000 * A) (hHR : H * R = 1)
    (hball : ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P₀ 0 4 < δ)
    (hbudget : (20000 : ℝ) ^ 2 * (8 * A) ^ d * δ ≤ ε)
    (hχ : 0 ≤ χ)
    (hmargin : 5000 * Real.sqrt ((8 * A) ^ d * δ / ε) + 2 * H * χ ≤ 1 / 4)
    (c : E → ℝ) (L : E → ℝ → AffineSubspace ℝ E)
    (hfallback : ∀ x r, R ≤ r → L x r = P₀.toAffineSubspace)
    (hfine : ∀ x r, 0 < r → r < R → c x ≤ r →
      ∃ (z : E) (P : Submodule ℝ E) (q : ℝ) (v : E), Good z q ∧
        dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧ Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hu P z (H * r) < δ ∧
        ‖Pᗮ.starProjection v‖ ≤ H * r * χ ∧ L x r = AffineSubspace.mk' (z + v) P)
    {x y a₀ : E} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hcr : c x ≤ r) (hcs : c y ≤ s)
    (hxy : dist y x < A * r) (hrs : r / A < s) (hsr : s < A * r)
    (ha₀ : a₀ ∈ L x r) (ha₀x : dist a₀ x ≤ (A * r) / 4) :
    hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
      ((L y s : Set E) ∩ ball x (A * r)) ≤
      ENNReal.ofReal ((20000 * Real.sqrt ((8 * A) ^ d * δ / ε) + 8 * H * χ) * (A * r)) := by
  have hA0 : 0 < A := by linarith only [hA]
  have hH0 : 0 < H := by linarith only [hA, hH]
  have hρ : 0 < A * r := mul_pos hA0 hr
  have hrAs : r < A * s := by
    have hh := (div_lt_iff₀ hA0).mp hrs
    nlinarith only [hh]
  have hanchor := ha₀x
  have hrρ : r ≤ A * r := by nlinarith only [hA, hr]
  have hshift_bound {t : ℝ} {P : Submodule ℝ E} {v : E}
      (ht : t ≤ A * r) (hv : ‖Pᗮ.starProjection v‖ ≤ H * t * χ) :
      ‖Pᗮ.starProjection v‖ ≤ H * χ * (A * r) := by
    have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg hH0.le hχ)
    nlinarith only [hv, hh]
  have hzero (P : Submodule ℝ E) :
      ‖Pᗮ.starProjection (0 : E)‖ ≤ H * χ * (A * r) := by
    simp only [map_zero, norm_zero]
    positivity
  have hpair_shift {P Q : Submodule ℝ E} {v w : E}
      (hv : ‖Pᗮ.starProjection v‖ ≤ H * χ * (A * r))
      (hw : ‖Qᗮ.starProjection w‖ ≤ H * χ * (A * r)) :
      ‖Pᗮ.starProjection v‖ + ‖Qᗮ.starProjection w‖ ≤ (2 * H * χ) * (A * r) := by
    nlinarith only [hv, hw]
  have hfour : 4 * (2 * H * χ) = 8 * H * χ := by ring
  have hP₀eq : P₀.toAffineSubspace = AffineSubspace.mk' (0 : E) P₀ := by
    ext v
    simp [AffineSubspace.mem_mk']
  have hpow {t ℓ : ℝ} (ht : 0 ≤ t) (hℓ : 0 < ℓ) (hscale : t ≤ 8 * A * ℓ) :
      (t / ℓ) ^ d ≤ (8 * A) ^ d :=
    pow_le_pow_left₀ (div_nonneg ht hℓ.le) ((div_le_iff₀ hℓ).mpr hscale) d
  have hsmallBall {z : E} {t : ℝ} (hz : z ∈ ball (0 : E) 3) (ht : t < 1) :
      ball z t ⊆ Ω := by
    apply Set.Subset.trans ?_ hball
    apply ball_subset_ball'
    have hz' : dist z 0 < 3 := hz
    linarith only [hz', ht]
  have hupper {t : ℝ} (ht : t < R) : H * t < 1 := by
    rw [← hHR]
    exact mul_lt_mul_of_pos_left ht hH0
  have hlocalAt {z : E} {q t : ℝ}
      (hg : Good z q)
      (ht : 0 < t) (htR : t < R) (hq : q ≤ 3 * t / 2) :
      IsQuantitativelySymmetric hu k δ z (H * t / 2) ∧
        ¬ IsQuantitativelySymmetric hu (k + 1) ε z (H * t / 2) := by
    have hHt := mul_le_mul_of_nonneg_right hH ht.le
    have hAt := mul_le_mul_of_nonneg_right hA ht.le
    apply (hcert z q hg).2
    · nlinarith only [hq, hHt, hAt, ht]
    · have hh := hupper htR
      linarith only [hh, mul_pos hH0 ht]
    · apply hsmallBall (hcert z q hg).1
      have hh := hupper htR
      linarith only [hh, mul_pos hH0 ht]
  by_cases hrR : R ≤ r
  · by_cases hsR : R ≤ s
    · rw [hfallback x r hrR, hfallback y s hsR, hausdorffEDist_self]
      exact bot_le
    · have hsR' : s < R := lt_of_not_ge hsR
      obtain ⟨b, Q, qb, w, hg, hby, hqb, hQ, hscore, hw, heQ⟩ := hfine y s hs hsR' hcs
      have hby' : dist b y ≤ 3 * s / 4 := by linarith only [hby, hqb]
      have hℓ : 0 < H * s / 2 := by positivity
      have hSball := hsmallBall (hcert b qb hg).1 (hupper hsR')
      have hcommon : ball b (H * s / 2) ⊆ ball (0 : E) 4 := by
        apply ball_subset_ball'
        have hb0 : dist b 0 < 3 := (hcert b qb hg).1
        have hh := hupper hsR'
        linarith only [hb0, hh, mul_pos hH0 hs]
      have hℓ4 : H * s / 2 ≤ 4 := by
        have hh := hupper hsR'
        linarith only [hh]
      have h4scale : 4 ≤ 8 * A * (H * s / 2) := by
        have hRs : R < A * s := hrR.trans_lt hrAs
        have hh := mul_lt_mul_of_pos_left hRs hH0
        rw [hHR] at hh
        nlinarith only [hh]
      have hSscale : H * s ≤ 8 * A * (H * s / 2) := by
        have hh := mul_le_mul_of_nonneg_right hA (mul_pos hH0 hs).le
        nlinarith only [hh, mul_pos hH0 hs]
      have hℓρ : H * s / 2 ≤ 500 * (A * r) := by
        have hsr' : s ≤ r := hsR'.le.trans hrR
        have hh₁ := mul_le_mul_of_nonneg_left hsr' hH0.le
        have hh₂ := mul_le_mul_of_nonneg_right hHA hr.le
        nlinarith only [hh₁, hh₂]
      have hxb : dist x b ≤ 2 * (A * r) := by
        have hh := dist_triangle x y b
        rw [dist_comm x y, dist_comm y b] at hh
        linarith only [hh, hxy, hby', hsr, hρ]
      have hloc := hlocalAt hg hs hsR' hqb
      rw [hfallback x r hrR, hP₀eq] at ha₀ ⊢
      rw [heQ]
      simpa only [add_zero, hfour] using
        hausdorffEDist_inter_ball_le_of_symmetry_and_normal_shifts
        (v := (0 : E)) (w := w) (σ := 2 * H * χ) hu P₀ Q hP₀ hQ
        hℓ4 (by linarith only [mul_pos hH0 hs]) hball hSball hcommon
        (ball_subset_ball (by linarith only [mul_pos hH0 hs])) hglobal hscore
        hloc.1 hloc.2 (Or.inr rfl) (hpow (by norm_num) hℓ h4scale)
        (hpow (mul_pos hH0 hs).le hℓ hSscale) hbudget hρ hℓρ hxb
        (by simpa only [add_zero] using ha₀) hanchor
        (hpair_shift (hzero P₀) (hshift_bound hsr.le hw)) hmargin
  · have hrR' : r < R := lt_of_not_ge hrR
    obtain ⟨a, P, qa, v, hga, hax, hqa, hP, hscoreP, hv, heP⟩ := hfine x r hr hrR' hcr
    have hax' : dist a x ≤ 3 * r / 4 := by linarith only [hax, hqa]
    have hPball := hsmallBall (hcert a qa hga).1 (hupper hrR')
    rw [heP] at ha₀ ⊢
    by_cases hsR : R ≤ s
    · have hℓ : 0 < H * r / 2 := by positivity
      have hcommon : ball a (H * r / 2) ⊆ ball (0 : E) 4 := by
        apply ball_subset_ball'
        have ha0 : dist a 0 < 3 := (hcert a qa hga).1
        have hh := hupper hrR'
        linarith only [ha0, hh, mul_pos hH0 hr]
      have hℓ4 : H * r / 2 ≤ 4 := by
        have hh := hupper hrR'
        linarith only [hh]
      have h4scale : 4 ≤ 8 * A * (H * r / 2) := by
        have hRr : R < A * r := hsR.trans_lt hsr
        have hh := mul_lt_mul_of_pos_left hRr hH0
        rw [hHR] at hh
        nlinarith only [hh]
      have hPscale : H * r ≤ 8 * A * (H * r / 2) := by
        have hh := mul_le_mul_of_nonneg_right hA (mul_pos hH0 hr).le
        nlinarith only [hh, mul_pos hH0 hr]
      have hℓρ : H * r / 2 ≤ 500 * (A * r) := by
        have hh := mul_le_mul_of_nonneg_right hHA hr.le
        linarith only [hh]
      have hxa : dist x a ≤ 2 * (A * r) := by
        rw [dist_comm]
        have hh := mul_le_mul_of_nonneg_right hA hr.le
        linarith only [hax', hh, hr]
      have hloc := hlocalAt hga hr hrR' hqa
      rw [hfallback y s hsR, hP₀eq]
      simpa only [add_zero, hfour] using
        hausdorffEDist_inter_ball_le_of_symmetry_and_normal_shifts
        (v := v) (w := (0 : E)) (σ := 2 * H * χ) hu P P₀ hP hP₀
        (by linarith only [mul_pos hH0 hr]) hℓ4 hPball hball
        (ball_subset_ball (by linarith only [mul_pos hH0 hr])) hcommon hscoreP hglobal
        hloc.1 hloc.2 (Or.inl rfl) (hpow (mul_pos hH0 hr).le hℓ hPscale)
        (hpow (by norm_num) hℓ h4scale) hbudget hρ hℓρ hxa ha₀ hanchor
        (hpair_shift (hshift_bound hrρ hv) (hzero P₀)) hmargin
    · have hsR' : s < R := lt_of_not_ge hsR
      obtain ⟨b, Q, qb, w, hgb, hby, hqb, hQ, hscoreQ, hw, heQ⟩ := hfine y s hs hsR' hcs
      have hby' : dist b y ≤ 3 * s / 4 := by linarith only [hby, hqb]
      have hQball := hsmallBall (hcert b qb hgb).1 (hupper hsR')
      have hab : dist a b ≤ 3 * r / 4 + A * r + 3 * s / 4 := by
        have h₁ := dist_triangle a x b
        have h₂ := dist_triangle x y b
        rw [dist_comm x y, dist_comm y b] at h₂
        linarith only [h₁, h₂, hax', hxy, hby']
      rw [heQ]
      by_cases hrle : r ≤ s
      · have hℓ : 0 < H * r / 2 := by positivity
        have hcontain : ball a (H * r / 2) ⊆ ball b (H * s) := by
          apply ball_subset_ball'
          have h₁ := mul_le_mul_of_nonneg_left hrle hA0.le
          have h₂ := mul_le_mul_of_nonneg_left hrle hH0.le
          have h₃ := mul_le_mul_of_nonneg_right hH hs.le
          nlinarith only [hab, hrle, h₁, h₂, h₃]
        have hPscale : H * r ≤ 8 * A * (H * r / 2) := by
          have hh := mul_le_mul_of_nonneg_right hA (mul_pos hH0 hr).le
          nlinarith only [hh, mul_pos hH0 hr]
        have hQscale : H * s ≤ 8 * A * (H * r / 2) := by
          have hh := mul_lt_mul_of_pos_left hsr hH0
          have hn := mul_nonneg hA0.le (mul_pos hH0 hr).le
          nlinarith only [hh, hn]
        have hℓρ : H * r / 2 ≤ 500 * (A * r) := by
          have hh := mul_le_mul_of_nonneg_right hHA hr.le
          linarith only [hh]
        have hxa : dist x a ≤ 2 * (A * r) := by
          rw [dist_comm]
          have hh := mul_le_mul_of_nonneg_right hA hr.le
          linarith only [hax', hh, hr]
        have hloc := hlocalAt hga hr hrR' hqa
        simpa only [hfour] using
          hausdorffEDist_inter_ball_le_of_symmetry_and_normal_shifts
          (v := v) (w := w) (σ := 2 * H * χ) hu P Q hP hQ
          (by linarith only [mul_pos hH0 hr])
          (by nlinarith only [mul_le_mul_of_nonneg_left hrle hH0.le, mul_pos hH0 hr])
          hPball hQball (ball_subset_ball (by linarith only [mul_pos hH0 hr]))
          hcontain hscoreP hscoreQ hloc.1 hloc.2 (Or.inl rfl)
          (hpow (mul_pos hH0 hr).le hℓ hPscale) (hpow (mul_pos hH0 hs).le hℓ hQscale)
          hbudget hρ hℓρ hxa ha₀ hanchor
          (hpair_shift (hshift_bound hrρ hv) (hshift_bound hsr.le hw)) hmargin
      · have hsle : s ≤ r := (lt_of_not_ge hrle).le
        have hℓ : 0 < H * s / 2 := by positivity
        have hcontain : ball b (H * s / 2) ⊆ ball a (H * r) := by
          apply ball_subset_ball'
          rw [dist_comm b a]
          have h₁ := mul_le_mul_of_nonneg_left hsle hH0.le
          have h₂ := mul_le_mul_of_nonneg_right hH hr.le
          nlinarith only [hab, hsle, h₁, h₂]
        have hPscale : H * r ≤ 8 * A * (H * s / 2) := by
          have hh := mul_lt_mul_of_pos_left hrAs hH0
          have hn := mul_nonneg hA0.le (mul_pos hH0 hs).le
          nlinarith only [hh, hn]
        have hQscale : H * s ≤ 8 * A * (H * s / 2) := by
          have hh := mul_le_mul_of_nonneg_right hA (mul_pos hH0 hs).le
          nlinarith only [hh, mul_pos hH0 hs]
        have hℓρ : H * s / 2 ≤ 500 * (A * r) := by
          have h₁ := mul_le_mul_of_nonneg_left hsle hH0.le
          have h₂ := mul_le_mul_of_nonneg_right hHA hr.le
          nlinarith only [h₁, h₂]
        have hxb : dist x b ≤ 2 * (A * r) := by
          have hh := dist_triangle x y b
          rw [dist_comm x y, dist_comm y b] at hh
          linarith only [hh, hxy, hby', hsr, hρ]
        have hloc := hlocalAt hgb hs hsR' hqb
        simpa only [hfour] using
          hausdorffEDist_inter_ball_le_of_symmetry_and_normal_shifts
          (v := v) (w := w) (σ := 2 * H * χ) hu P Q hP hQ
          (by nlinarith only [mul_le_mul_of_nonneg_left hsle hH0.le, mul_pos hH0 hs])
          (by linarith only [mul_pos hH0 hs]) hPball hQball hcontain
          (ball_subset_ball (by linarith only [mul_pos hH0 hs])) hscoreP hscoreQ
          hloc.1 hloc.2 (Or.inr rfl) (hpow (mul_pos hH0 hr).le hℓ hPscale)
          (hpow (mul_pos hH0 hs).le hℓ hQscale) hbudget hρ hℓρ hxb ha₀ hanchor
          (hpair_shift (hshift_bound hrρ hv) (hshift_bound hsr.le hw)) hmargin

/-- The unchanged raw-plane comparison is the zero-shift specialization. -/
private theorem annular_plane_choice_base_partner
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (Good : E → ℝ → Prop)
    (P₀ : Submodule ℝ E) {k : ℕ} (hP₀ : Module.finrank ℝ P₀ = k)
    {δ ε A H R : ℝ} (hcert : ∀ z q, Good z q → z ∈ ball (0 : E) 3 ∧
      ∀ σ : ℝ, q / 2 ≤ σ → σ ≤ 1 → ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k δ z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ)
    (hA : 3 ≤ A) (hH : 2 * A + 3 ≤ H)
    (hHA : H ≤ 1000 * A) (hHR : H * R = 1)
    (hball : ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P₀ 0 4 < δ)
    (hbudget : (20000 : ℝ) ^ 2 * (8 * A) ^ d * δ ≤ ε)
    (c : E → ℝ) (L : E → ℝ → AffineSubspace ℝ E)
    (hfallback : ∀ x r, R ≤ r → L x r = P₀.toAffineSubspace)
    (hfine : ∀ x r, 0 < r → r < R → c x ≤ r →
      ∃ (z : E) (P : Submodule ℝ E) (q : ℝ), Good z q ∧
        dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧ Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hu P z (H * r) < δ ∧ L x r = AffineSubspace.mk' z P)
    {x y a₀ : E} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hcr : c x ≤ r) (hcs : c y ≤ s)
    (hxy : dist y x < A * r) (hrs : r / A < s) (hsr : s < A * r)
    (ha₀ : a₀ ∈ L x r) (ha₀x : dist a₀ x ≤ 3 * r / 4) :
    hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
      ((L y s : Set E) ∩ ball x (A * r)) ≤
      ENNReal.ofReal (20000 * Real.sqrt ((8 * A) ^ d * δ / ε) * (A * r)) := by
  have hδ : 0 < δ := (weakSymmetryEnergy_nonneg hu P₀ 0 4).trans_lt hglobal
  have hK : 0 < (8 * A) ^ d := pow_pos (by linarith only [hA]) _
  have hε : 0 < ε := (by positivity :
    0 < (20000 : ℝ) ^ 2 * (8 * A) ^ d * δ).trans_le hbudget
  have htiny : Real.sqrt ((8 * A) ^ d * δ / ε) ≤ 1 / 20000 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 20000)).mp
    rw [Real.sq_sqrt (by positivity)]
    apply (div_le_iff₀ hε).mpr
    nlinarith only [hbudget]
  have hfine₀ (x : E) (r : ℝ) (hr : 0 < r) (hrR : r < R) (hcr : c x ≤ r) :
      ∃ (z : E) (P : Submodule ℝ E) (q : ℝ) (v : E), Good z q ∧
        dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧ Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hu P z (H * r) < δ ∧
        ‖Pᗮ.starProjection v‖ ≤ H * r * 0 ∧ L x r = AffineSubspace.mk' (z + v) P := by
    obtain ⟨z, P, q, hg, hz, hq, hP, hs, he⟩ := hfine x r hr hrR hcr
    refine ⟨z, P, q, 0, hg, hz, hq, hP, hs, ?_, ?_⟩
    · simp
    · simpa only [add_zero] using he
  have hanchor : dist a₀ x ≤ (A * r) / 4 := by
    have hh := mul_le_mul_of_nonneg_right hA hr.le
    linarith only [ha₀x, hh]
  have hh := annular_shifted_plane_choice_base_partner hu Good P₀ hP₀ hcert hA hH hHA hHR
    hball hglobal hbudget (χ := 0) le_rfl
    (by linarith only [htiny] :
      5000 * Real.sqrt ((8 * A) ^ d * δ / ε) + 2 * H * 0 ≤ 1 / 4)
    c L hfallback hfine₀ hr hs hcr hcs hxy hrs hsr ha₀ hanchor
  simpa only [mul_zero, add_zero] using hh

end DeGiorgi

open Set Metric
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem exists_annular_fine_plane
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω}
    (Good : E → ℝ → Prop) (P₀ : Submodule ℝ E) (k : ℕ) (δ ε : ℝ)
    {R H : ℝ} (hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 R))
    (hcert : ∀ z q, Good z q → z ∈ ball (0 : E) 3 ∧
      ∀ σ : ℝ, q / 2 ≤ σ → σ ≤ 1 → ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k δ z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ)
    (hH : 1 ≤ H) (hHR : H * R ≤ 1)
    (hball : ball (0 : E) 4 ⊆ Ω) {x : E} {r : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hcr : witnessRadiusEnvelope (1 / 2) R
      Good (P₀ : Set E) x ≤ r) :
    let c := witnessRadiusEnvelope (1 / 2) R
      Good (P₀ : Set E)
    let q := if c x < r then r else min (3 * r / 2) ((r + R) / 2)
    ∃ (z : E) (P : Submodule ℝ E), Good z q ∧
      dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
      Module.finrank ℝ P = k ∧ weakSymmetryEnergy hu P z (H * r) < δ := by
  let c := witnessRadiusEnvelope (1 / 2) R Good (P₀ : Set E)
  let q := if c x < r then r else min (3 * r / 2) ((r + R) / 2)
  change ∃ (z : E) (P : Submodule ℝ E), Good z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
    Module.finrank ℝ P = k ∧ weakSymmetryEnergy hu P z (H * r) < δ
  obtain ⟨_, hqR, hqbound, z, hz, hgood⟩ :=
    exists_witness_of_witnessRadiusEnvelope_le
      (1 / 2) (by norm_num) R Good hmono (P₀ : Set E) hr hrR hcr
  have hdist : dist z x < q / 2 := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, div_mul_eq_mul_div,
      one_mul] using hz
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hHr : H * r < 1 := (mul_lt_mul_of_pos_left hrR hH0).trans_le hHR
  have hsymball : ball z (H * r) ⊆ Ω := by
    apply Set.Subset.trans ?_ hball
    apply ball_subset_ball'
    have hz3 : dist z 0 < 3 := (hcert z q hgood).1
    linarith only [hz3, hHr]
  have hqH : q / 2 ≤ H * r := by
    have hrr : r ≤ H * r := by nlinarith only [hH, hr]
    linarith only [hqbound, hr, hrr]
  obtain ⟨P, hP, hscore⟩ := ((hcert z q hgood).2 (H * r) hqH hHr.le hsymball).1.2.2
  exact ⟨z, P, hgood, hdist, hqbound, hP, hscore⟩

private theorem annular_envelope_cutoff_bounds
    (Good : E → ℝ → Prop) (P₀ : Submodule ℝ E)
    {R : ℝ} (hR : R < 4) {x : E} (hx : x ∈ ball (0 : E) 2) :
    witnessRadiusEnvelope (1 / 2) R
      Good (P₀ : Set E) x ∈ Ico 0 4 := by
  refine ⟨witnessRadiusEnvelope_nonneg _ _ _ _ _, ?_⟩
  apply lt_of_le_of_lt (witnessRadiusEnvelope_le_fallback _ _ _ _ _) ?_
  apply max_lt hR
  have hd : infDist x (P₀ : Set E) ≤ dist x 0 := infDist_le_dist_of_mem P₀.zero_mem
  have hx' : dist x 0 < 2 := hx
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, one_div, inv_inv]
  linarith only [hd, hx']

private theorem annular_envelope_fallback_offset
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (Good : E → ℝ → Prop)
    (P₀ : Submodule ℝ E) {k : ℕ} (hP₀ : Module.finrank ℝ P₀ = k)
    {δ ε R r : ℝ} (hcert : ∀ z q, Good z q → z ∈ ball (0 : E) 3 ∧
      ∀ σ : ℝ, q / 2 ≤ σ → σ ≤ 1 → ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k δ z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ) {x : E}
    (hR : 0 < R) (hR2 : R ≤ 2) (hRr : R ≤ r)
    (hball : ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P₀ 0 4 < δ)
    (hbudget : 1024 * (4 : ℝ) ^ d * δ ≤ ε * R ^ 2)
    (hcr : witnessRadiusEnvelope (1 / 2) R
      Good (P₀ : Set E) x ≤ r) :
    infDist x (P₀ : Set E) ≤ 3 * r / 4 := by
  have hloc (z : E) (q : ℝ) (_hq : 0 < q) (hqR : q ≤ R)
      (hgood : Good z q) :
      infDist z (P₀ : Set E) ≤ R / 4 :=
    infDist_global_plane_le_quarter_cap_of_quantitative_symmetry hu P₀ hP₀
      (hcert z q hgood).1 hball hglobal
      ((hcert z q hgood).2 1 (by linarith only [hqR, hR2]) le_rfl
        (by apply Set.Subset.trans ?_ hball
            apply ball_subset_ball'
            have hz : dist z 0 < 3 := (hcert z q hgood).1
            linarith only [hz])) hR hR2 hbudget
  have hd := infDist_le_mul_witnessRadiusEnvelope_add (1 / 2) (by norm_num)
    R Good (P₀ : Set E)
    (by positivity : 0 ≤ R / 4) hloc x
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hd
  linarith only [hd, hcr, hRr]

/- The choice is produced from the actual good-radius predicate. The final
constructor can consume these ordinary source certificates; no coherence or
Reifenberg-family conclusion is built into the selected data. -/
private theorem exists_annular_plane_choice
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω}
    (Good : E → ℝ → Prop) (P₀ : Submodule ℝ E) (k : ℕ) (δ ε : ℝ)
    {R H : ℝ} (hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 R))
    (hcert : ∀ z q, Good z q → z ∈ ball (0 : E) 3 ∧
      ∀ σ : ℝ, q / 2 ≤ σ → σ ≤ 1 → ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k δ z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ)
    (hH : 1 ≤ H) (hHR : H * R ≤ 1)
    (hball : ball (0 : E) 4 ⊆ Ω) :
    let c := witnessRadiusEnvelope (1 / 2) R
      Good (P₀ : Set E)
    let q := fun x r => if c x < r then r else min (3 * r / 2) ((r + R) / 2)
    ∃ L : E → ℝ → AffineSubspace ℝ E,
      (∀ x r, R ≤ r → L x r = P₀.toAffineSubspace) ∧
      ∀ x r, 0 < r → r < R → c x ≤ r →
        ∃ (z : E) (P : Submodule ℝ E), Good z (q x r) ∧
          dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧ weakSymmetryEnergy hu P z (H * r) < δ ∧
          L x r = AffineSubspace.mk' z P := by
  classical
  let c := witnessRadiusEnvelope (1 / 2) R
    Good (P₀ : Set E)
  let q := fun x r => if c x < r then r else min (3 * r / 2) ((r + R) / 2)
  have hex (x : E) (r : ℝ) : ∃ L : AffineSubspace ℝ E,
      (R ≤ r → L = P₀.toAffineSubspace) ∧
      (0 < r → r < R → c x ≤ r →
        ∃ (z : E) (P : Submodule ℝ E), Good z (q x r) ∧
          dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧ weakSymmetryEnergy hu P z (H * r) < δ ∧
          L = AffineSubspace.mk' z P) := by
    by_cases hf : 0 < r ∧ r < R ∧ c x ≤ r
    · obtain ⟨z, P, hg, hz, hq, hP, hs⟩ := exists_annular_fine_plane
        Good P₀ k δ ε hmono hcert hH hHR hball hf.1 hf.2.1 hf.2.2
      refine ⟨AffineSubspace.mk' z P, ?_, ?_⟩
      · intro hRr
        exact False.elim (hf.2.1.not_ge hRr)
      · intro _ _ _
        exact ⟨z, P, hg, hz, hq, hP, hs, rfl⟩
    · refine ⟨P₀.toAffineSubspace, fun _ => rfl, ?_⟩
      intro hr hrR hcr
      exact False.elim (hf ⟨hr, hrR, hcr⟩)
  choose L hL using hex
  exact ⟨L, fun x r => (hL x r).1, fun x r => (hL x r).2⟩

/- Incidence and dimension come from the same chosen plane. The physical
center/radius upper bounds are not needed for these two conclusions; B2 and
upper4 enter cutoff bounds and the later normalized family interface. -/
private theorem annular_plane_choice_rank_and_anchor
    (hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω)
    (Good : E → ℝ → Prop)
    (P₀ : Submodule ℝ E) {k : ℕ} (hP₀ : Module.finrank ℝ P₀ = k)
    {δ ε R H : ℝ} (hcert : ∀ z q, Good z q → z ∈ ball (0 : E) 3 ∧
      ∀ σ : ℝ, q / 2 ≤ σ → σ ≤ 1 → ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k δ z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ)
    (hR : 0 < R) (hR2 : R ≤ 2)
    (hball : ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P₀ 0 4 < δ)
    (hbudget : 1024 * (4 : ℝ) ^ d * δ ≤ ε * R ^ 2)
    (L : E → ℝ → AffineSubspace ℝ E)
    (hfallback : ∀ x r, R ≤ r → L x r = P₀.toAffineSubspace)
    (hfine : ∀ x r, 0 < r → r < R →
      witnessRadiusEnvelope (1 / 2) R
        Good (P₀ : Set E) x ≤ r →
      ∃ (z : E) (P : Submodule ℝ E) (q : ℝ), Good z q ∧
        dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧ Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hu P z (H * r) < δ ∧ L x r = AffineSubspace.mk' z P)
    {x : E} {r : ℝ} (hr : 0 < r)
    (hcr : witnessRadiusEnvelope (1 / 2) R
      Good (P₀ : Set E) x ≤ r) :
    Module.finrank ℝ (L x r).direction = k ∧
      ∃ a ∈ L x r, dist a x ≤ 3 * r / 4 := by
  by_cases hRr : R ≤ r
  · rw [hfallback x r hRr]
    refine ⟨?_, ?_⟩
    · rw [Submodule.toAffineSubspace_direction]
      exact hP₀
    have hd := annular_envelope_fallback_offset hu Good P₀ hP₀ hcert hR hR2 hRr
      hball hglobal hbudget hcr
    obtain ⟨a, ha, hdist⟩ := P₀.closed_of_finiteDimensional.exists_infDist_eq_dist
      ⟨0, P₀.zero_mem⟩ x
    refine ⟨a, ha, ?_⟩
    rw [dist_comm, ← hdist]
    exact hd
  · obtain ⟨z, P, q, _hg, hz, hq, hP, _hs, he⟩ :=
      hfine x r hr (lt_of_not_ge hRr) hcr
    rw [he]
    refine ⟨?_, z, AffineSubspace.self_mem_mk' z P, ?_⟩
    · rw [AffineSubspace.direction_mk']
      exact hP
    · linarith only [hz, hq]

/-- The actual annular good-radius envelope and selected physical planes give
a unit-domain Reifenberg family after dilating the geometry by one half.
The same chosen physical planes retain the fallback and strict/buffered fine
query certificates. Only the original physical B4 symmetry score is used.

This theorem does not prove annular maximality, cover estimates or the false
fallback lower bound by the outer energy supremum. -/
private theorem exists_annular_reifenberg_subspace_family_of_certificates
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω}
    (Good : E → ℝ → Prop)
    (P₀ : Submodule ℝ E) {k : ℕ} (hP₀ : Module.finrank ℝ P₀ = k)
    {δ ε : ℝ}
    (hmono : ∀ z, MonotoneOn (Good z) (Ioc 0 (1 / (10 : ℝ) ^ 16)))
    (hcert : ∀ z q, Good z q → z ∈ ball (0 : E) 3 ∧
      ∀ σ : ℝ, q / 2 ≤ σ → σ ≤ 1 → ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k δ z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ)
    (hball : ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P₀ 0 4 < δ)
    (hlocalize : 1024 * (4 : ℝ) ^ d * δ ≤ ε * (1 / (10 : ℝ) ^ 16) ^ 2)
    (hcompare : (20000 : ℝ) ^ 2 * (8 * (10 : ℝ) ^ 13) ^ d * δ ≤ ε) :
    let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      Good (P₀ : Set E)
    let Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
      Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * δ / ε))
    let q := fun x r => if c x < r then r else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
    ∃ L : E → ℝ → AffineSubspace ℝ E,
      IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : E) (1 / 2))) ∧
      (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
      ∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x ≤ r →
        ∃ (z : E) (P : Submodule ℝ E), Good z (q x r) ∧
          dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          weakSymmetryEnergy hu P z ((10 : ℝ) ^ 16 * r) < δ ∧
          L x r = AffineSubspace.mk' z P := by
  let A : ℝ := (10 : ℝ) ^ 13
  let H : ℝ := (10 : ℝ) ^ 16
  let R : ℝ := 1 / H
  let c := witnessRadiusEnvelope (1 / 2) R
    Good (P₀ : Set E)
  let t := Real.sqrt ((8 * A) ^ d * δ / ε)
  let Δ := Real.toNNReal (40000 * A * t)
  have hA : 3 ≤ A := by norm_num [A]
  have hH : 2 * A + 3 ≤ H := by norm_num [A, H]
  have hHA : H ≤ 1000 * A := by norm_num [A, H]
  have hR : 0 < R := by norm_num [R, H]
  have hR1 : R ≤ 1 := by norm_num [R, H]
  have hH1 : 1 ≤ H := by norm_num [H]
  have hHR : H * R = 1 := by norm_num [R, H]
  obtain ⟨L, hfallback, hfine⟩ := exists_annular_plane_choice Good
    P₀ k δ ε hmono hcert hH1 hHR.le hball
  refine ⟨L, ?_, hfallback, hfine⟩
  have hfine' (x : E) (r : ℝ) (hr : 0 < r) (hrR : r < R) (hcr : c x ≤ r) :
      ∃ (z : E) (P : Submodule ℝ E) (q : ℝ), Good z q ∧
        dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧ Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hu P z (H * r) < δ ∧ L x r = AffineSubspace.mk' z P := by
    obtain ⟨z, P, hg, hz, hq, hP, hs, he⟩ := hfine x r hr hrR hcr
    exact ⟨z, P, _, hg, hz, hq, hP, hs, he⟩
  have hgeom (x : E) (r : ℝ) (hr : 0 < r) (hcr : c x ≤ r) :
      Module.finrank ℝ (L x r).direction = k ∧
        ∃ a ∈ L x r, dist a x ≤ 3 * r / 4 :=
    annular_plane_choice_rank_and_anchor hu Good P₀ hP₀ hcert hR
      (by linarith only [hR1]) hball hglobal hlocalize L hfallback hfine' hr hcr
  have hLip : LipschitzWith 2 c := by
    simpa only [c, one_div, inv_inv] using
      lipschitzWith_witnessRadiusEnvelope (1 / 2) R
        Good (P₀ : Set E)
  change IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
    (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
      (AffineMap.homothety (0 : E) (1 / 2)))
  refine isReifenbergSubspaceFamily_half_of_physical_bounds c L hLip ?_ ?_ ?_ ?_
  · intro x hx
    exact annular_envelope_cutoff_bounds Good P₀
      (by linarith only [hR1]) hx
  · intro x _hx r hr hcr _hr4
    exact (hgeom x r hr hcr).1
  · intro x _hx r hr hcr _hr4
    obtain ⟨a, ha, hax⟩ := (hgeom x r hr hcr).2
    exact ⟨a, ha, by change dist a x < r; linarith only [hax, hr]⟩
  · intro x _hx r hr hcr y₁ hy₁ y₂ hy₂ s₁ s₂ hs₁ hs₁' hs₂ hs₂'
    obtain ⟨a₀, ha₀, ha₀x⟩ := (hgeom x r hr hcr).2
    have hpair (y : E) (s : ℝ)
        (hxy : dist y x < A * r) (hcs : c y < s)
        (hrs : r / A < s) (hsr : s < A * r) :
        hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
          ((L y s : Set E) ∩ ball x (A * r)) ≤
          ENNReal.ofReal (20000 * t * (A * r)) := by
      have hs : 0 < s := (div_pos hr (by norm_num [A])).trans hrs
      exact annular_plane_choice_base_partner hu Good P₀ hP₀ hcert hA hH hHA hHR
        hball hglobal hcompare c L hfallback hfine' hr hs hcr hcs.le
        hxy hrs hsr ha₀ ha₀x
    have h₁ := hpair y₁ s₁ (mem_ball.mp hy₁.1)
      (max_lt_iff.mp hs₁).1 (max_lt_iff.mp hs₁).2 (lt_min_iff.mp hs₁').1
    have h₂ := hpair y₂ s₂ (mem_ball.mp hy₂.1)
      (max_lt_iff.mp hs₂).1 (max_lt_iff.mp hs₂).2 (lt_min_iff.mp hs₂').1
    have hnonneg : 0 ≤ 20000 * t * (A * r) := by
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_nonneg (by norm_num [A]) hr.le)
    calc
      hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball x (A * r))
          ((L y₂ s₂ : Set E) ∩ ball x (A * r)) ≤
          hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball x (A * r))
            ((L x r : Set E) ∩ ball x (A * r)) +
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y₂ s₂ : Set E) ∩ ball x (A * r)) := hausdorffEDist_triangle
      _ ≤ ENNReal.ofReal (20000 * t * (A * r)) +
          ENNReal.ofReal (20000 * t * (A * r)) := by
        rw [hausdorffEDist_comm (s := (L y₁ s₁ : Set E) ∩ ball x (A * r))]
        exact add_le_add h₁ h₂
      _ = ENNReal.ofReal ((Δ : ℝ) * r) := by
        rw [← ENNReal.ofReal_add hnonneg hnonneg]
        have hΔ : (Δ : ℝ) = 40000 * A * t :=
          Real.coe_toNNReal _ (mul_nonneg (by norm_num [A]) (Real.sqrt_nonneg _))
        rw [hΔ]
        congr 1
        ring

/-- The existing all-source public endpoint, with its exact previous type.
Its geometry proof is shared with the bounded-interior construction. -/
theorem exists_annular_reifenberg_subspace_family
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (P₀ : Submodule ℝ E) {k : ℕ} (hP₀ : Module.finrank ℝ P₀ = k)
    {δ ε Λ : ℝ} (hball : ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P₀ 0 4 < δ)
    (hlocalize : 1024 * (4 : ℝ) ^ d * δ ≤ ε * (1 / (10 : ℝ) ^ 16) ^ 2)
    (hcompare : (20000 : ℝ) ^ 2 * (8 * (10 : ℝ) ^ 13) ^ d * δ ≤ ε) :
    let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (annularGoodRadius hu (ball (0 : E) 3) k δ ε Λ) (P₀ : Set E)
    let Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
      Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * δ / ε))
    let q := fun x r => if c x < r then r else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
    ∃ L : E → ℝ → AffineSubspace ℝ E,
      IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : E) (1 / 2))) ∧
      (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
      ∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x ≤ r →
        ∃ (z : E) (P : Submodule ℝ E), annularGoodRadius hu (ball (0 : E) 3) k δ ε Λ z (q x r) ∧
          dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          weakSymmetryEnergy hu P z ((10 : ℝ) ^ 16 * r) < δ ∧
          L x r = AffineSubspace.mk' z P := by
  have hD (z : E) (hz : z ∈ ball (0 : E) 3) :
      ball z (1 / (10 : ℝ) ^ 16) ⊆ Ω := by
    apply Set.Subset.trans ?_ hball
    apply ball_subset_ball'
    have hz' : dist z 0 < 3 := hz
    linarith only [hz', show (1 / (10 : ℝ) ^ 16) < 1 by norm_num]
  exact exists_annular_reifenberg_subspace_family_of_certificates
    (annularGoodRadius hu (ball (0 : E) 3) k δ ε Λ) P₀ hP₀
    (h.monotoneOn_annularGoodRadius hΩ hΩb hD k δ ε Λ)
    (fun z q hg => ⟨hg.1, fun σ hσ _hupper hσΩ => hg.2.1 σ hσ hσΩ⟩)
    hball hglobal hlocalize hcompare

/-- A NEW actual family whose certified symmetry window ends at radius1.
All geometric budgets, the same chosen plane at each query, the strict/buffered
selection and the single common clipping ball are retained. This does not
identify the new envelope or limit with the older all-source construction. -/
theorem exists_windowed_annular_reifenberg_subspace_family
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (P₀ : Submodule ℝ E) {k : ℕ} (hP₀ : Module.finrank ℝ P₀ = k)
    {δ ε Λ : ℝ} (hball : ball (0 : E) 4 ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P₀ 0 4 < δ)
    (hlocalize : 1024 * (4 : ℝ) ^ d * δ ≤ ε * (1 / (10 : ℝ) ^ 16) ^ 2)
    (hcompare : (20000 : ℝ) ^ 2 * (8 * (10 : ℝ) ^ 13) ^ d * δ ≤ ε) :
    let c := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
      (windowedAnnularGoodRadius hu (ball (0 : E) 3) 1 k δ ε Λ) (P₀ : Set E)
    let Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
      Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * δ / ε))
    let q := fun x r => if c x < r then r else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
    ∃ L : E → ℝ → AffineSubspace ℝ E,
      IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : E) (1 / 2))) ∧
      (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
      ∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → c x ≤ r →
        ∃ (z : E) (P : Submodule ℝ E),
          windowedAnnularGoodRadius hu (ball (0 : E) 3) 1 k δ ε Λ z (q x r) ∧
          dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          weakSymmetryEnergy hu P z ((10 : ℝ) ^ 16 * r) < δ ∧
          L x r = AffineSubspace.mk' z P := by
  have hD (z : E) (hz : z ∈ ball (0 : E) 3) :
      ball z (1 / (10 : ℝ) ^ 16) ⊆ Ω := by
    apply Set.Subset.trans ?_ hball
    apply ball_subset_ball'
    have hz' : dist z 0 < 3 := hz
    linarith only [hz', show (1 / (10 : ℝ) ^ 16) < 1 by norm_num]
  exact exists_annular_reifenberg_subspace_family_of_certificates
    (windowedAnnularGoodRadius hu (ball (0 : E) 3) 1 k δ ε Λ) P₀ hP₀
    (h.monotoneOn_windowedAnnularGoodRadius hΩ hΩb hD 1 k δ ε Λ)
    (fun z q hg => ⟨hg.1, hg.2.1⟩) hball hglobal hlocalize hcompare


/- A single actual Gram selection at each original strict/buffered Good query.
The chosen raw symmetry plane used to locate the Good center is discarded;
no assertion identifies it with the Gram plane. The center and q are retained. -/
private theorem exists_windowed_annular_gram_plane_choice
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (P₀ : Submodule ℝ E) {k : ℕ} (hk : k < d)
    {δ ε M : ℝ} (hε : 0 < ε) (hball : ball (0 : E) (11 / 2) ⊆ Ω)
    (hshift : 192 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16) ^ 2 * δ ≤ ε) :
    let H : ℝ := (10 : ℝ) ^ 16
    let R := 1 / H
    let Good := windowedAnnularGoodRadius hu (ball (0 : E) 3) 1 k δ ε M
    let c := witnessRadiusEnvelope (1 / 2) R Good (P₀ : Set E)
    let q := fun x r => if c x < r then r else min (3 * r / 2) ((r + R) / 2)
    ∃ L : E → ℝ → AffineSubspace ℝ E,
      (∀ x r, R ≤ r → L x r = P₀.toAffineSubspace) ∧
      ∀ x r, 0 < r → r < R → c x ≤ r →
      ∃ (z : E) (P : Submodule ℝ E) (w : E),
        Good z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
        Module.finrank ℝ P = k ∧
        (∀ Q : Submodule ℝ E, Module.finrank ℝ Q = k →
          (∫ y in ball z (H * r), weakTangentialEnergyDensity hu P y) ≤
            ∫ y in ball z (H * r), weakTangentialEnergyDensity hu Q y) ∧
        w - z ∈ Pᗮ ∧ weakSymmetryEnergy hu P z (H * r) < 7 * δ ∧
        ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * δ / ε ∧
        w ∈ ball x r ∧
        (∀ y ∈ ball z (H * r / 2),
          (ε * MeasureTheory.volume.real (ball (0 : E) 2) / (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set E) ^ 2 / (H * r / 2) ^ 2) ≤
            ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
              (regularizedDirichletEnergy hu y (4 * (H * r / 2)) -
                regularizedDirichletEnergy hu y (H * r / 2))) ∧
        L x r = AffineSubspace.mk' w P := by
  classical
  let H : ℝ := (10 : ℝ) ^ 16
  let R : ℝ := 1 / H
  let Good := windowedAnnularGoodRadius hu (ball (0 : E) 3) 1 k δ ε M
  let c := witnessRadiusEnvelope (1 / 2) R Good (P₀ : Set E)
  let q := fun x r => if c x < r then r else min (3 * r / 2) ((r + R) / 2)
  have hball4 : ball (0 : E) 4 ⊆ Ω :=
    (ball_subset_ball (by norm_num : (4 : ℝ) ≤ 11 / 2)).trans hball
  have hD (z : E) (hz : z ∈ ball (0 : E) 3) : ball z R ⊆ Ω := by
    apply (ball_subset_ball' (y := (0 : E)) ?_).trans hball4
    have hz3 : dist z 0 < 3 := hz
    have hR1 : R ≤ 1 := by norm_num [R, H]
    linarith only [hz3, hR1]
  have hmono := h.monotoneOn_windowedAnnularGoodRadius hΩ hΩb hD 1 k δ ε M
  have hcert (z : E) (q : ℝ) (hg : Good z q) : z ∈ ball (0 : E) 3 ∧
      ∀ σ : ℝ, q / 2 ≤ σ → σ ≤ 1 → ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k δ z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ := ⟨hg.1, hg.2.1⟩
  have hex (x : E) (r : ℝ) : ∃ A : AffineSubspace ℝ E,
      (R ≤ r → A = P₀.toAffineSubspace) ∧
      (0 < r → r < R → c x ≤ r →
      ∃ (z : E) (P : Submodule ℝ E) (w : E),
        Good z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
        Module.finrank ℝ P = k ∧
        (∀ Q : Submodule ℝ E, Module.finrank ℝ Q = k →
          (∫ y in ball z (H * r), weakTangentialEnergyDensity hu P y) ≤
            ∫ y in ball z (H * r), weakTangentialEnergyDensity hu Q y) ∧
        w - z ∈ Pᗮ ∧ weakSymmetryEnergy hu P z (H * r) < 7 * δ ∧
        ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * δ / ε ∧
        w ∈ ball x r ∧
        (∀ y ∈ ball z (H * r / 2),
          (ε * MeasureTheory.volume.real (ball (0 : E) 2) / (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set E) ^ 2 / (H * r / 2) ^ 2) ≤
            ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
              (regularizedDirichletEnergy hu y (4 * (H * r / 2)) -
                regularizedDirichletEnergy hu y (H * r / 2))) ∧
        A = AffineSubspace.mk' w P) := by
    by_cases hf : 0 < r ∧ r < R ∧ c x ≤ r
    · obtain ⟨z, _Praw, hg, hz, hq, _hPraw, _hscoreRaw⟩ :=
        exists_annular_fine_plane Good P₀ k δ ε (H := H) hmono hcert
          (by norm_num [H]) (by norm_num [H, R]) hball4 hf.1 hf.2.1 hf.2.2
      have hzx : dist z x < 3 * r / 4 := by linarith only [hz, hq]
      have hHr : H * r < 1 := by
        have hh := mul_lt_mul_of_pos_left hf.2.1 (by norm_num [H] : 0 < H)
        simpa only [R, mul_one_div_cancel (by norm_num [H] : H ≠ 0)] using hh
      have hsource : ball z (5 * (H * r / 2)) ⊆ Ω := by
        apply (ball_subset_ball' (y := (0 : E)) ?_).trans hball
        have hz3 : dist z 0 < 3 := hg.1
        linarith only [hz3, hHr]
      obtain ⟨P, w, hP, hmin, hnormal, hscore, hanchor, _hquarter, hw, hfit⟩ :=
        h.exists_same_ball_gram_plane_with_displacement_of_windowed_good hΩ hΩb
          hk hε hf.1 (by norm_num [H]) hg hq hzx hHr.le hsource hshift
      refine ⟨AffineSubspace.mk' w P, ?_, ?_⟩
      · intro hRr
        exact False.elim (hf.2.1.not_ge hRr)
      · intro _ _ _
        exact ⟨z, P, w, hg, hz, hq, hP, hmin, hnormal, hscore, hanchor, hw, hfit, rfl⟩
    · refine ⟨P₀.toAffineSubspace, fun _ => rfl, ?_⟩
      intro hr hrR hcr
      exact False.elim (hf ⟨hr, hrR, hcr⟩)
  choose L hL using hex
  exact ⟨L, fun x r => (hL x r).1, fun x r => (hL x r).2⟩

/-- The actual bounded-window envelope also admits a Gram-valued family.
The scalar budgets are stronger because the SAME selected normal anchors are
retained. Good radii and their original score centers are unchanged. The
source B_(11/2) supplies the extra pointwise-drop margin for the fine Gram
selection. No old/new parametrization or carrier identity is asserted. -/
theorem exists_windowed_annular_gram_reifenberg_subspace_family
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (P₀ : Submodule ℝ E) {k : ℕ} (hk : k < d) (hP₀ : Module.finrank ℝ P₀ = k)
    {δ ε M : ℝ} (hball : ball (0 : E) (11 / 2) ⊆ Ω)
    (hglobal : weakSymmetryEnergy hu P₀ 0 4 < δ)
    (hlocalize : 1024 * (4 : ℝ) ^ d * δ ≤ ε * (1 / (10 : ℝ) ^ 16) ^ 2)
    (hcompare : (40000 : ℝ) ^ 2 * (8 * (10 : ℝ) ^ 13) ^ d * (7 * δ) ≤ ε)
    (hshift : 3072 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16) ^ 2 * δ ≤ ε) :
    let A : ℝ := (10 : ℝ) ^ 13
    let H : ℝ := (10 : ℝ) ^ 16
    let R := 1 / H
    let Good := windowedAnnularGoodRadius hu (ball (0 : E) 3) 1 k δ ε M
    let c := witnessRadiusEnvelope (1 / 2) R Good (P₀ : Set E)
    let t := Real.sqrt ((8 * A) ^ d * (7 * δ) / ε)
    let χ := Real.sqrt (12 * ((k : ℝ) + 1) * δ / ε)
    let Δ := Real.toNNReal (A * (40000 * t + 16 * H * χ))
    let q := fun x r => if c x < r then r else min (3 * r / 2) ((r + R) / 2)
    ∃ L : E → ℝ → AffineSubspace ℝ E,
      IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : E) (1 / 2))) ∧
      (∀ x r, R ≤ r → L x r = P₀.toAffineSubspace) ∧
      ∀ x r, 0 < r → r < R → c x ≤ r →
      ∃ (z : E) (P : Submodule ℝ E) (w : E),
        Good z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
        Module.finrank ℝ P = k ∧
        (∀ Q : Submodule ℝ E, Module.finrank ℝ Q = k →
          (∫ y in ball z (H * r), weakTangentialEnergyDensity hu P y) ≤
            ∫ y in ball z (H * r), weakTangentialEnergyDensity hu Q y) ∧
        w - z ∈ Pᗮ ∧ weakSymmetryEnergy hu P z (H * r) < 7 * δ ∧
        ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * δ / ε ∧
        w ∈ ball x r ∧
        (∀ y ∈ ball z (H * r / 2),
          (ε * MeasureTheory.volume.real (ball (0 : E) 2) / (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set E) ^ 2 / (H * r / 2) ^ 2) ≤
            ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
              (regularizedDirichletEnergy hu y (4 * (H * r / 2)) -
                regularizedDirichletEnergy hu y (H * r / 2))) ∧
        L x r = AffineSubspace.mk' w P := by
  classical
  let A : ℝ := (10 : ℝ) ^ 13
  let H : ℝ := (10 : ℝ) ^ 16
  let R : ℝ := 1 / H
  let Good := windowedAnnularGoodRadius hu (ball (0 : E) 3) 1 k δ ε M
  let c := witnessRadiusEnvelope (1 / 2) R Good (P₀ : Set E)
  let t := Real.sqrt ((8 * A) ^ d * (7 * δ) / ε)
  let χ := Real.sqrt (12 * ((k : ℝ) + 1) * δ / ε)
  let Δ := Real.toNNReal (A * (40000 * t + 16 * H * χ))
  have hδ : 0 < δ := (weakSymmetryEnergy_nonneg hu P₀ 0 4).trans_lt hglobal
  have hK : 0 < (8 * A) ^ d := by positivity
  have hε : 0 < ε := (by positivity :
    0 < (40000 : ℝ) ^ 2 * (8 * A) ^ d * (7 * δ)).trans_le hcompare
  have hA : 3 ≤ A := by norm_num [A]
  have hA4 : 4 ≤ A := by norm_num [A]
  have hH : 2 * A + 3 ≤ H := by norm_num [A, H]
  have hHA : H ≤ 1000 * A := by norm_num [A, H]
  have hR : 0 < R := by norm_num [R, H]
  have hR1 : R ≤ 1 := by norm_num [R, H]
  have hHR : H * R = 1 := by norm_num [R, H]
  change (40000 : ℝ) ^ 2 * (8 * A) ^ d * (7 * δ) ≤ ε at hcompare
  change 3072 * ((k : ℝ) + 1) * H ^ 2 * δ ≤ ε at hshift
  have hχ : 0 ≤ χ := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hχsq : χ ^ 2 = 12 * ((k : ℝ) + 1) * δ / ε := Real.sq_sqrt (by positivity)
  have htiny : t ≤ 1 / 40000 := by
    apply (sq_le_sq₀ ht (by norm_num : (0 : ℝ) ≤ 1 / 40000)).mp
    rw [show t ^ 2 = (8 * A) ^ d * (7 * δ) / ε from Real.sq_sqrt (by positivity)]
    apply (div_le_iff₀ hε).mpr
    convert mul_le_mul_of_nonneg_left hcompare (sq_nonneg (1 / (40000 : ℝ))) using 1
    ring
  have hshiftTiny : 2 * H * χ ≤ 1 / 8 := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ 2 * H * χ)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mp
    have hid : ε * (2 * H * χ) ^ 2 =
        48 * ((k : ℝ) + 1) * H ^ 2 * δ := by
      rw [mul_pow, mul_pow, hχsq]
      field_simp [ne_of_gt hε]
      ring
    apply (mul_le_mul_iff_right₀ hε).mp
    rw [hid]
    nlinarith only [hshift]
  have hmargin : 5000 * t + 2 * H * χ ≤ 1 / 4 := by
    linarith only [htiny, hshiftTiny]
  have hcompare' : (20000 : ℝ) ^ 2 * (8 * A) ^ d * (7 * δ) ≤ ε := by
    have hh : 0 ≤ (8 * A) ^ d * (7 * δ) := by positivity
    nlinarith only [hcompare, hh]
  have hshift' : 192 * ((k : ℝ) + 1) * H ^ 2 * δ ≤ ε := by
    have hh : 0 ≤ ((k : ℝ) + 1) * H ^ 2 * δ := by positivity
    nlinarith only [hshift, hh]
  have hball4 : ball (0 : E) 4 ⊆ Ω :=
    (ball_subset_ball (by norm_num : (4 : ℝ) ≤ 11 / 2)).trans hball
  have hcert (z : E) (q : ℝ) (hg : Good z q) : z ∈ ball (0 : E) 3 ∧
      ∀ σ : ℝ, q / 2 ≤ σ → σ ≤ 1 → ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k δ z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ := ⟨hg.1, hg.2.1⟩
  have hcert7 (z : E) (q : ℝ) (hg : Good z q) : z ∈ ball (0 : E) 3 ∧
      ∀ σ : ℝ, q / 2 ≤ σ → σ ≤ 1 → ball z σ ⊆ Ω →
        IsQuantitativelySymmetric hu k (7 * δ) z σ ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) ε z σ := by
    refine ⟨hg.1, ?_⟩
    intro σ hq hσ hσΩ
    obtain ⟨hsym, hn⟩ := (hcert z q hg).2 σ hq hσ hσΩ
    rcases hsym with ⟨hpos, hsource, Q, hQ, hscore⟩
    exact ⟨⟨hpos, hsource, Q, hQ, hscore.trans_le (by linarith only [hδ])⟩, hn⟩
  obtain ⟨L, hfallback, hfine⟩ := exists_windowed_annular_gram_plane_choice
    h hΩ hΩb P₀ hk (M := M) hε hball hshift'
  refine ⟨L, ?_, hfallback, hfine⟩
  have hfine' (x : E) (r : ℝ) (hr : 0 < r) (hrR : r < R) (hcr : c x ≤ r) :
      ∃ (z : E) (P : Submodule ℝ E) (q : ℝ) (v : E), Good z q ∧
        dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧ Module.finrank ℝ P = k ∧
        weakSymmetryEnergy hu P z (H * r) < 7 * δ ∧
        ‖Pᗮ.starProjection v‖ ≤ H * r * χ ∧ L x r = AffineSubspace.mk' (z + v) P := by
    obtain ⟨z, P, w, hg, hz, hq, hP, _hmin, hn, hs, hanchor, _hw, _hfit, he⟩ :=
      hfine x r hr hrR hcr
    refine ⟨z, P, _, w - z, hg, hz, hq, hP, hs, ?_, ?_⟩
    · rw [Submodule.starProjection_eq_self_iff.mpr hn]
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ H * r * χ)).mp
      calc
        ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * δ / ε := hanchor
        _ = (H * r * χ) ^ 2 := by simp only [mul_pow, hχsq]; ring
    · have hzw : z + (w - z) = w := by abel
      rw [hzw]
      exact he
  have hgeom (x : E) (r : ℝ) (hr : 0 < r) (hcr : c x ≤ r) :
      Module.finrank ℝ (L x r).direction = k ∧
        ∃ a ∈ L x r, dist a x < r := by
    by_cases hRr : R ≤ r
    · rw [hfallback x r hRr]
      refine ⟨?_, ?_⟩
      · rw [Submodule.toAffineSubspace_direction]
        exact hP₀
      have hd := annular_envelope_fallback_offset hu Good P₀ hP₀ hcert hR
        (by linarith only [hR1]) hRr hball4 hglobal hlocalize hcr
      obtain ⟨a, ha, hdist⟩ := P₀.closed_of_finiteDimensional.exists_infDist_eq_dist
        ⟨0, P₀.zero_mem⟩ x
      refine ⟨a, ha, ?_⟩
      rw [dist_comm, ← hdist]
      linarith only [hd, hr]
    · obtain ⟨z, P, w, _hg, _hz, _hq, hP, _hmin, _hn, _hs, _ha, hw, _hfit, he⟩ :=
        hfine x r hr (lt_of_not_ge hRr) hcr
      rw [he]
      exact ⟨by rw [AffineSubspace.direction_mk']; exact hP,
        w, AffineSubspace.self_mem_mk' w P, hw⟩
  have hLip : LipschitzWith 2 c := by
    simpa only [c, one_div, inv_inv] using
      lipschitzWith_witnessRadiusEnvelope (1 / 2) R Good (P₀ : Set E)
  change IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
    (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
      (AffineMap.homothety (0 : E) (1 / 2)))
  refine isReifenbergSubspaceFamily_half_of_physical_bounds c L hLip ?_ ?_ ?_ ?_
  · intro x hx
    exact annular_envelope_cutoff_bounds Good P₀ (by linarith only [hR1]) hx
  · intro x _hx r hr hcr _hr4
    exact (hgeom x r hr hcr).1
  · intro x _hx r hr hcr _hr4
    obtain ⟨a, ha, hax⟩ := (hgeom x r hr hcr).2
    exact ⟨a, ha, hax⟩
  · intro x _hx r hr hcr y₁ hy₁ y₂ hy₂ s₁ s₂ hs₁ hs₁' hs₂ hs₂'
    obtain ⟨a₀, ha₀, ha₀x⟩ := (hgeom x r hr hcr).2
    have hanchor : dist a₀ x ≤ (A * r) / 4 := by
      have hh := mul_le_mul_of_nonneg_right hA4 hr.le
      linarith only [ha₀x, hh]
    have hglobal7 : weakSymmetryEnergy hu P₀ 0 4 < 7 * δ :=
      hglobal.trans_le (by linarith only [hδ])
    have hpair (y : E) (s : ℝ)
        (hxy : dist y x < A * r) (hcs : c y < s)
        (hrs : r / A < s) (hsr : s < A * r) :
        hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
          ((L y s : Set E) ∩ ball x (A * r)) ≤
          ENNReal.ofReal ((20000 * t + 8 * H * χ) * (A * r)) := by
      have hs : 0 < s := (div_pos hr (by norm_num [A])).trans hrs
      exact annular_shifted_plane_choice_base_partner hu Good P₀ hP₀ hcert7 hA hH hHA hHR
        hball4 hglobal7 hcompare' hχ hmargin c L hfallback hfine' hr hs hcr hcs.le
        hxy hrs hsr ha₀ hanchor
    have h₁ := hpair y₁ s₁ (mem_ball.mp hy₁.1)
      (max_lt_iff.mp hs₁).1 (max_lt_iff.mp hs₁).2 (lt_min_iff.mp hs₁').1
    have h₂ := hpair y₂ s₂ (mem_ball.mp hy₂.1)
      (max_lt_iff.mp hs₂).1 (max_lt_iff.mp hs₂).2 (lt_min_iff.mp hs₂').1
    have hnonneg : 0 ≤ (20000 * t + 8 * H * χ) * (A * r) := by positivity
    calc
      hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball x (A * r))
          ((L y₂ s₂ : Set E) ∩ ball x (A * r)) ≤
          hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball x (A * r))
            ((L x r : Set E) ∩ ball x (A * r)) +
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y₂ s₂ : Set E) ∩ ball x (A * r)) := hausdorffEDist_triangle
      _ ≤ ENNReal.ofReal ((20000 * t + 8 * H * χ) * (A * r)) +
          ENNReal.ofReal ((20000 * t + 8 * H * χ) * (A * r)) := by
        rw [hausdorffEDist_comm (s := (L y₁ s₁ : Set E) ∩ ball x (A * r))]
        exact add_le_add h₁ h₂
      _ = ENNReal.ofReal ((Δ : ℝ) * r) := by
        rw [← ENNReal.ofReal_add hnonneg hnonneg]
        have hΔ : (Δ : ℝ) = A * (40000 * t + 16 * H * χ) :=
          Real.coe_toNNReal _ (by positivity)
        rw [hΔ]
        congr 1
        ring

end DeGiorgi
