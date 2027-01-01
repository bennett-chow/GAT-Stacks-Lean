/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularFamily
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import HarmonicMaps.QuantitativeStratification.AnnularLimit
import HarmonicMaps.MeasureTheory.SphericalHausdorff
import HarmonicMaps.Geometry.Reifenberg.CutoffTruncation
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergy
import HarmonicMaps.Geometry.Reifenberg.Coherence
import Mathlib.Analysis.Real.Sqrt
import HarmonicMaps.Geometry.Reifenberg.LimitPlaneComparison

/-!
# Fine Gram coherence on the canonical finite image

The actual retained Gram fits are converted to one common nonnegative energy
kernel on the same restricted spherical Hausdorff measure. The public endpoint
derives its plane comparison from the constructed carrier. No desired fit,
integrated Dini bound or upper-mass conclusion is assumed. Working v91,
Chapter9, `l:annular_decomp:gram_prefix_coherence`.

## Normalized spatial fits
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace DeGiorgi

private theorem gram_half_plane_infDist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : AffineSubspace ℝ E) (z : E) :
    infDist ((2 : ℝ) • z) (P : Set E) =
      2 * infDist z (P.map (AffineMap.homothety (0 : E) (1 / 2)) : Set E) := by
  have hset : (P.map (AffineMap.homothety (0 : E) (1 / 2)) : Set E) =
      (1 / 2 : ℝ) • (P : Set E) := by
    ext w
    change (∃ v ∈ (P : Set E), AffineMap.homothety (0 : E) (1 / 2) v = w) ↔ _
    simp only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero,
      vadd_eq_add, add_zero, Set.mem_smul_set]
  have hh := infDist_smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (P : Set E) ((2 : ℝ) • z)
  rw [← hset] at hh
  norm_num only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hh
  linarith only [hh]

/-- The carrier sampling ball fits inside both retained raw Gram domains.
The query plane centers, not their shifted affine anchors, control these
analytic domains. -/
private theorem gram_sampling_ball_in_two_fit_domains
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y p z₀ z₁ : E} {r s A H : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hA : 10 ≤ A) (hH : 140 * A ≤ H)
    (hsr : s < A * r) (hy : dist y x < A * r) (hp : dist p y < 2 * s)
    (hz₀ : dist z₀ ((2 : ℝ) • x) < 3 * r / 2)
    (hz₁ : dist z₁ ((2 : ℝ) • y) < 3 * s / 2) :
    ∀ w ∈ ball p (64 * s),
      (2 : ℝ) • w ∈ ball z₀ (H * r) ∧
        (2 : ℝ) • w ∈ ball z₁ (H * s) := by
  have htwo (a b : E) : dist ((2 : ℝ) • a) ((2 : ℝ) • b) = 2 * dist a b := by
    rw [dist_smul₀]
    norm_num
  have hHr := mul_le_mul_of_nonneg_right hH hr.le
  have hAr := mul_le_mul_of_nonneg_right hA hr.le
  have hH₀ : 140 ≤ H := by linarith only [hA, hH]
  have hHs := mul_le_mul_of_nonneg_right hH₀ hs.le
  intro w hw
  have hw' : dist w p < 64 * s := hw
  have h₁ := dist_triangle ((2 : ℝ) • w) ((2 : ℝ) • p) z₀
  have h₂ := dist_triangle ((2 : ℝ) • p) ((2 : ℝ) • y) z₀
  have h₃ := dist_triangle ((2 : ℝ) • y) ((2 : ℝ) • x) z₀
  rw [htwo] at h₁ h₂ h₃
  rw [dist_comm ((2 : ℝ) • x) z₀] at h₃
  have h₄ := dist_triangle ((2 : ℝ) • w) ((2 : ℝ) • p) z₁
  have h₅ := dist_triangle ((2 : ℝ) • p) ((2 : ℝ) • y) z₁
  rw [htwo] at h₄ h₅
  rw [dist_comm ((2 : ℝ) • y) z₁] at h₅
  constructor
  · change dist ((2 : ℝ) • w) z₀ < H * r
    nlinarith only [h₁, h₂, h₃, hw', hp, hy, hz₀, hsr, hHr, hAr, hr]
  · change dist ((2 : ℝ) • w) z₁ < H * s
    nlinarith only [h₄, h₅, hw', hp, hz₁, hHs, hs]

private theorem gram_normalized_square_le
    {α C H r t b : ℝ} (hα : 0 < α) (hH : 0 < H) (hr : 0 < r)
    (hfit : α * ((2 * t) ^ 2 / (H * r) ^ 2) ≤ C * b) :
    t ^ 2 ≤ (C * H ^ 2 / (4 * α)) * r ^ 2 * b := by
  have hden : 0 < (H * r) ^ 2 := sq_pos_of_pos (mul_pos hH hr)
  have hh : α * (2 * t) ^ 2 ≤ (C * b) * (H * r) ^ 2 :=
    (div_le_iff₀ hden).mp (by simpa only [mul_div_assoc] using hfit)
  calc
    t ^ 2 ≤ (C * b * (H * r) ^ 2) / (4 * α) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * α)).mpr
      nlinarith only [hh]
    _ = (C * H ^ 2 / (4 * α)) * r ^ 2 * b := by ring

/-- Integrate both actual retained fits on the same sampling ball and measure.
No measurability or finite-mass premise is needed for this extended-integral
inequality. Its coefficient includes the geometric half-dilation exactly. -/
private theorem lintegral_pair_gram_half_planes_le
    {d n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω)
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (P Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (x y p z₀ z₁ : EuclideanSpace ℝ (Fin d)) (r s A b : ℝ) (hb : b ≤ 64)
    (hr : 0 < r) (hs : 0 < s) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hsr : s < A * r) (hy : dist y x < A * r) (hp : dist p y < 2 * s)
    (hz₀ : dist z₀ ((2 : ℝ) • x) < 3 * r / 2)
    (hz₁ : dist z₁ ((2 : ℝ) • y) < 3 * s / 2)
    (hfit₀ : ∀ w ∈ ball z₀ ((10 : ℝ) ^ 16 * r),
      (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
          (24 * ((k : ℝ) + 1))) *
        (infDist w (P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
          ((10 : ℝ) ^ 16 * r) ^ 2) ≤
      ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
        (regularizedDirichletEnergy hu w (4 * ((10 : ℝ) ^ 16 * r)) -
          regularizedDirichletEnergy hu w ((10 : ℝ) ^ 16 * r)))
    (hfit₁ : ∀ w ∈ ball z₁ ((10 : ℝ) ^ 16 * s),
      (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
          (24 * ((k : ℝ) + 1))) *
        (infDist w (Q : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
          ((10 : ℝ) ^ 16 * s) ^ 2) ≤
      ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
        (regularizedDirichletEnergy hu w (4 * ((10 : ℝ) ^ 16 * s)) -
          regularizedDirichletEnergy hu w ((10 : ℝ) ^ 16 * s))) :
    let H : ℝ := (10 : ℝ) ^ 16
    let C : ℝ := (d : ℝ) /
      (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
    let K : ℝ := 6 * ((k : ℝ) + 1) * C * H ^ 2 /
      (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
    let Pn := P.map (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
    let Qn := Q.map (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
    (∫⁻ w in ball p (b * s), ENNReal.ofReal
      (infDist w (Pn : Set (EuclideanSpace ℝ (Fin d))) ^ 2 +
        infDist w (Qn : Set (EuclideanSpace ℝ (Fin d))) ^ 2) ∂μ) ≤
      ENNReal.ofReal K * ∫⁻ w in ball p (b * s), ENNReal.ofReal
        (r ^ 2 * (regularizedDirichletEnergy hu ((2 : ℝ) • w) (4 * (H * r)) -
            regularizedDirichletEnergy hu ((2 : ℝ) • w) (H * r)) +
          s ^ 2 * (regularizedDirichletEnergy hu ((2 : ℝ) • w) (4 * (H * s)) -
            regularizedDirichletEnergy hu ((2 : ℝ) • w) (H * s))) ∂μ := by
  dsimp only
  let H : ℝ := (10 : ℝ) ^ 16
  let C : ℝ := (d : ℝ) /
    (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
  let V := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2)
  let α := ε * V / (24 * ((k : ℝ) + 1))
  let K := 6 * ((k : ℝ) + 1) * C * H ^ 2 / (ε * V)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 2)).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (x := 0) (r := 2)).ne
  have hα : 0 < α := by dsimp only [α]; positivity
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hC : 0 ≤ C := by
    dsimp only [C]
    have hden : 0 < (3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ)) :=
      sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 3)
        (by norm_num : (3 : ℝ) < 4) (neg_neg_of_pos hd'))
    positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hcoef : C * H ^ 2 / (4 * α) = K := by
    dsimp only [α, K]
    field_simp [hε.ne', hV.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
    ring
  have hdomains := gram_sampling_ball_in_two_fit_domains hr hs hA
    (by dsimp only [H]; nlinarith only [hAmax] : 140 * A ≤ H)
    hsr hy hp hz₀ hz₁
  have hpoint : ∀ w ∈ ball p (b * s),
      infDist w (P.map (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d))
        (1 / 2)) : Set (EuclideanSpace ℝ (Fin d))) ^ 2 +
      infDist w (Q.map (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d))
        (1 / 2)) : Set (EuclideanSpace ℝ (Fin d))) ^ 2 ≤
      K * (r ^ 2 * (regularizedDirichletEnergy hu ((2 : ℝ) • w) (4 * (H * r)) -
          regularizedDirichletEnergy hu ((2 : ℝ) • w) (H * r)) +
        s ^ 2 * (regularizedDirichletEnergy hu ((2 : ℝ) • w) (4 * (H * s)) -
          regularizedDirichletEnergy hu ((2 : ℝ) • w) (H * s))) := by
    intro w hw
    have hw64 : w ∈ ball p (64 * s) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right hb hs.le) hw
    have hpfit := hfit₀ ((2 : ℝ) • w) (hdomains w hw64).1
    have hqfit := hfit₁ ((2 : ℝ) • w) (hdomains w hw64).2
    rw [gram_half_plane_infDist P w] at hpfit
    rw [gram_half_plane_infDist Q w] at hqfit
    have hpbound := gram_normalized_square_le (C := C) (H := H) hα (by norm_num [H]) hr hpfit
    have hqbound := gram_normalized_square_le (C := C) (H := H) hα (by norm_num [H]) hs hqfit
    rw [hcoef] at hpbound hqbound
    calc
      _ ≤ K * r ^ 2 * _ + K * s ^ 2 * _ := add_le_add hpbound hqbound
      _ = _ := by ring
  calc
    _ ≤ ∫⁻ w in ball p (b * s), ENNReal.ofReal (K *
        (r ^ 2 * (regularizedDirichletEnergy hu ((2 : ℝ) • w) (4 * (H * r)) -
            regularizedDirichletEnergy hu ((2 : ℝ) • w) (H * r)) +
          s ^ 2 * (regularizedDirichletEnergy hu ((2 : ℝ) • w) (4 * (H * s)) -
            regularizedDirichletEnergy hu ((2 : ℝ) • w) (H * s)))) ∂μ :=
      setLIntegral_mono' measurableSet_ball (fun w hw => ENNReal.ofReal_le_ofReal (hpoint w hw))
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hK]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The integrated variable remains on the same normalized carrier. Only the
actual map's center and radii are transported to the original source. -/
private theorem gram_drop_on_original_source
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω)
    (a z : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    regularizedDirichletEnergy (fun j => (hu j).compAddSmul a two_ne_zero)
        ((2 : ℝ) • z) (4 * t) -
      regularizedDirichletEnergy (fun j => (hu j).compAddSmul a two_ne_zero)
        ((2 : ℝ) • z) t =
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * t) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (2 * t) := by
  have h₄ := regularizedDirichletEnergy_compAddSmul hu a ((2 : ℝ) • z)
    (by norm_num : (0 : ℝ) < 2) (show 0 < 4 * t by positivity)
  have h₁ := regularizedDirichletEnergy_compAddSmul hu a ((2 : ℝ) • z)
    (by norm_num : (0 : ℝ) < 2) ht
  simpa only [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num,
    show 2 * (4 * t) = 8 * t by ring] using
    congrArg₂ (fun b c : ℝ => b - c) h₄ h₁

end DeGiorgi
end

/-!
## The retained fine tuple

Both fits come from the exact selected family; the same measure is retained.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi
section RetainedGramFitApplication

variable {d n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
  {hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω}
  (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) {g ε M : ℝ}
  (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))

local notation "H" => (10 : ℝ) ^ 16
local notation "τ" => 1 / H
variable (hfine : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ),
    0 < r → r < τ → (witnessRadiusEnvelope (1 / 2) τ
    (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))) x ≤ r →
    let q := if (witnessRadiusEnvelope (1 / 2) τ
        (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))) x < r then r else min (3 * r / 2) ((r + τ) / 2)
    ∃ (z : EuclideanSpace ℝ (Fin d))
      (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
      windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
          k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
      Module.finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
        (∫ y in ball z (H * r), weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball z (H * r), weakTangentialEnergyDensity hu Q y) ∧
      w - z ∈ Pᗮ ∧ weakSymmetryEnergy hu P z (H * r) < 7 * g ∧
      ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
      w ∈ ball x r ∧
      (∀ y ∈ ball z (H * r / 2),
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
            (24 * ((k : ℝ) + 1))) *
          (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
            (H * r / 2) ^ 2) ≤
          ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
            (regularizedDirichletEnergy hu y (4 * (H * r / 2)) -
              regularizedDirichletEnergy hu y (H * r / 2))) ∧
      L x r = AffineSubspace.mk' w P)

include hfine in
private theorem retained_gram_fit_at_half_query
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hrcap : 2 * r < τ) (hcr : (witnessRadiusEnvelope (1 / 2) τ
        (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))) ((2 : ℝ) • x) ≤ 2 * r) :
    ∃ z : EuclideanSpace ℝ (Fin d), dist z ((2 : ℝ) • x) < 3 * r / 2 ∧
      ∀ w ∈ ball z (H * r),
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
            (24 * ((k : ℝ) + 1))) *
          (infDist w (L ((2 : ℝ) • x) (2 * r) : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
            (H * r) ^ 2) ≤
          ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
            (regularizedDirichletEnergy hu w (4 * (H * r)) -
              regularizedDirichletEnergy hu w (H * r)) := by
  obtain ⟨z, P, w, _hg, hz, hq, _hP, _hmin, _hn, _hs, _hshift, _hw, hfit, hL⟩ :=
    hfine ((2 : ℝ) • x) (2 * r) (by positivity) hrcap hcr
  refine ⟨z, by linarith only [hz, hq], ?_⟩
  rw [hL]
  simpa only [show H * (2 * r) / 2 = H * r by ring] using hfit

include hfine in
/-- Retained fits integrated against any one measure, at the actual cutoff. -/
private theorem lintegral_pair_retained_gram_planes_le_of_measure
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hd : 0 < d) (hε : 0 < ε)
    (x y p : EuclideanSpace ℝ (Fin d)) (r s A b : ℝ)
    (hb : b ≤ 64) (hr : 0 < r) (hs : 0 < s)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) (hAr : A * r < τ / 2)
    (hcr : ((witnessRadiusEnvelope (1 / 2) τ
        (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))) ((2 : ℝ) • x) / 2) ≤ r)
    (hcs : ((witnessRadiusEnvelope (1 / 2) τ
        (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))) ((2 : ℝ) • y) / 2) ≤ s)
    (hsr : s < A * r) (hy : dist y x < A * r) (hp : dist p y < 2 * s) :
    let C : ℝ := (d : ℝ) /
      (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
    let K : ℝ := 6 * ((k : ℝ) + 1) * C * H ^ 2 /
      (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
    let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
      (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
    (∫⁻ w in ball p (b * s), ENNReal.ofReal
      (infDist w (Ln x r : Set (EuclideanSpace ℝ (Fin d))) ^ 2 +
        infDist w (Ln y s : Set (EuclideanSpace ℝ (Fin d))) ^ 2) ∂μ) ≤
      ENNReal.ofReal K * ∫⁻ w in ball p (b * s), ENNReal.ofReal
        (r ^ 2 * (regularizedDirichletEnergy hu ((2 : ℝ) • w) (4 * (H * r)) -
            regularizedDirichletEnergy hu ((2 : ℝ) • w) (H * r)) +
          s ^ 2 * (regularizedDirichletEnergy hu ((2 : ℝ) • w) (4 * (H * s)) -
            regularizedDirichletEnergy hu ((2 : ℝ) • w) (H * s))) ∂μ := by
  dsimp only
  have hrAr : r ≤ A * r := by nlinarith only [hA, hr]
  have hrcap : 2 * r < τ := by linarith only [hrAr, hAr]
  have hscap : 2 * s < τ := by linarith only [hsr, hAr]
  obtain ⟨z₀, hz₀, hfit₀⟩ := retained_gram_fit_at_half_query
    (hu := hu) (k := k) (g := g) (ε := ε) (M := M) P₀ L hfine x hr hrcap
    (by linarith only [hcr])
  obtain ⟨z₁, hz₁, hfit₁⟩ := retained_gram_fit_at_half_query
    (hu := hu) (k := k) (g := g) (ε := ε) (M := M) P₀ L hfine y hs hscap
    (by linarith only [hcs])
  exact lintegral_pair_gram_half_planes_le hu hd hε μ
    (L ((2 : ℝ) • x) (2 * r)) (L ((2 : ℝ) • y) (2 * s))
    x y p z₀ z₁ r s A b hb hr hs hA hAmax hsr hy hp hz₀ hz₁ hfit₀ hfit₁

include hfine in
/-- The two retained constructor fits imply an extended spatial-fit bound on
exactly the original finite-image measure. The factor-two fine threshold and
both individual drop intervals are retained. -/
private theorem lintegral_pair_retained_gram_prefix_planes_le
    {M₁ M₂ Δ : ℝ≥0}
    (hF : IsReifenbergSubspaceFamily k Δ (fun z => (witnessRadiusEnvelope (1 / 2) τ
        (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))) ((2 : ℝ) • z) / 2)
      (fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
    (D : Reifenberg.CutoffData (fun z => (witnessRadiusEnvelope (1 / 2) τ
        (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))) ((2 : ℝ) • z) / 2) M₁ M₂)
    (hd : 0 < d) (hε : 0 < ε) (N : ℕ) (bSupport : ℝ)
    (x y p : EuclideanSpace ℝ (Fin d)) (r s A b : ℝ)
    (hb : b ≤ 64) (hr : 0 < r) (hs : 0 < s)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) (hAr : A * r < τ / 2)
    (hcr : max ((witnessRadiusEnvelope (1 / 2) τ
        (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))) ((2 : ℝ) • x) / 2) (2 * (1 / 1000 : ℝ) ^ N) ≤ r)
    (hcs : max ((witnessRadiusEnvelope (1 / 2) τ
        (windowedAnnularGoodRadius hu (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))) ((2 : ℝ) • y) / 2) (2 * (1 / 1000 : ℝ) ^ N) ≤ s)
    (hsr : s < A * r) (hy : dist y x < A * r) (hp : dist p y < 2 * s) :
    let C : ℝ := (d : ℝ) /
      (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
    let K : ℝ := 6 * ((k : ℝ) + 1) * C * H ^ 2 /
      (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
    let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
      (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
    let μ := (Measure.sphericalHausdorffMeasure k :
      Measure (EuclideanSpace ℝ (Fin d))).restrict
        (D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) bSupport)
    (∫⁻ w in ball p (b * s), ENNReal.ofReal
      (infDist w (Ln x r : Set (EuclideanSpace ℝ (Fin d))) ^ 2 +
        infDist w (Ln y s : Set (EuclideanSpace ℝ (Fin d))) ^ 2) ∂μ) ≤
      ENNReal.ofReal K * ∫⁻ w in ball p (b * s), ENNReal.ofReal
        (r ^ 2 * (regularizedDirichletEnergy hu ((2 : ℝ) • w) (4 * (H * r)) -
            regularizedDirichletEnergy hu ((2 : ℝ) • w) (H * r)) +
          s ^ 2 * (regularizedDirichletEnergy hu ((2 : ℝ) • w) (4 * (H * s)) -
            regularizedDirichletEnergy hu ((2 : ℝ) • w) (H * s))) ∂μ := by
  exact lintegral_pair_retained_gram_planes_le_of_measure P₀ L hfine
    ((Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) bSupport))
    hd hε x y p r s A b hb hr hs hA hAmax hAr
    ((le_max_left _ _).trans hcr) ((le_max_left _ _).trans hcs) hsr hy hp

end RetainedGramFitApplication
end DeGiorgi
end

/-!
## Matching positive cutoff floors at the sampling ball

The radius-32 sampling window places the floor below both inner energy radii.
-/

open Set Metric
open scoped NNReal
noncomputable section
namespace DeGiorgi

private theorem cutoff_below_gram_inner_radii_of_sampling32
    {E : Type*} [NormedAddCommGroup E]
    {c : E → ℝ} (hc : LipschitzOnWith 10 c (ball (0 : E) 1))
    {x y p z : E} {r s A : ℝ}
    (hx : x ∈ ball (0 : E) (13 / 16)) (hr : 0 < r) (hs : 0 < s)
    (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13) (hAr : A * r ≤ 1 / 1000)
    (hcx : c x ≤ r) (hcy : c y ≤ s)
    (hy : dist y x < A * r) (hsr : s < A * r)
    (hp : dist p y < 2 * s) (hz : z ∈ ball p (32 * s)) :
    z ∈ ball (0 : E) (15 / 16) ∧
      c z < 351 * (A * r) ∧ c z < 341 * s ∧
      4 * c z < 2 * ((10 : ℝ) ^ 16 * r) ∧
      4 * c z < 2 * ((10 : ℝ) ^ 16 * s) := by
  have hzp : dist z p < 32 * s := hz
  have hzy : dist z y < 34 * s := by
    have ht := dist_triangle z p y
    linarith only [ht, hzp, hp]
  have hzx : dist z x < 35 * (A * r) := by
    have ht := dist_triangle z y x
    linarith only [ht, hzy, hy, hsr]
  have hx0 : dist x 0 < 13 / 16 := hx
  have hz34 : z ∈ ball (0 : E) (15 / 16) := by
    have ht := dist_triangle z x 0
    change dist z 0 < 15 / 16
    linarith only [ht, hzx, hx0, hAr]
  have hy1 : y ∈ ball (0 : E) 1 := by
    have ht := dist_triangle y x 0
    change dist y 0 < 1
    linarith only [ht, hy, hx0, hAr]
  have hx1 : x ∈ ball (0 : E) 1 := ball_subset_ball (by norm_num) hx
  have hz1 : z ∈ ball (0 : E) 1 := ball_subset_ball (by norm_num) hz34
  have hlx := hc.dist_le_mul z hz1 x hx1
  have hly := hc.dist_le_mul z hz1 y hy1
  rw [Real.dist_eq] at hlx hly
  have hdiffx := (le_abs_self (c z - c x)).trans hlx
  have hdiffy := (le_abs_self (c z - c y)).trans hly
  norm_num only [NNReal.coe_ofNat] at hdiffx hdiffy
  have hrAr : r ≤ A * r := by nlinarith only [hA, hr]
  have hbase : c z < 351 * (A * r) := by
    linarith only [hdiffx, hzx, hcx, hrAr]
  have hpartner : c z < 341 * s := by
    linarith only [hdiffy, hzy, hcy]
  have hconstant : 1404 * A < 2 * (10 : ℝ) ^ 16 := by
    nlinarith only [hAmax]
  have hbaserad := mul_lt_mul_of_pos_right hconstant hr
  have hpartnerrad : (1364 : ℝ) * s < 2 * ((10 : ℝ) ^ 16 * s) := by
    nlinarith only [hs]
  refine ⟨hz34, hbase, hpartner, ?_, ?_⟩
  · nlinarith only [hbase, hbaserad]
  · linarith only [hpartner, hpartnerrad]

end DeGiorgi
end

/-!
## One original-source energy drop

Stationary monotonicity bounds both weighted drops on the common source.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

private theorem weighted_gram_drops_le_common_original_drop_of_cutoff
    {d n k : ℕ} {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20)}
    (h : IsDomainStationary hu)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {Δ : ℝ≥0}
    {L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hF : IsReifenbergSubspaceFamily k Δ c L)
    {a x y p z : EuclideanSpace ℝ (Fin d)} {r s A : ℝ}
    (ha : a ∈ ball o 1) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (13 / 16))
    (hr : 0 < r) (hs : 0 < s) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hAr : A * r ≤ 1 / (2 * (10 : ℝ) ^ 16))
    (hcx : c x ≤ r)
    (hcy : c y ≤ s)
    (hy : dist y x < A * r) (hslow : r / A < s) (hsr : s < A * r)
    (hp : dist p y < 2 * s) (hz : z ∈ ball p (32 * s)) :
    let H : ℝ := (10 : ℝ) ^ 16
    let θ := regularizedDirichletEnergy hu (a + (4 : ℝ) • z)
    let W := θ (8 * H * A * r) - θ (max (4 * c z) (2 * H * r / A))
    0 ≤ W ∧
      r ^ 2 * (θ (8 * H * r) - θ (2 * H * r)) +
        s ^ 2 * (θ (8 * H * s) - θ (2 * H * s)) ≤
          (2 * A ^ 2 * r ^ 2) * W := by
  dsimp only
  let H : ℝ := (10 : ℝ) ^ 16
  let θ := regularizedDirichletEnergy hu (a + (4 : ℝ) • z)
  let lo := max (4 * c z) (2 * H * r / A)
  let hi := 8 * H * A * r
  have hA0 : 0 < A := by linarith only [hA]
  have hH : 0 < H := by norm_num [H]
  have hArsmall : A * r ≤ 1 / 1000 := hAr.trans (by norm_num)
  obtain ⟨hz34, _hbase, _hpartner, hfloorR, hfloorS⟩ :=
    cutoff_below_gram_inner_radii_of_sampling32
      hF.cutoff_lipschitz hx hr hs hA hAmax hArsmall hcx hcy hy hsr hp hz
  have hz0 : dist z 0 < 15 / 16 := hz34
  have ha0 : dist a o < 1 := ha
  have hmove : dist (a + (4 : ℝ) • z) a = 4 * dist z 0 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, dist_zero_right]
    norm_num
  have hcenter : dist (a + (4 : ℝ) • z) o < 5 := by
    have ht := dist_triangle (a + (4 : ℝ) • z) a o
    rw [hmove] at ht
    linarith only [ht, hz0, ha0]
  have hball : ball (a + (4 : ℝ) • z) 4 ⊆ ball o 20 := by
    apply ball_subset_ball'
    linarith only [hcenter]
  have hmono : MonotoneOn θ (Ioc 0 4) :=
    h.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball
      (a + (4 : ℝ) • z) hball
  have hhi : hi ≤ 4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * H)).mp hAr
    dsimp only [hi]
    nlinarith only [hh]
  have hhi0 : 0 < hi := by dsimp only [hi]; positivity
  have hArR : r ≤ A * r := by nlinarith only [hA, hr]
  have hRhi : 8 * H * r ≤ hi := by
    dsimp only [hi]
    nlinarith only [mul_le_mul_of_nonneg_left hArR (by positivity : 0 ≤ 8 * H)]
  have hShi : 8 * H * s ≤ hi := by
    dsimp only [hi]
    nlinarith only [mul_le_mul_of_nonneg_left hsr.le (by positivity : 0 ≤ 8 * H)]
  have hlo0 : 0 < lo :=
    (div_pos (by positivity : 0 < 2 * H * r) hA0).trans_le (le_max_right _ _)
  have hloR : lo ≤ 2 * H * r := by
    apply max_le
    · simpa only [mul_assoc] using hfloorR.le
    · apply (div_le_iff₀ hA0).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hArR (by positivity : 0 ≤ 2 * H)]
  have hloS : lo ≤ 2 * H * s := by
    apply max_le
    · simpa only [mul_assoc] using hfloorS.le
    · have hh := mul_lt_mul_of_pos_left hslow (by positivity : 0 < 2 * H)
      simpa only [mul_div_assoc] using hh.le
  have hRsmall : 2 * H * r ≤ 8 * H * r := by nlinarith only [mul_pos hH hr]
  have hSsmall : 2 * H * s ≤ 8 * H * s := by nlinarith only [mul_pos hH hs]
  have hlohi := hloR.trans (hRsmall.trans hRhi)
  have hlo4 := hlohi.trans hhi
  have hnonneg : 0 ≤ θ hi - θ lo :=
    sub_nonneg.mpr (hmono ⟨hlo0, hlo4⟩ ⟨hhi0, hhi⟩ hlohi)
  have hdropR : θ (8 * H * r) - θ (2 * H * r) ≤ θ hi - θ lo :=
    sub_le_sub (hmono ⟨by positivity, hRhi.trans hhi⟩ ⟨hhi0, hhi⟩ hRhi)
      (hmono ⟨hlo0, hlo4⟩ ⟨by positivity, hRsmall.trans (hRhi.trans hhi)⟩ hloR)
  have hdropS : θ (8 * H * s) - θ (2 * H * s) ≤ θ hi - θ lo :=
    sub_le_sub (hmono ⟨by positivity, hShi.trans hhi⟩ ⟨hhi0, hhi⟩ hShi)
      (hmono ⟨hlo0, hlo4⟩ ⟨by positivity, hSsmall.trans (hShi.trans hhi)⟩ hloS)
  have hsquare : r ^ 2 + s ^ 2 ≤ 2 * A ^ 2 * r ^ 2 := by
    have h₁ := (sq_le_sq₀ hr.le (mul_nonneg hA0.le hr.le)).mpr hArR
    have h₂ := (sq_le_sq₀ hs.le (mul_nonneg hA0.le hr.le)).mpr hsr.le
    nlinarith only [h₁, h₂]
  refine ⟨hnonneg, ?_⟩
  calc
    _ ≤ r ^ 2 * (θ hi - θ lo) + s ^ 2 * (θ hi - θ lo) :=
      add_le_add (mul_le_mul_of_nonneg_left hdropR (sq_nonneg r))
        (mul_le_mul_of_nonneg_left hdropS (sq_nonneg s))
    _ = (r ^ 2 + s ^ 2) * (θ hi - θ lo) := by ring
    _ ≤ (2 * A ^ 2 * r ^ 2) * (θ hi - θ lo) :=
      mul_le_mul_of_nonneg_right hsquare hnonneg


end DeGiorgi
end

/-!
## The common nonnegative kernel

Positive parts allow enlargement of the sampling ball without signed integrals.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

private theorem lintegral_weighted_gram_drops_le_common_kernel_of_cutoff
    {d n k : ℕ} {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20)}
    (h : IsDomainStationary hu)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {Δ : ℝ≥0}
    {L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hF : IsReifenbergSubspaceFamily k Δ c L)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {a x y p : EuclideanSpace ℝ (Fin d)} {r s A : ℝ}
    (ha : a ∈ ball o 1) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (13 / 16))
    (hr : 0 < r) (hs : 0 < s) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hAr : A * r ≤ 1 / (2 * (10 : ℝ) ^ 16))
    (hcx : c x ≤ r)
    (hcy : c y ≤ s)
    (hy : dist y x < A * r) (hslow : r / A < s) (hsr : s < A * r)
    (hp : dist p y < 2 * s) :
    let H : ℝ := (10 : ℝ) ^ 16
    let hv := fun j => (hu j).compAddSmul a two_ne_zero
    let W := fun z => regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (4 * c z) (2 * H * r / A))
    (∫⁻ z in ball p (32 * s), ENNReal.ofReal
      (r ^ 2 * (regularizedDirichletEnergy hv ((2 : ℝ) • z) (4 * (H * r)) -
          regularizedDirichletEnergy hv ((2 : ℝ) • z) (H * r)) +
        s ^ 2 * (regularizedDirichletEnergy hv ((2 : ℝ) • z) (4 * (H * s)) -
          regularizedDirichletEnergy hv ((2 : ℝ) • z) (H * s))) ∂μ) ≤
      ENNReal.ofReal (2 * A ^ 2 * r ^ 2) *
        ∫⁻ z in ball x (35 * A * r), ENNReal.ofReal (W z) ∂μ := by
  dsimp only
  let H : ℝ := (10 : ℝ) ^ 16
  let W := fun z => regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
    regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (4 * c z) (2 * H * r / A))
  have hpoint : ∀ z ∈ ball p (32 * s),
      r ^ 2 * (regularizedDirichletEnergy
          (fun j => (hu j).compAddSmul a two_ne_zero) ((2 : ℝ) • z) (4 * (H * r)) -
        regularizedDirichletEnergy
          (fun j => (hu j).compAddSmul a two_ne_zero) ((2 : ℝ) • z) (H * r)) +
      s ^ 2 * (regularizedDirichletEnergy
          (fun j => (hu j).compAddSmul a two_ne_zero) ((2 : ℝ) • z) (4 * (H * s)) -
        regularizedDirichletEnergy
          (fun j => (hu j).compAddSmul a two_ne_zero) ((2 : ℝ) • z) (H * s)) ≤
        (2 * A ^ 2 * r ^ 2) * W z := by
    intro z hz
    rw [gram_drop_on_original_source hu a z (by dsimp only [H]; positivity : 0 < H * r),
      gram_drop_on_original_source hu a z (by dsimp only [H]; positivity : 0 < H * s)]
    have hh := weighted_gram_drops_le_common_original_drop_of_cutoff h hF ha hx hr hs hA hAmax
      hAr hcx hcy hy hslow hsr hp hz
    simpa only [H, W, mul_assoc] using hh.2
  have hsubset : ball p (32 * s) ⊆ ball x (35 * A * r) := by
    intro z hz
    have hzp : dist z p < 32 * s := hz
    have hzy := dist_triangle z p y
    have hzx := dist_triangle z y x
    change dist z x < 35 * A * r
    nlinarith only [hzp, hp, hy, hsr, hzy, hzx]
  have hcoef : 0 ≤ 2 * A ^ 2 * r ^ 2 := by positivity
  calc
    _ ≤ ∫⁻ z in ball p (32 * s),
        ENNReal.ofReal ((2 * A ^ 2 * r ^ 2) * W z) ∂μ :=
      setLIntegral_mono' measurableSet_ball (fun z hz => ENNReal.ofReal_le_ofReal (hpoint z hz))
    _ = ENNReal.ofReal (2 * A ^ 2 * r ^ 2) *
        ∫⁻ z in ball p (32 * s), ENNReal.ofReal (W z) ∂μ := by
      simp_rw [ENNReal.ofReal_mul hcoef]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set hsubset)

private theorem lintegral_weighted_gram_drops_le_common_kernel
    {d n k : ℕ} {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20)}
    (h : IsDomainStationary hu)
    {c : EuclideanSpace ℝ (Fin d) → ℝ} {Δ : ℝ≥0}
    {L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hF : IsReifenbergSubspaceFamily k Δ c L) (N : ℕ) (hN : 0 < N)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {a x y p : EuclideanSpace ℝ (Fin d)} {r s A : ℝ}
    (ha : a ∈ ball o 1) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (13 / 16))
    (hr : 0 < r) (hs : 0 < s) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hAr : A * r ≤ 1 / (2 * (10 : ℝ) ^ 16))
    (hcx : max (c x) (2 * (1 / 1000 : ℝ) ^ N) ≤ r)
    (hcy : max (c y) (2 * (1 / 1000 : ℝ) ^ N) ≤ s)
    (hy : dist y x < A * r) (hslow : r / A < s) (hsr : s < A * r)
    (hp : dist p y < 2 * s) :
    let H : ℝ := (10 : ℝ) ^ 16
    let hv := fun j => (hu j).compAddSmul a two_ne_zero
    let cN := fun w => max (c w) (2 * (1 / 1000 : ℝ) ^ N)
    let W := fun z => regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (4 * cN z) (2 * H * r / A))
    (∫⁻ z in ball p (32 * s), ENNReal.ofReal
      (r ^ 2 * (regularizedDirichletEnergy hv ((2 : ℝ) • z) (4 * (H * r)) -
          regularizedDirichletEnergy hv ((2 : ℝ) • z) (H * r)) +
        s ^ 2 * (regularizedDirichletEnergy hv ((2 : ℝ) • z) (4 * (H * s)) -
          regularizedDirichletEnergy hv ((2 : ℝ) • z) (H * s))) ∂μ) ≤
      ENNReal.ofReal (2 * A ^ 2 * r ^ 2) *
        ∫⁻ z in ball x (35 * A * r), ENNReal.ofReal (W z) ∂μ := by
  exact lintegral_weighted_gram_drops_le_common_kernel_of_cutoff h
    (hF.max_stage_cutoff N hN) μ ha hx hr hs hA hAmax hAr hcx hcy hy hslow hsr hp

/-- Normalize at the smallest admitted partner radius r/A. This implication
uses only finite real coefficients, so it remains valid when I is infinite.
For the application, F is the actual combined fit and κ=2*K_fit*A²*r². -/
private theorem gram_sampling_fit_le_of_common_kernel_le
    (k : ℕ) {r s A κ e : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hs : r / A ≤ s) (F I : ℝ≥0∞)
    (hfit : F ≤ ENNReal.ofReal κ * I)
    (hkernel : ENNReal.ofReal
      (κ / ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) * I ≤
        ENNReal.ofReal (e ^ 2)) :
    F ≤ ENNReal.ofReal ((1 / 200 : ℝ) ^ k * e ^ 2 * (32 * s) ^ (k + 2)) := by
  let T := (1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2)
  have hT : 0 < T := by dsimp only [T]; positivity
  have hs0 : 0 < s := (div_pos hr hA).trans_le hs
  have hscale : T ≤ (1 / 200 : ℝ) ^ k * (32 * s) ^ (k + 2) := by
    apply mul_le_mul_of_nonneg_left
    · exact pow_le_pow_left₀ (by positivity : 0 ≤ 32 * (r / A))
        (mul_le_mul_of_nonneg_left hs (by norm_num)) (k + 2)
    · positivity
  have hid : κ = T * (κ / T) := by
    rw [mul_comm T, div_mul_cancel₀ κ hT.ne']
  calc
    F ≤ ENNReal.ofReal κ * I := hfit
    _ = ENNReal.ofReal (T * (κ / T)) * I :=
      congrArg (fun t : ℝ => ENNReal.ofReal t * I) hid
    _ = ENNReal.ofReal T * (ENNReal.ofReal (κ / T) * I) := by
      rw [ENNReal.ofReal_mul hT.le, mul_assoc]
    _ ≤ ENNReal.ofReal T * ENNReal.ofReal (e ^ 2) := mul_le_mul' le_rfl hkernel
    _ ≤ ENNReal.ofReal ((1 / 200 : ℝ) ^ k * (32 * s) ^ (k + 2)) *
        ENNReal.ofReal (e ^ 2) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hscale) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity :
        0 ≤ (1 / 200 : ℝ) ^ k * (32 * s) ^ (k + 2))]
      congr 1
      ring


end DeGiorgi
end

/-!
## Coherence from small-fit comparisons

The small- and large-kernel branches include zero and infinite kernel cost.
-/

open Set Metric
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

/-- A finite small-fit threshold converts a conditional comparison and a
uniform bound into a homogeneous extended squared-error estimate. -/
private theorem ennreal_sq_le_of_small_fit_comparison
    {a J : ℝ≥0∞} {ε C U : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (hglobal : a ≤ ENNReal.ofReal U)
    (hsmall : ∀ e : ℝ, 0 ≤ e → e ≤ ε → J ≤ ENNReal.ofReal (e ^ 2) →
      a ≤ ENNReal.ofReal (C * e)) :
    a ^ 2 ≤ ENNReal.ofReal (max (C ^ 2) (U ^ 2 / ε ^ 2)) * J := by
  by_cases hJ : J ≤ ENNReal.ofReal (ε ^ 2)
  · have hJtop : J ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hJ
    let e := Real.sqrt J.toReal
    have he : 0 ≤ e := Real.sqrt_nonneg _
    have he2 : e ^ 2 = J.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hreal : J.toReal ≤ ε ^ 2 := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
      simpa only [ENNReal.toReal_ofReal (sq_nonneg ε)] using hh
    have heε : e ≤ ε := Real.sqrt_le_iff.mpr ⟨hε.le, hreal⟩
    have heq : ENNReal.ofReal (e ^ 2) = J := by
      rw [he2, ENNReal.ofReal_toReal hJtop]
    calc
      a ^ 2 ≤ (ENNReal.ofReal (C * e)) ^ 2 :=
        pow_le_pow_left' (hsmall e he heε heq.ge) 2
      _ = ENNReal.ofReal (C ^ 2) * J := by
        rw [← ENNReal.ofReal_pow (mul_nonneg hC he), mul_pow,
          ENNReal.ofReal_mul (sq_nonneg C), heq]
      _ ≤ ENNReal.ofReal (max (C ^ 2) (U ^ 2 / ε ^ 2)) * J :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
  · have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hcoeff : U ^ 2 ≤ max (C ^ 2) (U ^ 2 / ε ^ 2) * ε ^ 2 :=
      (div_le_iff₀ hε2).mp (le_max_right _ _)
    have hcoeff0 : 0 ≤ max (C ^ 2) (U ^ 2 / ε ^ 2) :=
      (sq_nonneg C).trans (le_max_left _ _)
    calc
      a ^ 2 ≤ (ENNReal.ofReal U) ^ 2 := pow_le_pow_left' hglobal 2
      _ = ENNReal.ofReal (U ^ 2) := (ENNReal.ofReal_pow hU 2).symm
      _ ≤ ENNReal.ofReal (max (C ^ 2) (U ^ 2 / ε ^ 2) * ε ^ 2) :=
        ENNReal.ofReal_le_ofReal hcoeff
      _ = ENNReal.ofReal (max (C ^ 2) (U ^ 2 / ε ^ 2)) *
          ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_mul hcoeff0
      _ ≤ ENNReal.ofReal (max (C ^ 2) (U ^ 2 / ε ^ 2)) * J :=
        mul_le_mul' le_rfl (lt_of_not_ge hJ).le

/-- Compare two partners through one base only in the small-fit branch.
The large-fit bound is directly on the two partners, including infinite fit. -/
private theorem ennreal_sq_le_of_two_small_fit_comparisons
    {a b c J₁ J₂ : ℝ≥0∞} {ε C U : ℝ}
    (hε : 0 < ε) (hC : 0 ≤ C) (hU : 0 ≤ U)
    (htriangle : a ≤ b + c) (hglobal : a ≤ ENNReal.ofReal U)
    (hleft : ∀ e : ℝ, 0 ≤ e → e ≤ ε → J₁ ≤ ENNReal.ofReal (e ^ 2) →
      b ≤ ENNReal.ofReal (C * e))
    (hright : ∀ e : ℝ, 0 ≤ e → e ≤ ε → J₂ ≤ ENNReal.ofReal (e ^ 2) →
      c ≤ ENNReal.ofReal (C * e)) :
    a ^ 2 ≤ ENNReal.ofReal (max (4 * C ^ 2) (U ^ 2 / ε ^ 2)) * (J₁ + J₂) := by
  have hh := ennreal_sq_le_of_small_fit_comparison hε
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hU hglobal
    (J := J₁ + J₂) (C := 2 * C) (fun e he heε hJ => by
      have h₁ := hleft e he heε ((show J₁ ≤ J₁ + J₂ from le_self_add).trans hJ)
      have h₂ := hright e he heε ((show J₂ ≤ J₁ + J₂ from le_add_self).trans hJ)
      calc
        a ≤ b + c := htriangle
        _ ≤ ENNReal.ofReal (C * e) + ENNReal.ofReal (C * e) := add_le_add h₁ h₂
        _ = ENNReal.ofReal ((2 * C) * e) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hC he) (mul_nonneg hC he)]
          congr 1
          ring)
  simpa only [show (2 * C) ^ 2 = 4 * C ^ 2 by ring] using hh

/-- A common spatial majorant for every partner fit can be taken before the
actual coherence supremum. The base plane need not be a strict query. -/
private theorem coherenceError_sq_le_of_common_small_fit_comparison
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {Δ : ℝ≥0} {c : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
    (hF : IsReifenbergSubspaceFamily k Δ c L) (hΔ : (Δ : ℝ) ≤ 1 / 4)
    {x : E} {r A ε C : ℝ} (hx : x ∈ ball (0 : E) 1)
    (hr : 0 < r) (hcr : c x ≤ r) (hA : 10 ≤ A) (hAmax : A ≤ (10 : ℝ) ^ 13)
    (hε : 0 < ε) (hC : 0 ≤ C) (Z : ℝ≥0∞)
    (hcompare : ∀ e : ℝ, 0 ≤ e → e ≤ ε → Z ≤ ENNReal.ofReal (e ^ 2) →
      ∀ y ∈ ball x (A * r) ∩ ball (0 : E) 1, ∀ s : ℝ,
      max (c y) (r / A) < s → s < min (A * r) 2 →
      hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
        ((L y s : Set E) ∩ ball x (A * r)) ≤ ENNReal.ofReal (C * e * (A * r))) :
    Reifenberg.coherenceError (ball (0 : E) 1) c L x r A ^ 2 ≤
      ENNReal.ofReal (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε ^ 2)) * Z := by
  have hA0 : 0 ≤ A := by linarith only [hA]
  have hglobal := hF.coherenceError_le hΔ hx hr hcr hA hAmax
  have hsmall : ∀ e : ℝ, 0 ≤ e → e ≤ ε → Z ≤ ENNReal.ofReal (e ^ 2) →
      Reifenberg.coherenceError (ball (0 : E) 1) c L x r A ≤
        ENNReal.ofReal ((2 * C * A) * e) := by
    intro e he heε hZ
    apply (Reifenberg.coherenceError_le_iff hr).mpr
    intro y₁ hy₁ y₂ hy₂ s₁ s₂ hl₁ hh₁ hl₂ hh₂
    have h₁ := hcompare e he heε hZ y₁ hy₁ s₁ hl₁ hh₁
    have h₂ := hcompare e he heε hZ y₂ hy₂ s₂ hl₂ hh₂
    rw [hausdorffEDist_comm] at h₁
    calc
      _ ≤ hausdorffEDist ((L y₁ s₁ : Set E) ∩ ball x (A * r))
          ((L x r : Set E) ∩ ball x (A * r)) +
          hausdorffEDist ((L x r : Set E) ∩ ball x (A * r))
            ((L y₂ s₂ : Set E) ∩ ball x (A * r)) := hausdorffEDist_triangle
      _ ≤ ENNReal.ofReal (C * e * (A * r)) +
          ENNReal.ofReal (C * e * (A * r)) := add_le_add h₁ h₂
      _ = ENNReal.ofReal ((2 * C * A) * e) * ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * C * A) * e)]
        congr 1
        ring
  have hh := ennreal_sq_le_of_small_fit_comparison hε
    (show 0 ≤ 2 * C * A by positivity)
    (show 0 ≤ 4 * (Δ : ℝ) by positivity) hglobal hsmall
  simpa only [show (2 * C * A) ^ 2 = 4 * C ^ 2 * A ^ 2 by ring,
    show (4 * (Δ : ℝ)) ^ 2 = 16 * (Δ : ℝ) ^ 2 by ring] using hh

end DeGiorgi
end

/-!
## Actual canonical-prefix coherence

The same selected planes, covering data, canonical seed and carrier measure
are used throughout the assembly. Uniform upper mass remains separate.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace DeGiorgi

open Reifenberg.CutoffData

theorem exists_constants_gram_prefix_coherence_sq_le_common_kernel_with_sampling_window
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (N : ℕ), 0 < N →
      ∀ b₀ b : ℝ, b₀ ≤ 13 / 16 → b ≤ 15 / 16 → b₀ + 67 / 1000 ≤ b →
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict
          (D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b)
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r A : ℝ),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) b₀ → 0 < r → cN x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r < 1 / (2 * H) →
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let W := fun z => regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z)
          (max (4 * cN z) (2 * H * r / A))
      let Z := ENNReal.ofReal
        ((Kfit * (2 * A ^ 2 * r ^ 2)) /
          ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) *
            ∫⁻ z in ball x (35 * A * r), ENNReal.ofReal (W z) ∂μ
      Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2 ≤
        ENNReal.ofReal (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * Z := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hcompare⟩ :=
    exists_constants_canonical_prefix_clipped_plane_comparison_with_sampling_window
      (E := EuclideanSpace ℝ (Fin d)) k
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg hα N hN b₀ b hb₀ hb hmargin x r A hx hr hcr hA hAmax hAr
  have hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right
      (Reifenberg.CutoffData.graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ Δ from zero_le)).trans hreg
  have hΔ : (Δ : ℝ) ≤ 1 / 4 := by
    have hs : (Δ : ℝ) ≤ 1 / 100000 := by
      exact_mod_cast Reifenberg.le_of_graphBound_mul_le hsmall
    exact hs.trans (by norm_num)
  let H : ℝ := (10 : ℝ) ^ 16
  let hw := fun j => (hu j).compAddSmul a two_ne_zero
  let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let c := fun z => cv ((2 : ℝ) • z) / 2
  let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
  let μ := (Measure.sphericalHausdorffMeasure k :
    Measure (EuclideanSpace ℝ (Fin d))).restrict
      (D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b)
  let Cd : ℝ := (d : ℝ) /
    (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
  let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
    (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
  let W := fun z => regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
    regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (4 * cN z) (2 * H * r / A))
  let I := ∫⁻ z in ball x (35 * A * r), ENNReal.ofReal (W z) ∂μ
  let Z := ENNReal.ofReal ((Kfit * (2 * A ^ 2 * r ^ 2)) /
    ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) * I
  have hA0 : 0 < A := by linarith only [hA]
  have hArsmall : A * r ≤ 1 / 1000 := hAr.le.trans (by norm_num [H])
  have hArraw : A * r < (1 / H) / 2 := by
    simpa only [div_div, mul_comm H 2] using hAr
  have hcoarse : ∀ t : ℝ, 1 ≤ t → t < 2 →
      Ln 0 t = P₀.toAffineSubspace.map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    intro t ht _ht2
    dsimp only [Ln]
    rw [smul_zero, hback 0 (2 * t) (by
      have hτ : 1 / H ≤ 2 := by norm_num [H]
      linarith only [hτ, ht])]
  have hKfit : 0 ≤ Kfit := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hden : 0 < (3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ)) :=
      sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 3)
        (by norm_num : (3 : ℝ) < 4) (neg_neg_of_pos hd'))
    dsimp only [Kfit, Cd]
    positivity
  apply coherenceError_sq_le_of_common_small_fit_comparison
    (hF.max_stage_cutoff N hN) hΔ (ball_subset_ball (hb₀.trans (by norm_num)) hx)
    hr hcr hA hAmax hε₀ hC.le Z
  intro e he heε hZ y hy s hl hh
  have hs : 0 < s := (div_pos hr hA0).trans ((le_max_right _ _).trans_lt hl)
  have hcs : cN y ≤ s := (le_max_left _ _).trans hl.le
  have hslow : r / A < s := (le_max_right _ _).trans_lt hl
  have hsr : s < A * r := hh.trans_le (min_le_left _ _)
  obtain ⟨p, _hp, hpy, _hp34, _hcp, _hwindow, hlocal⟩ :=
    hcompare D hF (P₀.toAffineSubspace.map
      (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) hcoarse N hN
      hreg hα b₀ b hb₀ hb hmargin x y r s A hx hr hcr hA hAmax hArsmall hy.1 hl hh
  have hfit := lintegral_pair_retained_gram_prefix_planes_le
    (hu := hw) (k := k) (g := g) (ε := ε) (M := M)
    P₀ L hfine hF D hd hε N b x y p r s A 32 (by norm_num)
      hr hs hA hAmax hArraw hcr hcs hsr hy.1 hpy
  have hdrop := lintegral_weighted_gram_drops_le_common_kernel
    hstationary hF N hN μ ha (ball_subset_ball hb₀ hx) hr hs hA hAmax hAr.le
      hcr hcs hy.1 hslow hsr hpy
  have hcombined : (∫⁻ z in ball p (32 * s), ENNReal.ofReal
      (infDist z (Ln x r : Set (EuclideanSpace ℝ (Fin d))) ^ 2 +
        infDist z (Ln y s : Set (EuclideanSpace ℝ (Fin d))) ^ 2) ∂μ) ≤
      ENNReal.ofReal (Kfit * (2 * A ^ 2 * r ^ 2)) * I := by
    calc
      _ ≤ ENNReal.ofReal Kfit * _ := hfit
      _ ≤ ENNReal.ofReal Kfit * (ENNReal.ofReal (2 * A ^ 2 * r ^ 2) * I) :=
        mul_le_mul' le_rfl hdrop
      _ = _ := by
        rw [ENNReal.ofReal_mul hKfit]
        ac_rfl
  have hsmallfit := gram_sampling_fit_le_of_common_kernel_le k hr hA0 hslow.le
    _ I hcombined hZ
  exact hlocal e he heε hsmallfit


/-- The previous interior window is a restriction of the shared sampling-window engine. -/
theorem exists_constants_gram_prefix_coherence_sq_le_common_kernel_interior
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 → (Δ : ℝ) ≤ 1 / 4 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (N : ℕ), 0 < N →
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict
          (D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4))
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r A : ℝ),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (9 / 16) → 0 < r → cN x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r < 1 / (2 * H) →
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let W := fun z => regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z)
          (max (4 * cN z) (2 * H * r / A))
      let Z := ENNReal.ofReal
        ((Kfit * (2 * A ^ 2 * r ^ 2)) /
          ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) *
            ∫⁻ z in ball x (35 * A * r), ENNReal.ofReal (W z) ∂μ
      Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2 ≤
        ENNReal.ofReal (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * Z := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, h⟩ :=
    exists_constants_gram_prefix_coherence_sq_le_common_kernel_with_sampling_window d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg _hΔ hα N hN x r A hx hr hcr hA hAmax hAr
  exact h n u o hu a P₀ g ε M hstationary ha hε L hback hfine hF D
    hreg hα N hN (9 / 16) (3 / 4) (by norm_num) (by norm_num)
    (by norm_num) x r A hx hr hcr hA hAmax hAr

end DeGiorgi
end

noncomputable section
namespace DeGiorgi

/-- Original half-ball contract, restricted from the enlarged interior window. -/
theorem exists_constants_gram_prefix_coherence_sq_le_common_kernel
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ x r, 1 / H ≤ r → L x r = P₀.toAffineSubspace) →
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 → (Δ : ℝ) ≤ 1 / 4 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (N : ℕ), 0 < N →
      let cN := fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ N)
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict
          (D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4))
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r A : ℝ),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) → 0 < r → cN x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r < 1 / (2 * H) →
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let W := fun z => regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z)
          (max (4 * cN z) (2 * H * r / A))
      let Z := ENNReal.ofReal
        ((Kfit * (2 * A ^ 2 * r ^ 2)) /
          ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) *
            ∫⁻ z in ball x (35 * A * r), ENNReal.ofReal (W z) ∂μ
      Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) cN Ln x r A ^ 2 ≤
        ENNReal.ofReal (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * Z := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, h⟩ :=
    exists_constants_gram_prefix_coherence_sq_le_common_kernel_interior d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hback hfine M₁ M₂ Δ hF D hreg hΔ hα N hN x r A hx hr hcr hA hAmax hAr
  exact h n u o hu a P₀ g ε M hstationary ha hε L hback hfine hF D
    hreg hΔ hα N hN x r A (ball_subset_ball (by norm_num) hx) hr hcr hA hAmax hAr

end DeGiorgi
end

/-!
## Actual-limit coherence on a restricted interior carrier

The geometric restriction adapter is in LimitPlaneComparison. All common-fit and kernel leaves above
remain unchanged. No mass or Dini assumption is added.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace DeGiorgi

/-- Fine coherence on the same actual limit restricted to a ball containing the
whole sampling halo. Constants precede the restriction radius; the cutoff may vanish. -/
theorem exists_constants_gram_actual_limit_coherence_sq_le_common_kernel_outer
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (b : ℝ), b ≤ 15 / 16 →
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict
          (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b)
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r A : ℝ),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (13 / 16) → 0 < r → c x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r < 1 / (2 * H) →
      dist x 0 + 35 * A * r ≤ b →
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let W := fun z => regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z)
          (max (4 * c z) (2 * H * r / A))
      let Z := ENNReal.ofReal
        ((Kfit * (2 * A ^ 2 * r ^ 2)) /
          ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) *
            ∫⁻ z in ball x (35 * A * r), ENNReal.ofReal (W z) ∂μ
      Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2 ≤
        ENNReal.ofReal (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * Z := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hcompare⟩ :=
    Reifenberg.CutoffData.exists_constants_actual_limit_clipped_plane_comparison_outer
      (E := EuclideanSpace ℝ (Fin d)) k
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hfine M₁ M₂ Δ hF D hreg hα b hb x r A hx hr hcr hA hAmax hAr hmargin
  have hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 :=
    (mul_le_mul_of_nonneg_right (Reifenberg.CutoffData.graphBound_le_two_stopping_steps M₁ M₂)
      (show (0 : ℝ≥0) ≤ Δ from zero_le)).trans hreg
  have hΔ : (Δ : ℝ) ≤ 1 / 4 := by
    have hs : (Δ : ℝ) ≤ 1 / 100000 := by
      exact_mod_cast Reifenberg.le_of_graphBound_mul_le hsmall
    exact hs.trans (by norm_num)
  let H : ℝ := (10 : ℝ) ^ 16
  let hw := fun j => (hu j).compAddSmul a two_ne_zero
  let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let c := fun z => cv ((2 : ℝ) • z) / 2
  let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let μ := (Measure.sphericalHausdorffMeasure k :
    Measure (EuclideanSpace ℝ (Fin d))).restrict
      (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b)
  let Cd : ℝ := (d : ℝ) /
    (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
  let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
    (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
  let W := fun z => regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
    regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (max (4 * c z) (2 * H * r / A))
  let I := ∫⁻ z in ball x (35 * A * r), ENNReal.ofReal (W z) ∂μ
  let Z := ENNReal.ofReal ((Kfit * (2 * A ^ 2 * r ^ 2)) /
    ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) * I
  have hA0 : 0 < A := by linarith only [hA]
  have hArsmall : A * r ≤ 1 / 1000 := hAr.le.trans (by norm_num [H])
  have hArraw : A * r < (1 / H) / 2 := by
    simpa only [div_div, mul_comm H 2] using hAr
  have hKfit : 0 ≤ Kfit := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hden : 0 < (3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ)) :=
      sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 3)
        (by norm_num : (3 : ℝ) < 4) (neg_neg_of_pos hd'))
    dsimp only [Kfit, Cd]
    positivity
  apply coherenceError_sq_le_of_common_small_fit_comparison
    hF hΔ (ball_subset_ball (by norm_num) hx)
    hr hcr hA hAmax hε₀ hC.le Z
  intro e he heε hZ y hy s hl hh
  have hs : 0 < s := (div_pos hr hA0).trans ((le_max_right _ _).trans_lt hl)
  have hcs : c y ≤ s := (le_max_left _ _).trans hl.le
  have hslow : r / A < s := (le_max_right _ _).trans_lt hl
  have hsr : s < A * r := hh.trans_le (min_le_left _ _)
  obtain ⟨p, _hp, hpy, _hp34, _hcp, _hwindow, hlocal⟩ :=
    hcompare D hF hreg hα b hb x y r s A hx hr hcr hA hAmax hArsmall
      hmargin hy.1 hl hh
  have hfit := lintegral_pair_retained_gram_planes_le_of_measure
    (hu := hw) (k := k) (g := g) (ε := ε) (M := M)
    P₀ L hfine μ hd hε x y p r s A 32 (by norm_num)
      hr hs hA hAmax hArraw hcr hcs hsr hy.1 hpy
  have hdrop := lintegral_weighted_gram_drops_le_common_kernel_of_cutoff
    hstationary hF μ ha (ball_subset_ball (by norm_num) hx) hr hs hA hAmax hAr.le
      hcr hcs hy.1 hslow hsr hpy
  have hcombined : (∫⁻ z in ball p (32 * s), ENNReal.ofReal
      (infDist z (Ln x r : Set (EuclideanSpace ℝ (Fin d))) ^ 2 +
        infDist z (Ln y s : Set (EuclideanSpace ℝ (Fin d))) ^ 2) ∂μ) ≤
      ENNReal.ofReal (Kfit * (2 * A ^ 2 * r ^ 2)) * I := by
    calc
      _ ≤ ENNReal.ofReal Kfit * _ := hfit
      _ ≤ ENNReal.ofReal Kfit * (ENNReal.ofReal (2 * A ^ 2 * r ^ 2) * I) :=
        mul_le_mul' le_rfl hdrop
      _ = _ := by
        rw [ENNReal.ofReal_mul hKfit]
        ac_rfl
  have hsmallfit := gram_sampling_fit_le_of_common_kernel_le k hr hA0 hslow.le
    _ I hcombined hZ
  exact hlocal e he heε hsmallfit

/-- The original actual coherence window, with its exact public type. -/
theorem exists_constants_gram_actual_limit_coherence_sq_le_common_kernel_restrict_ball
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      ∀ (b : ℝ), b ≤ 3 / 4 →
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict
          (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) b)
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r A : ℝ),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (9 / 16) → 0 < r → c x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r < 1 / (2 * H) →
      dist x 0 + 35 * A * r ≤ b →
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let W := fun z => regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z)
          (max (4 * c z) (2 * H * r / A))
      let Z := ENNReal.ofReal
        ((Kfit * (2 * A ^ 2 * r ^ 2)) /
          ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) *
            ∫⁻ z in ball x (35 * A * r), ENNReal.ofReal (W z) ∂μ
      Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2 ≤
        ENNReal.ofReal (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * Z := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, hcoherence⟩ :=
    exists_constants_gram_actual_limit_coherence_sq_le_common_kernel_outer
      d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hfine M₁ M₂ Δ hF D hreg hα b hb x r A hx hr hcr hA hAmax hAr hmargin
  exact hcoherence n u o hu a P₀ g ε M hstationary ha hε L hfine hF D hreg hα
    b (hb.trans (by norm_num)) x r A (ball_subset_ball (by norm_num) hx)
      hr hcr hA hAmax hAr hmargin

/-- The original quarter-base, half-carrier pointwise coherence contract. -/
theorem exists_constants_gram_actual_limit_coherence_sq_le_common_kernel
    (d k : ℕ) (hd : 0 < d) :
    ∃ δ₀ ε₀ C : ℝ, 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < C ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (g ε M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → 0 < ε →
      let H : ℝ := (10 : ℝ) ^ 16
      let hw := fun j => (hu j).compAddSmul a two_ne_zero
      let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      ∀ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → r < 1 / H → cv x ≤ r →
        let q := if cv x < r then r else min (3 * r / 2) ((r + 1 / H) / 2)
        ∃ (z : EuclideanSpace ℝ (Fin d))
          (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
          windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε M z q ∧ dist z x < q / 2 ∧ q ≤ 3 * r / 2 ∧
          Module.finrank ℝ P = k ∧
          (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
            (∫ y in ball z (H * r), weakTangentialEnergyDensity hw P y) ≤
              ∫ y in ball z (H * r), weakTangentialEnergyDensity hw Q y) ∧
          w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z (H * r) < 7 * g ∧
          ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (H * r) ^ 2 * g / ε ∧
          w ∈ ball x r ∧
          (∀ y ∈ ball z (H * r / 2),
            (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                (24 * ((k : ℝ) + 1))) *
              (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                (H * r / 2) ^ 2) ≤
              ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                (regularizedDirichletEnergy hw y (4 * (H * r / 2)) -
                  regularizedDirichletEnergy hw y (H * r / 2))) ∧
          L x r = AffineSubspace.mk' w P) →
      let c := fun z => cv ((2 : ℝ) • z) / 2
      let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ {M₁ M₂ Δ : ℝ≥0} (hF : IsReifenbergSubspaceFamily k Δ c Ln)
        (D : Reifenberg.CutoffData c M₁ M₂),
      let M' : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
      let k₀ : ℝ≥0 := 4 * (1 + 3 * M')
      let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M') * B + 24 * k₀ + 4
      let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
      let B₂ := F (F B₀)
      B₂ * Δ ≤ 1 / 100000 →
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ δ₀ →
      let μ := (Measure.sphericalHausdorffMeasure k :
        Measure (EuclideanSpace ℝ (Fin d))).restrict
          (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r A : ℝ),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) → 0 < r → c x ≤ r →
      10 ≤ A → A ≤ (10 : ℝ) ^ 13 → A * r < 1 / (2 * H) →
      let Cd : ℝ := (d : ℝ) /
        (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
      let Kfit := 6 * ((k : ℝ) + 1) * Cd * H ^ 2 /
        (ε * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
      let W := fun z => regularizedDirichletEnergy hu (a + (4 : ℝ) • z) (8 * H * A * r) -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z)
          (max (4 * c z) (2 * H * r / A))
      let Z := ENNReal.ofReal
        ((Kfit * (2 * A ^ 2 * r ^ 2)) /
          ((1 / 200 : ℝ) ^ k * (32 * (r / A)) ^ (k + 2))) *
            ∫⁻ z in ball x (35 * A * r), ENNReal.ofReal (W z) ∂μ
      Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln x r A ^ 2 ≤
        ENNReal.ofReal (max (4 * C ^ 2 * A ^ 2) (16 * (Δ : ℝ) ^ 2 / ε₀ ^ 2)) * Z := by
  obtain ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, h⟩ :=
    exists_constants_gram_actual_limit_coherence_sq_le_common_kernel_restrict_ball d k hd
  refine ⟨δ₀, ε₀, C, hδ₀, hε₀, hC, ?_⟩
  intro n u o hu a P₀ g ε M hstationary ha hε
  dsimp only
  intro L hfine M₁ M₂ Δ hF D hreg hα x r A hx hr hcr hA hAmax hAr
  have hx0 : dist x 0 < (1 / 4 : ℝ) := hx
  have hArsmall : A * r ≤ (1 / 1000 : ℝ) := hAr.le.trans (by norm_num)
  have hmargin : dist x 0 + 35 * A * r ≤ (1 / 2 : ℝ) := by
    linarith only [hx0, hArsmall]
  exact h n u o hu a P₀ g ε M hstationary ha hε L hfine hF D hreg hα
    (1 / 2) (by norm_num) x r A (ball_subset_ball (by norm_num) hx)
    hr hcr hA hAmax hAr hmargin

end DeGiorgi
end
