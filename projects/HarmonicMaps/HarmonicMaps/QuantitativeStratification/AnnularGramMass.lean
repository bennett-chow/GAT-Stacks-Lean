/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularParameters
import HarmonicMaps.Geometry.Reifenberg.FixedThresholdMass
import HarmonicMaps.Geometry.Reifenberg.FiniteImageMassInduction

import HarmonicMaps.QuantitativeStratification.FinitePrefixHarmonic

import HarmonicMaps.QuantitativeStratification.AnnularGramDini

import HarmonicMaps.Geometry.Reifenberg.FiniteImageLimitMass

import Mathlib.Data.Finset.Lattice.Fold

import HarmonicMaps.Geometry.Reifenberg.Parametrization

import HarmonicMaps.Geometry.Reifenberg.ParametrizationHolder

/-!
# Uniform local mass for the actual joint annular Gram family

The cutoff budgets precede every tolerance, and one call of the joint producer
supplies the family used throughout the induction and limiting argument.
Source: working revision2026-10-26-v98, Chapter9,
`p:annular_decomp:gram_uniform_finite_mass` and
`c:annular_decomp:gram_actual_limit_mass`.
-/

/-!
# The same joint envelope certificates give actual prefix pinching

Private application of the normalized finite-prefix transfer.
The input certificate is the actual joint producer's limit certificate with its
minimum cutoff. The global envelope Lipschitz estimate, the raw coarse planes,
and the literal half normalization derive the transfer inputs. No second family,
new baseline, upper-mass premise, or integrated-coherence bound is introduced.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

private theorem physical_envelope_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cv : E → ℝ) (hcv : LipschitzWith 2 cv) (a : E) :
    LipschitzWith 2 (fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh := hcv.dist_le_mul ((1 / 2 : ℝ) • (x - a))
    ((1 / 2 : ℝ) • (y - a))
  rw [dist_smul₀, dist_sub_right] at hh
  norm_num only [Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), NNReal.coe_ofNat] at hh ⊢
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Real.dist_eq] at hh
  linarith only [hh]

private theorem gram_prefix_pinching_of_joint_envelope_certificates
    {d n k : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {o a : EuclideanSpace ℝ (Fin d)}
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)}
    (hstationary : IsDomainStationary hu) (ha : a ∈ ball o 1)
    {Λ δann εann ζ : ℝ}
    (henergy : (∫ z in ball o 20, weakEnergyDensity hu z) ≤ Λ)
    (hεann : 0 < εann)
    (hδann : δann ≤ (εann / (2 : ℝ) ^ (d + 1)) / 4)
    (cv : EuclideanSpace ℝ (Fin d) → ℝ) (hcv : LipschitzWith 2 cv)
    (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hback : ∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace)
    {M₁ M₂ Δ : ℝ≥0}
    (hF : IsReifenbergSubspaceFamily k Δ (fun z => cv ((2 : ℝ) • z) / 2)
      (fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
    (D : Reifenberg.CutoffData (fun z => cv ((2 : ℝ) • z) / 2) M₁ M₂)
    (hsmall : Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000) :
    let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
    let cp := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
    let ρ := fun x => min (cp x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
    (∀ x ∈ K ∩ ball a 4,
      cp x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
      (0 < cp x → regularizedDirichletEnergy hu x 8 -
        regularizedDirichletEnergy hu x (ρ x) ≤ ζ) ∧
      (cp x = 0 → ∃ l : ℝ,
        Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 l) ∧
          regularizedDirichletEnergy hu x 8 - l ≤ ζ) ∧
      ∀ t : ℝ, ρ x < t → t ≤ 4 →
        IsQuantitativelySymmetric hu k δann x t ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) εann x t) →
    ∀ N : ℕ, 0 < N →
    ∀ z ∈ D.finiteImage hF (N + 1) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (15 / 16),
      let q := 4 * max (cv ((2 : ℝ) • z) / 2) (2 * (1 / 1000 : ℝ) ^ N)
      let Lloss := (2 + 2 * (2 : ℝ) ^ (1 - (d : ℝ))) * Λ *
        (Reifenberg.graphBound M₁ M₂ : ℝ) / 999
      0 < q ∧ q ≤ 1 ∧
      0 ≤ regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) q ∧
      regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) q ≤ ζ + Lloss * Δ := by
  dsimp only
  intro hcert N hN z hz
  let c := fun z => cv ((2 : ℝ) • z) / 2
  let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let Pn := P₀.toAffineSubspace.map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
  let cp := fun x => 4 * c ((1 / 4 : ℝ) • (x - a))
  have hcp (x : EuclideanSpace ℝ (Fin d)) :
      cp x = 2 * cv ((1 / 2 : ℝ) • (x - a)) := by
    dsimp only [cp, c]
    rw [smul_smul, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    ring
  have hLip : LipschitzWith 2 cp := by
    convert physical_envelope_lipschitz cv hcv a using 1
    funext x
    exact hcp x
  have hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → Ln 0 s = Pn := by
    intro s hs _hs
    change (L ((2 : ℝ) • (0 : EuclideanSpace ℝ (Fin d))) (2 * s)).map _ = Pn
    rw [smul_zero, hback 0 (2 * s) (by linarith only [hs])]
  have hcut : ∀ x ∈ K ∩ ball a 4, cp x ≤ 1 / 2 := by
    intro x hx
    rw [hcp]
    exact (hcert x hx).1.trans (by norm_num)
  have hpos : ∀ x ∈ K ∩ ball a 4, 0 < cp x →
      regularizedDirichletEnergy hu x 8 -
        regularizedDirichletEnergy hu x (cp x / 100) ≤ ζ := by
    intro x hx hcx
    have hxdata := hcert x hx
    have hp := hxdata.2.1 (by rwa [← hcp])
    rw [min_eq_left hxdata.1] at hp
    simpa only [← hcp] using hp
  have hzero : ∀ x ∈ K ∩ ball a 4, cp x = 0 →
      ∃ l : ℝ, Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 l) ∧
        regularizedDirichletEnergy hu x 8 - l ≤ ζ := by
    intro x hx hcx
    exact (hcert x hx).2.2.1 (by rwa [← hcp])
  have hsym : ∀ x ∈ K ∩ ball a 4, ∀ t : ℝ, cp x / 100 < t → t ≤ 4 →
      IsQuantitativelySymmetric hu k δann x t ∧
        ¬ IsQuantitativelySymmetric hu (k + 1) εann x t := by
    intro x hx t ht ht4
    have hxdata := hcert x hx
    apply hxdata.2.2.2 t _ ht4
    rw [min_eq_left hxdata.1]
    simpa only [← hcp] using ht
  have hp := hstationary.symmetry_pinching_on_normalized_canonical_prefix_in_ball
    D hF hsmall Pn hcoarse N hN (15 / 16) (by norm_num) ha henergy hεann hδann
      hLip hcut hpos hzero hsym z hz
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
  have hd := hp.2.2.2.1
  convert hd using 1
  simp only [NNReal.coe_mul]
  ring

end DeGiorgi
end

/-!
# Private finite-rank allocation for one annular family

Extract the actual restoration witnesses from
`exists_pos_budgets_finiteImage_mass_le_of_integrated_coherence` first and keep
its mass conclusion in scope. The last lemma only shrinks its two positive
budgets; it neither replaces that witness nor assumes a mass conclusion.

The source energy enters the supplied loss coefficient, not this scalar
allocation. All choices here precede the map, selected family and stage.
-/

open scoped NNReal
noncomputable section
namespace DeGiorgi

private theorem annular_rank_coefficient_sum (d : ℕ)
    (p : Fin (d + 1) → ℝ) (hp : ∀ i, 0 ≤ p i) :
    let P := 1 + ∑ i, p i
    0 < P ∧ ∀ i, p i ≤ P := by
  have hsum : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => hp i)
  constructor
  · linarith only [hsum]
  · intro i
    have hi : p i ≤ ∑ j, p j :=
      Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    linarith only [hi]

private theorem annular_rank_polynomial_le
    {p P Q Lloss ζ Δ : ℝ} (hp : p ≤ P)
    (hLloss : 0 ≤ Lloss) (hζ : 0 ≤ ζ) (hΔ : 0 ≤ Δ) :
    p * ζ + p * Lloss * Δ + Q * Δ ^ 2 ≤
      P * ζ + P * Lloss * Δ + Q * Δ ^ 2 := by
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hp hζ)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp hLloss) hΔ)) le_rfl

private theorem annular_uniform_positive_caps
    (d : ℕ) (M₁ M₂ : ℝ≥0)
    (δclip : Fin (d + 1) → ℝ) (hclip : ∀ i, 0 < δclip i)
    {Δ₀ ζ₀ δrequest εann ζrequest : ℝ}
    (hΔ₀ : 0 < Δ₀) (hζ₀ : 0 < ζ₀) (hδrequest : 0 < δrequest)
    (hεann : 0 < εann) (hζrequest : 0 < ζrequest) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
    let B₂ := F (F B₀)
    let W := 33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4
    ∃ Δcap δann ζ : ℝ,
      0 < Δcap ∧ Δcap ≤ Δ₀ ∧ Δcap ≤ 1 / 4 ∧
      (∀ i, W * Δcap ≤ δclip i) ∧
      0 < δann ∧ δann ≤ δrequest ∧ δann ≤ εann / 2 ^ (d + 3) ∧
      0 < ζ ∧ ζ ≤ ζ₀ ∧ ζ ≤ ζrequest ∧
      ∀ Δ : ℝ≥0,
        ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200) →
        B₂ * Δ ≤ 1 / 100000 ∧ (Δ : ℝ) ≤ Δcap ∧
        (Δ : ℝ) ≤ Δ₀ ∧ (Δ : ℝ) ≤ 1 / 4 ∧
        ∀ i, W * Δ ≤ δclip i := by
  classical
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
  let B₂ := F (F B₀)
  let W := 33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4
  have hB₂ : (0 : ℝ) < B₂ := by
    dsimp only [B₂, F, B₀, k₀, M]
    positivity
  have hW : 0 < W := by
    dsimp only [W]
    positivity
  let β := (Finset.univ : Finset (Fin (d + 1))).inf'
    Finset.univ_nonempty (fun i => δclip i / W)
  have hβ : 0 < β :=
    (Finset.lt_inf'_iff _).mpr (fun i _ => div_pos (hclip i) hW)
  let Δcap := min Δ₀ (min (1 / 4 : ℝ) β)
  have hcap : 0 < Δcap := lt_min hΔ₀ (lt_min (by norm_num) hβ)
  have hcap₀ : Δcap ≤ Δ₀ := min_le_left _ _
  have hcap₄ : Δcap ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hcapβ : Δcap ≤ β := (min_le_right _ _).trans (min_le_right _ _)
  have hcapclip (i : Fin (d + 1)) : W * Δcap ≤ δclip i := by
    have hβi : β ≤ δclip i / W :=
      Finset.inf'_le (fun j => δclip j / W) (Finset.mem_univ i)
    have hi := (le_div_iff₀ hW).mp (hcapβ.trans hβi)
    simpa only [mul_comm] using hi
  let δann := min δrequest
    (min (εann / 2 ^ (d + 3)) (200 * (B₂ : ℝ) * Δcap))
  have hδann : 0 < δann := by
    apply lt_min hδrequest
    exact lt_min (div_pos hεann (by positivity)) (by positivity)
  have hδrequest' : δann ≤ δrequest := min_le_left _ _
  have hδsym : δann ≤ εann / 2 ^ (d + 3) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδcap : δann ≤ 200 * (B₂ : ℝ) * Δcap :=
    (min_le_right _ _).trans (min_le_right _ _)
  let ζ := min ζ₀ ζrequest / 2
  have hζ : 0 < ζ := div_pos (lt_min hζ₀ hζrequest) (by norm_num)
  have hζmin : ζ ≤ min ζ₀ ζrequest := by
    dsimp only [ζ]
    linarith only [(lt_min hζ₀ hζrequest).le]
  have hζ₀' : ζ ≤ ζ₀ := hζmin.trans (min_le_left _ _)
  have hζrequest' : ζ ≤ ζrequest := hζmin.trans (min_le_right _ _)
  refine ⟨Δcap, δann, ζ, hcap, hcap₀, hcap₄, hcapclip,
    hδann, hδrequest', hδsym, hζ, hζ₀', hζrequest', ?_⟩
  intro Δ hbudget
  have hregReal : ((B₂ * Δ : ℝ≥0) : ℝ) ≤ (1 / 100000 : ℝ) :=
    hbudget.trans (min_le_left _ _)
  have hreg : B₂ * Δ ≤ 1 / 100000 := by exact_mod_cast hregReal
  have hsmall : (B₂ : ℝ) * (Δ : ℝ) ≤ δann / 200 := by
    simpa only [NNReal.coe_mul] using hbudget.trans (min_le_right _ _)
  have hmul : (B₂ : ℝ) * (Δ : ℝ) ≤ (B₂ : ℝ) * Δcap := by
    linarith only [hsmall, hδcap]
  have hΔcap : (Δ : ℝ) ≤ Δcap := (mul_le_mul_iff_right₀ hB₂).mp hmul
  refine ⟨hreg, hΔcap, hΔcap.trans hcap₀, hΔcap.trans hcap₄, ?_⟩
  intro i
  exact (mul_le_mul_of_nonneg_left hΔcap hW.le).trans (hcapclip i)

end DeGiorgi
end

/-!
# One Gram family with uniform interior finite-stage mass

The cutoff bounds precede every tolerance. One call of the fixed-budget joint
producer supplies the family used by every stage. Its actual prefix pinching
and the derived boundary-small Dini polynomial supply restoration; the actual
finite-image induction supplies the uniform bound. The retained geometry,
energy, symmetry and approximation tuple is unchanged except that the desired
mass conclusion is prepended. No limiting mass or full annular theorem is
asserted here.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- Fixed dimension-only cutoff budgets admit one selected Gram family with
the boundary-admissible mass bound inside B(0,25/32) at every actual finite stage,
together with
the full existing joint geometry, energy, symmetry and approximation output. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_outer_interior_mass_with_plane_bounds
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ : ℝ}, 0 < δann → 0 < εann → 0 < ζ →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
        (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
          2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
            (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
            ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
              ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
        (∀ m : ℕ, 2 ≤ m →
          ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
          ∀ r : ℝ, 0 < r →
            r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         have B₁ := F B₀
         have B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) ∧
          ∀ r : ℝ, ρ x < r → r ≤ 4 →
            IsQuantitativelySymmetric hu k δann x r ∧
              ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
              ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                  ENNReal.ofReal (δann * r) := by
  classical
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_energy_symmetry_with_plane_bounds d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  dsimp only
  let A : ℝ := (10 : ℝ) ^ 13
  let H : ℝ := (10 : ℝ) ^ 16
  let θ : ℝ := 1 / (16 * (1 + 70 * A))
  have hA : 10 ≤ A := by norm_num [A]
  have hθ : 0 < θ := by dsimp only [θ, A]; positivity
  have hθ8 : θ ≤ 1 / 8 := by norm_num [θ, A]
  have hθ1 : θ ≤ 1 := hθ8.trans (by norm_num)
  have hθeq : 16 * (1 + 70 * A) * θ = 1 := by
    dsimp only [θ]
    rw [mul_one_div, div_self (by positivity : 16 * (1 + 70 * A) ≠ 0)]
  let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
  let εmid := F * εann
  let ε₀ := (2 : ℝ) ^ (d + 1) * εmid
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀, εmid, F]; positivity
  let Kθ : ℝ≥0 := ⟨(1 + 8 / θ) ^ d, by positivity⟩
  let Crough : ℝ≥0 := 2 * (8 : ℝ≥0) ^ d * Kθ
  let Bhat : ℝ := ((1 + 8 / θ) ^ d) * (Crough : ℝ)
  let Lloss := (2 + 2 * (2 : ℝ) ^ (1 - (d : ℝ))) * Λ *
    (Reifenberg.graphBound M₁ M₂ : ℝ) / 999
  have hLloss : 0 ≤ Lloss := by dsimp only [Lloss]; positivity
  choose δclip εclip Cclip hδclip _hεclip _hCclip hroughParameters using
    fun i : Fin (d + 1) =>
      exists_constants_gram_prefix_local_dini_le_of_boundary_growth_with_sampling_window d i.val hd
  let Cd : ℝ := (d : ℝ) /
    (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))
  let Kfit : Fin (d + 1) → ℝ := fun i =>
    6 * ((i.val : ℝ) + 1) * Cd * H ^ 2 /
      (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2))
  let Kbar : Fin (d + 1) → ℝ := fun i =>
    (2 * Kfit i * A ^ 2) / ((1 / 200 : ℝ) ^ i.val * (32 / A) ^ (i.val + 2))
  let rawP : Fin (d + 1) → ℝ := fun i =>
    (max (4 * Cclip i ^ 2 * A ^ 2) (16 / εclip i ^ 2) * Kbar i) *
      Bhat ^ 2 * (35 * A) ^ i.val * (1 + 70 * A) ^ i.val *
        (2 * Real.log (4 * A ^ 2))
  let p : Fin (d + 1) → ℝ := fun i => max (rawP i) 0
  let P := 1 + ∑ i, p i
  let Q := (16 * Real.log (2 * A ^ 2)) * Bhat
  have hp : ∀ i, 0 ≤ p i := fun i => le_max_right _ _
  obtain ⟨hP, hpP⟩ := annular_rank_coefficient_sum d p hp
  have hQ : 0 ≤ Q := by
    have hlog : 0 ≤ Real.log (2 * A ^ 2) := Real.log_nonneg (by norm_num [A])
    dsimp only [Q, Bhat]
    positivity
  obtain ⟨Δ₀, hΔ₀, ζ₀, hζ₀, hmass⟩ :=
    Reifenberg.exists_pos_budgets_finiteImage_mass_le_of_integrated_coherence
      (E := EuclideanSpace ℝ (Fin d)) M₁ M₂ d hP hQ hLloss
  obtain ⟨Δcap, δsmall, ζsmall, _hΔcap, _hΔcap₀, _hΔcap₄, _hΔclip,
      hδsmall, hδrequested, hδtransfer, hζsmall, hζsmall₀, hζrequested, hcaps⟩ :=
    annular_uniform_positive_caps d M₁ M₂ δclip hδclip
      hΔ₀ hζ₀ hδann hεann hζ
  obtain ⟨g, η, h, hg, hη, hh, hproduce⟩ :=
    hparameters Λ hΛ hδsmall hεann hζsmall
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  obtain ⟨L, hF, D, halpha, hplane, hsmall, hreg, h8, hback, hfine, hcert⟩ :=
    hproduce n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  let hw := fun j => (hu j).compAddSmul a two_ne_zero
  let cv := witnessRadiusEnvelope (1 / 2) (1 / H)
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let Δ := Real.toNNReal (A *
    (40000 * Real.sqrt ((8 * A) ^ d * (7 * g) / ε₀) +
      16 * H * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
  let c := fun z => cv ((2 : ℝ) • z) / 2
  let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let Pcoarse := P₀.toAffineSubspace.map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let rank : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk.le⟩
  obtain ⟨hregNN, _hΔcapped, hΔ₀', _hΔ₄, hΔclipped⟩ := hcaps Δ hreg
  have hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → Ln 0 s = Pcoarse := by
    intro s hs _hs2
    change (L ((2 : ℝ) • (0 : EuclideanSpace ℝ (Fin d))) (2 * s)).map _ = Pcoarse
    rw [smul_zero, hback 0 (2 * s) (by linarith only [hs])]
  have hcv : LipschitzWith 2 cv := by
    have hhcv : LipschitzWith ((1 / 2 : ℝ≥0)⁻¹) cv :=
      lipschitzWith_witnessRadiusEnvelope (1 / 2) (1 / H)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
    rw [show (1 / 2 : ℝ≥0)⁻¹ = 2 by norm_num] at hhcv
    exact hhcv
  have hδtransfer' : δsmall ≤ (εann / (2 : ℝ) ^ (d + 1)) / 4 := by
    have hden : (2 : ℝ) ^ (d + 3) = 2 ^ (d + 1) * 4 := by
      rw [show d + 3 = (d + 1) + 2 by omega, pow_add]
      norm_num
    simpa only [hden, div_div] using hδtransfer
  have hprefix := gram_prefix_pinching_of_joint_envelope_certificates
    hstationary ha henergy hεann hδtransfer' cv hcv P₀ L hback hF D hsmall
    (by
      intro x hx
      have hxdata := hcert x hx
      refine ⟨hxdata.2.1, ?_, ?_, ?_⟩
      · intro hcx
        exact (hxdata.2.2.1 hcx).2.le
      · intro hcx
        obtain ⟨l, _hl, hlim, _hgap0, hgap⟩ := hxdata.2.2.2.1 hcx
        exact ⟨l, hlim, hgap.le⟩
      · intro r hr hr4
        exact ⟨(hxdata.2.2.2.2 r hr hr4).1, (hxdata.2.2.2.2 r hr hr4).2.1⟩)
  have hfinite : ∀ m : ℕ, 2 ≤ m →
      ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
      ∀ r : ℝ, 0 < r → r ≤ θ * (25 / 32 - ‖x‖) →
      (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
        (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k) := by
    have hind := D.finiteImage_mass_bound_of_local_improvement_in_ball
      hF hregNN (13 / 16) hθ hθ8
    have hresult := hind (by
      intro m hm hrough x hx r hr hrad
      let e : ℝ := ((Reifenberg.graphBound M₁ M₂ * Δ : ℝ≥0) : ℝ)
      let qstage : ℝ := 13 / 16 - e *
        ∑ j ∈ Finset.Ico 2 m, 2 * (1 / 1000 : ℝ) ^ j
      change r ≤ θ * (qstage - ‖x‖) at hrad
      have hqstage : qstage ≤ 13 / 16 := by
        dsimp only [qstage]
        exact sub_le_self _ (by positivity)
      have hmargin : 16 * (1 + 70 * A) * r ≤ qstage - ‖x‖ := by
        have ht := mul_le_mul_of_nonneg_left hrad
          (by positivity : 0 ≤ 16 * (1 + 70 * A))
        rwa [← mul_assoc, hθeq, one_mul] at ht
      have hradial : r ≤ qstage - ‖x‖ := by
        have hfactor : 1 ≤ 16 * (1 + 70 * A) := by linarith only [hA]
        exact (by nlinarith only [hr, hfactor] :
          r ≤ 16 * (1 + 70 * A) * r).trans hmargin
      have hball : ball x r ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        intro y hy
        have hnorm : ‖y‖ ≤ dist y x + ‖x‖ := by
          simpa only [dist_zero_right] using dist_triangle y x 0
        have hyd : dist y x < r := hy
        rw [mem_ball, dist_zero_right]
        linarith only [hnorm, hyd, hradial, hqstage]
      have hstage : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      have hCrough : (8 : ℝ≥0∞) ^ k *
          ENNReal.ofReal ((1 + 8 / θ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) * 2 ≤
          (Crough : ℝ≥0∞) := by
        have hpow : (8 : ℝ≥0) ^ k ≤ 8 ^ d := pow_le_pow_right₀ (by norm_num) hk.le
        have hreal : (8 : ℝ≥0) ^ k * Kθ * 2 ≤ Crough := by
          calc
            _ ≤ (8 : ℝ≥0) ^ d * Kθ * 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpow (show (0 : ℝ≥0) ≤ Kθ from zero_le))
                (by norm_num)
            _ = Crough := by dsimp only [Crough]; ring
        have hcast : ((8 : ℝ≥0∞) ^ k * (Kθ : ℝ≥0∞)) * 2 ≤ (Crough : ℝ≥0∞) := by
          exact_mod_cast hreal
        have hKθ : ENNReal.ofReal ((1 + 8 / θ) ^ d) = (Kθ : ℝ≥0∞) := by
          change ENNReal.ofReal (Kθ : ℝ) = (Kθ : ℝ≥0∞)
          exact ENNReal.ofReal_coe_nnreal
        simpa only [finrank_euclideanSpace_fin, hKθ] using hcast
      have hrough' : ∀ y ∈ D.finiteImage hF (m - 1 + 1), ‖y‖ < qstage →
          ∀ t : ℝ, 0 < t → t ≤ θ * (qstage - ‖y‖) →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF (m - 1 + 1) ∩ ball y t) ≤
              (Crough : ℝ≥0∞) * ENNReal.ofReal (t ^ k) := by
        intro y hy _hyq t ht htm
        rw [hstage] at hy ⊢
        exact (hrough y hy t ht htm).trans
          (mul_le_mul' hCrough le_rfl)
      have hraw := hroughParameters rank n u o hu a P₀ g ε₀ M hstationary ha hε₀
        L hback hfine hF D hregNN (hΔclipped rank) (m - 1) (by omega)
        (13 / 16) (15 / 16) (by norm_num) (by norm_num) (by norm_num)
        x r A qstage θ ζsmall Lloss Crough hr hA (by rfl) hqstage hθ hθ1 hmargin
        hζsmall.le hLloss
        (fun z hz => ((hprefix (m - 1) (by omega) z hz).2.1).trans (by norm_num))
        (fun z hz => (hprefix (m - 1) (by omega) z hz).2.2.2) hrough'
      have hrawJ := hraw.2.2
      have hrawP : rawP rank ≤ P := (le_max_left _ _).trans (hpP rank)
      have hpoly := annular_rank_polynomial_le (Q := Q)
        hrawP hLloss hζsmall.le Δ.coe_nonneg
      have hJ : (∫⁻ y in D.finiteImage hF (m - 1 + 1) ∩ ball x r,
          ∫⁻ s in Icc (max (c y) (2 * (1 / 1000 : ℝ) ^ (m - 1))) (2 * r),
            Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
              (fun z => max (c z) (2 * (1 / 1000 : ℝ) ^ (m - 1))) Ln y s A ^ 2
              ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))
            ∂(Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))) ≤
          ENNReal.ofReal (P * ζsmall + P * Lloss * (Δ : ℝ) + Q * (Δ : ℝ) ^ 2) *
            ENNReal.ofReal r ^ k := by
        apply hrawJ.trans
        apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        exact hpoly
      have hmassing := hmass k hk.le c D Δ ζsmall Ln hF
        hregNN hΔ₀' hζsmall.le hζsmall₀ Pcoarse hcoarse (m - 1) (by omega)
        x (by simpa only [hstage] using hx) r hr hball hJ
      have hbound : (Measure.sphericalHausdorffMeasure k :
          Measure (EuclideanSpace ℝ (Fin d))) (D.finiteImage hF m ∩ ball x r) ≤
          (7 / 4 : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
        simpa only [hstage] using hmassing
      rw [ENNReal.ofReal_pow hr.le]
      have htwo : (7 / 4 : ℝ≥0∞) ≤ 2 := by
        calc
          (7 / 4 : ℝ≥0∞) = ENNReal.ofReal (7 / 4 : ℝ) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
            norm_num
          _ ≤ ENNReal.ofReal (2 : ℝ) := ENNReal.ofReal_le_ofReal (by norm_num)
          _ = 2 := by norm_num
      exact hbound.trans (mul_le_mul' htwo le_rfl)
    )
    intro m hm x hx _hxnorm r hr hrad
    apply (hresult m hm).2.2 x hx r hr
    have hlower := (hresult m hm).1
    rw [show (13 / 16 : ℝ) - 1 / 32 = 25 / 32 by norm_num] at hlower
    exact hrad.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hlower ‖x‖) hθ.le)
  have hregRequested :
      (let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
       let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
       let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
       let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
       let B₂ := F (F B₀)
       ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) := by
    exact hreg.trans (min_le_min le_rfl
      (div_le_div_of_nonneg_right hδrequested (by norm_num)))
  refine ⟨L, hF, D, halpha, hplane.trans_le hδrequested,
    hfinite, hsmall, hregRequested, h8, hback, hfine, ?_⟩
  intro x hx
  obtain ⟨hc0, hcmax, hpositive, hzero, hall⟩ := hcert x hx
  refine ⟨hc0, hcmax, ?_, ?_, ?_⟩
  · intro hcx
    exact ⟨(hpositive hcx).1, (hpositive hcx).2.trans_le hζrequested⟩
  · intro hcx
    obtain ⟨l, hl, hlim, hgap0, hgap⟩ := hzero hcx
    exact ⟨l, hl, hlim, hgap0, hgap.trans_le hζrequested⟩
  · intro r hr hr4
    obtain ⟨hsym, hnonsym, Q, hQnonempty, hQdim, hQapprox⟩ := hall r hr hr4
    have hrpos : 0 < r := hsym.1
    refine ⟨?_, hnonsym, Q, hQnonempty, hQdim, ?_⟩
    · obtain ⟨hrpos, hsource, P, hPdim, hPscore⟩ := hsym
      exact ⟨hrpos, hsource, P, hPdim, hPscore.trans_le hδrequested⟩
    · exact hQapprox.trans_le (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hδrequested hrpos.le))


/-- Forget only the two retained assigned-plane scalar bounds on the same
construction; the original public contract is unchanged. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_outer_interior_mass
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ : ℝ}, 0 < δann → 0 < εann → 0 < ζ →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        (∀ m : ℕ, 2 ≤ m →
          ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
          ∀ r : ℝ, 0 < r →
            r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         have B₁ := F B₀
         have B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) ∧
          ∀ r : ℝ, ρ x < r → r ≤ 4 →
            IsQuantitativelySymmetric hu k δann x r ∧
              ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
              ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                  ENNReal.ofReal (δann * r) := by
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_outer_interior_mass_with_plane_bounds d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  obtain ⟨g, η, h, hg, hη, hh, hfamily⟩ := hparameters Λ hΛ hδann hεann hζ
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  obtain ⟨L, hF, D, _hα, _hplane, hrest⟩ :=
    hfamily n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  exact ⟨L, hF, D, hrest⟩


/-- Restriction of the same outer-interior construction to the original mass window. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_interior_mass
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ : ℝ}, 0 < δann → 0 < εann → 0 < ζ →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        (∀ m : ℕ, 2 ≤ m →
          ∀ x ∈ D.finiteImage hF m, ‖x‖ < (17 / 32 : ℝ) →
          ∀ r : ℝ, 0 < r →
            r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (17 / 32 - ‖x‖) →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         have B₁ := F B₀
         have B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) ∧
          ∀ r : ℝ, ρ x < r → r ≤ 4 →
            IsQuantitativelySymmetric hu k δann x r ∧
              ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
              ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                  ENNReal.ofReal (δann * r) := by
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_outer_interior_mass d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  obtain ⟨g, η, h, hg, hη, hh, hproduce⟩ :=
    hparameters Λ hΛ hδann hεann hζ
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  obtain ⟨L, hF, D, hinterior, hrest⟩ :=
    hproduce n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  refine ⟨L, hF, D, ?_, hrest⟩
  intro m hm x hx hxnorm r hr hrad
  apply hinterior m hm x hx (by linarith only [hxnorm]) r hr
  exact hrad.trans (mul_le_mul_of_nonneg_left (by linarith :
    (17 / 32 : ℝ) - ‖x‖ ≤ 25 / 32 - ‖x‖) (by positivity))


/-- The original fixed half-ball mass contract is a restriction of the same
single-family interior producer. No construction or induction is repeated. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_finite_mass
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ : ℝ}, 0 < δann → 0 < εann → 0 < ζ →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        (∀ m : ℕ, 2 ≤ m →
          ∀ x ∈ D.finiteImage hF m,
            x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
          ∀ r : ℝ, 0 < r →
            r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 32 →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         have B₁ := F B₀
         have B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) ∧
          ∀ r : ℝ, ρ x < r → r ≤ 4 →
            IsQuantitativelySymmetric hu k δann x r ∧
              ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
              ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                  ENNReal.ofReal (δann * r) := by
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_interior_mass d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  obtain ⟨g, η, h, hg, hη, hh, hproduce⟩ :=
    hparameters Λ hΛ hδann hεann hζ
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  obtain ⟨L, hF, D, hinterior, hrest⟩ :=
    hproduce n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  refine ⟨L, hF, D, ?_, hrest⟩
  intro m hm x hx hxhalf r hr hrad
  let θ : ℝ := 1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hxnorm : ‖x‖ < (1 / 2 : ℝ) := by
    simpa only [mem_ball, dist_zero_right] using hxhalf
  have hxinner : ‖x‖ < (17 / 32 : ℝ) := by linarith only [hxnorm]
  apply hinterior m hm x hx hxinner r hr
  have hmargin : (1 / 32 : ℝ) ≤ 17 / 32 - ‖x‖ := by linarith only [hxnorm]
  calc
    r ≤ θ / 32 := hrad
    _ = θ * (1 / 32) := by ring
    _ ≤ θ * (17 / 32 - ‖x‖) := mul_le_mul_of_nonneg_left hmargin hθ.le

end DeGiorgi
end

/-!
# Rough local mass of the same actual Gram limit

This is a thin consequence of one uniform finite-stage producer. The same
cutoff data, family, seed, finite images and limit are retained, together with
the entire existing harmonic certificate tuple. The conservative factor3200
comes from literal spherical covers, not measure semicontinuity. No limiting
Dini integral, rectifiability or provisional-carrier identification is claimed.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- One selected family has both the actual finite-stage and rough local limit
mass bounds, with all of its original joint harmonic certificates retained. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_finite_and_limit_mass
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ : ℝ}, 0 < δann → 0 < εann → 0 < ζ →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        (∀ x ∈ range (D.limitMap hF),
          x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
          ∀ R : ℝ, 0 < R →
            R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 64 →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (range (D.limitMap hF) ∩ ball x R) ≤
              (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
        (∀ m : ℕ, 2 ≤ m →
          ∀ x ∈ D.finiteImage hF m,
            x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
          ∀ r : ℝ, 0 < r →
            r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 32 →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         have B₁ := F B₀
         have B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) ∧
          ∀ r : ℝ, ρ x < r → r ≤ 4 →
            IsQuantitativelySymmetric hu k δann x r ∧
              ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
              ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                  ENNReal.ofReal (δann * r) := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_finite_mass d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  obtain ⟨g, η, h, hg, hη, hh, hproduce⟩ :=
    hparameters Λ hΛ hδann hεann hζ
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  obtain ⟨L, hF, D, hfinite, hrest⟩ :=
    hproduce n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
  let ε₀ := (2 : ℝ) ^ (d + 1) * (F * εann)
  let Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
    (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
      16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
  let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let Pcoarse := P₀.toAffineSubspace.map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  have hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → Ln 0 s = Pcoarse := by
    intro s hs _hs2
    change (L ((2 : ℝ) • (0 : EuclideanSpace ℝ (Fin d))) (2 * s)).map _ = Pcoarse
    rw [smul_zero, hrest.2.2.2.1 0 (2 * s) (by linarith only [hs])]
  have hreg :
      (let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
       let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
       let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
       let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
       let B₂ := F (F B₀)
       B₂ * Δ ≤ 1 / 100000) := by
    have hhreg := hrest.2.1.trans (min_le_left _ _)
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hhreg
  let θ : ℝ := 1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))
  have hθ1 : θ ≤ 1 := by norm_num [θ]
  have hstage : ∀ m : ℕ, 2 ≤ m → ∀ x ∈ D.finiteImage hF m,
      x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
      ∀ r : ℝ, 0 < r → r ≤ θ / 32 →
      (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
        (D.finiteImage hF m ∩ ball x r) ≤
          ((2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
    intro m hm x hx hxhalf r hr hrcap
    simpa only [ENNReal.coe_ofNat, ENNReal.ofReal_pow hr.le] using
      hfinite m hm x hx hxhalf r hr hrcap
  refine ⟨L, hF, D, ?_, hfinite, hrest⟩
  intro x hxrange hxhalf R hR hRcap
  change R ≤ θ / 64 at hRcap
  have hR₀ : 2 * R ≤ θ / 32 := by linarith only [hRcap]
  have hR8 : R ≤ 1 / 8 := by linarith only [hRcap, hθ1]
  exact D.sphericalHausdorffMeasure_limitMap_inter_ball_le_of_uniform_finiteImage_mass
    hF hreg Pcoarse hcoarse 2 hstage hxhalf hxrange hR hR₀ hR8

end DeGiorgi
end

/-!
# Actual joint certificates at the normalized limit cutoff

Private application of the joint certificate. The input is the energy/cutoff
projection of the SAME joint producer's physical limit certificate. The
literal normalized limit point supplies the physical point; no nearest-point
choice, prefix floor, carrier identification, or measure bound is used.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi

private theorem gram_actual_pinching_of_joint_envelope_certificates
    {d n k : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {o a : EuclideanSpace ℝ (Fin d)}
    {hu : ∀ j, MemW1pWitness 2 (fun z => u z j) (ball o 20)}
    (hstationary : IsDomainStationary hu) (ha : a ∈ ball o 1)
    (cv : EuclideanSpace ℝ (Fin d) → ℝ)
    (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    {M₁ M₂ Δ : ℝ≥0}
    (hF : IsReifenbergSubspaceFamily k Δ (fun z => cv ((2 : ℝ) • z) / 2)
      (fun z t => (L ((2 : ℝ) • z) (2 * t)).map
        (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
    (D : Reifenberg.CutoffData (fun z => cv ((2 : ℝ) • z) / 2) M₁ M₂)
    {ζ : ℝ} :
    let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
    let cp := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
    let ρ := fun x => min (cp x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
    (∀ x ∈ K ∩ ball a 4,
      0 ≤ cp x ∧ cp x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
      (0 < cp x →
        0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
          regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
      (cp x = 0 → ∃ density : ℝ, 0 ≤ density ∧
        Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
        0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
          regularizedDirichletEnergy hu x 8 - density < ζ)) →
    ∀ z ∈ range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      let q := 4 * (cv ((2 : ℝ) • z) / 2)
      0 ≤ q ∧ q ≤ 2 ∧
      (0 < q →
        0 ≤ regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
          regularizedDirichletEnergy hu (a + (4 : ℝ) • z) q ∧
        regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 -
          regularizedDirichletEnergy hu (a + (4 : ℝ) • z) q < ζ) ∧
      (q = 0 → ∃ density : ℝ, 0 ≤ density ∧
        Tendsto (regularizedDirichletEnergy hu (a + (4 : ℝ) • z))
          (𝓝[>] 0) (𝓝 density) ∧
        0 ≤ regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 - density ∧
          regularizedDirichletEnergy hu (a + (4 : ℝ) • z) 2 - density < ζ) := by
  dsimp only
  intro hcert z hz
  let y := a + (4 : ℝ) • z
  let q := 4 * (cv ((2 : ℝ) • z) / 2)
  let θ := regularizedDirichletEnergy hu y
  have hcp : 2 * cv ((1 / 2 : ℝ) • (y - a)) = q := by
    dsimp only [y, q]
    rw [add_sub_cancel_left, smul_smul,
      show (1 / 2 : ℝ) * 4 = 2 by norm_num]
    ring
  have hyK : y ∈ range (fun p => a + (4 : ℝ) • D.limitMap hF p) := by
    obtain ⟨p, hp⟩ := hz.1
    exact ⟨p, by simp only [hp, y]⟩
  have hmove : dist y a = 4 * dist z 0 := by
    dsimp only [y]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, dist_zero_right]
    norm_num
  have hz0 : dist z 0 < (1 : ℝ) := hz.2
  have hya : dist y a < 4 := by rw [hmove]; linarith only [hz0]
  have hy4 : y ∈ ball a 4 := hya
  have hydata := hcert y ⟨hyK, hy4⟩
  rw [hcp] at hydata
  obtain ⟨hq0, hqcap, hpositive, hzero⟩ := hydata
  have hq2 : q ≤ 2 := hqcap.trans (by norm_num)
  have hcenter : dist y o < 5 := by
    have ht := dist_triangle y a o
    have ha0 : dist a o < 1 := ha
    linarith only [ht, hya, ha0]
  have hball : ball y 8 ⊆ ball o 20 := by
    apply ball_subset_ball'
    linarith only [hcenter]
  have hmono : MonotoneOn θ (Ioc 0 8) :=
    hstationary.monotoneOn_regularizedDirichletEnergy measurableSet_ball isBounded_ball y hball
  have htwoeight : θ 2 ≤ θ 8 :=
    hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  refine ⟨hq0, hq2, ?_, ?_⟩
  · intro hqpos
    have hqsmall : 0 < q / 100 := by positivity
    have hqq : q / 100 ≤ q := by linarith only [hq0]
    have hsmall8 : q / 100 ≤ 8 := hqq.trans (hq2.trans (by norm_num))
    have hq8 : q ≤ 8 := hq2.trans (by norm_num)
    have hlower : θ (q / 100) ≤ θ q :=
      hmono ⟨hqsmall, hsmall8⟩ ⟨hqpos, hq8⟩ hqq
    have hqmono : θ q ≤ θ 2 :=
      hmono ⟨hqpos, hq8⟩ ⟨by norm_num, by norm_num⟩ hq2
    have hgap := (hpositive hqpos).2
    rw [min_eq_left hqcap] at hgap
    refine ⟨sub_nonneg.mpr hqmono, ?_⟩
    exact (sub_le_sub htwoeight hlower).trans_lt hgap
  · intro hqzero
    obtain ⟨density, hdensity, hlimit, _hgap0, hgap⟩ := hzero hqzero
    have hdensity2 : density ≤ θ 2 := by
      apply le_of_tendsto hlimit
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with t ht
      exact hmono ⟨ht.1, ht.2.le.trans (by norm_num)⟩
        ⟨by norm_num, by norm_num⟩ ht.2.le
    exact ⟨density, hdensity, hlimit, sub_nonneg.mpr hdensity2,
      (sub_le_sub_right htwoeight density).trans_lt hgap⟩

end DeGiorgi
end

/-!
# One harmonic Gram family with locally finite actual Dini integral

The public endpoint calls the actual interior finite-mass producer once.
Its original family, data and complete harmonic certificate are retained.
No integrated coherence or desired mass estimate is an input to this producer.
Source: working revision2026-10-26-v98, Chapter9,
`p:annular_decomp:gram_actual_dini_rectifiability`.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section

namespace Reifenberg.CutoffData

/-- Local Dini finiteness on a larger restricted carrier gives a covering on
an interior ball, using the same actual limit map and measure restriction. -/
private theorem exists_lipschitz_sequence_cover_ball_of_restricted_local_dini
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
    {k : ℕ} {Δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
    (hF : IsReifenbergSubspaceFamily k Δ c L)
    (hsmall : graphBound M₁ M₂ * Δ ≤ 1 / 100000)
    (hquad : 32 * squashDistortionBound M₁ M₂ * Δ ^ 2 ≤ 1)
    (b₀ b : ℝ) (hb₀ : b₀ ≤ 1) (hbb : b₀ ≤ b)
    (hlocal : ∀ (x : E) (R : ℝ), 0 < R → ball x R ⊆ ball (0 : E) b₀ →
      (∫⁻ y in ball x R, ∫⁻ t in Icc (c y) (2 * R),
        coherenceError (ball (0 : E) 1) c L y t ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
            ∂(Measure.sphericalHausdorffMeasure k : Measure E).restrict
              (range (D.limitMap hF) ∩ ball (0 : E) b)) < ∞) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → E,
      (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
      (Measure.sphericalHausdorffMeasure k : Measure E)
        ((range (D.limitMap hF) ∩ ball (0 : E) b₀) \ ⋃ j, range (f j)) = 0 := by
  classical
  let ν : Measure E := Measure.sphericalHausdorffMeasure k
  let S := range (D.limitMap hF) ∩ ball (0 : E) b₀
  let T := range (D.limitMap hF) ∩ ball (0 : E) b
  have hST : S ⊆ T := inter_subset_inter_right _ (ball_subset_ball hbb)
  have hS1 : S ⊆ range (D.limitMap hF) ∩ ball (0 : E) 1 :=
    inter_subset_inter_right _ (ball_subset_ball hb₀)
  have hlocalS : ∀ x ∈ S, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ ball (0 : E) 1 ∧
      (∫⁻ y in ball x ρ, ∫⁻ t in Icc (c y) (2 * ρ),
        coherenceError (ball (0 : E) 1) c L y t ((10 : ℝ) ^ 13) ^ 2
          ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹)) ∂ν.restrict S) < ∞ := by
    intro x hx
    let ρ := (b₀ - dist x 0) / 2
    have hx0 : dist x 0 < b₀ := hx.2
    have hρ : 0 < ρ := by dsimp only [ρ]; linarith only [hx0]
    have hinterior : ball x ρ ⊆ ball (0 : E) b₀ := by
      apply ball_subset_ball'
      dsimp only [ρ]
      linarith only [hx0]
    refine ⟨ρ, hρ, hinterior.trans (ball_subset_ball hb₀), ?_⟩
    exact (lintegral_mono'
      (Measure.restrict_mono_measure (Measure.restrict_mono_set ν hST) (ball x ρ))
        (show (fun y => ∫⁻ t in Icc (c y) (2 * ρ),
          coherenceError (ball (0 : E) 1) c L y t ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))) ≤ _ from le_rfl)).trans_lt
      (hlocal x ρ hρ hinterior)
  obtain ⟨acoord, _ha0, _hnorm, _hemb, _hrange, e, he, _hext⟩ :=
    D.exists_limitMap_euclidean_parametrization hF hsmall
  obtain ⟨f, hLip, _hEq, hcover⟩ :=
    D.exists_lipschitz_sequence_cover_image_subset_ae_of_locally_finite_dini
      hF hsmall hquad acoord e he ν S hS1 hlocalS
  exact ⟨f, hLip, hcover⟩

end Reifenberg.CutoffData

namespace DeGiorgi

/-- Choose the comparison tolerance for all proper ranks before the family.
The existing requested stopping cap then forces the actual geometric error. -/
private theorem exists_rectifiable_request_below
    (d : ℕ) (M₁ M₂ : ℝ≥0)
    (δclip : Fin (d + 1) → ℝ) (hclip : ∀ i, 0 < δclip i)
    {δrequest : ℝ} (hrequest : 0 < δrequest) :
    let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
    let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
    let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
    let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
    let B₂ := F (F B₀)
    let W := 33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4
    ∃ δint : ℝ, 0 < δint ∧ δint ≤ δrequest ∧
      ∀ Δ : ℝ≥0,
        ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δint / 200) →
        B₂ * Δ ≤ 1 / 100000 ∧ (Δ : ℝ) ≤ 1 / 4 ∧
          ∀ i, W * (Δ : ℝ) ≤ δclip i := by
  classical
  let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
  let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
  let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
  let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
  let B₂ := F (F B₀)
  let W := 33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4
  have hB₂ : (0 : ℝ) < B₂ := by dsimp only [B₂, F, B₀, k₀, M]; positivity
  have hW : 0 < W := by dsimp only [W]; positivity
  let β := (Finset.univ : Finset (Fin (d + 1))).inf'
    Finset.univ_nonempty (fun i => δclip i / W)
  have hβ : 0 < β :=
    (Finset.lt_inf'_iff _).mpr (fun i _ => div_pos (hclip i) hW)
  let Δcap := min (1 / 4 : ℝ) β
  have hcap : 0 < Δcap := lt_min (by norm_num) hβ
  have hcapclip (i : Fin (d + 1)) : W * Δcap ≤ δclip i := by
    have hβi : β ≤ δclip i / W :=
      Finset.inf'_le (fun j => δclip j / W) (Finset.mem_univ i)
    have hi := (le_div_iff₀ hW).mp
      ((min_le_right (1 / 4 : ℝ) β).trans hβi)
    simpa only [mul_comm] using hi
  let δint := min δrequest (200 * (B₂ : ℝ) * Δcap)
  have hδint : 0 < δint := lt_min hrequest (by positivity)
  refine ⟨δint, hδint, min_le_left _ _, ?_⟩
  intro Δ hbudget
  have hreg : B₂ * Δ ≤ 1 / 100000 := by
    have hh := hbudget.trans (min_le_left _ _)
    exact_mod_cast hh
  have hsmall : (B₂ : ℝ) * (Δ : ℝ) ≤ δint / 200 := by
    simpa only [NNReal.coe_mul] using hbudget.trans (min_le_right _ _)
  have hδcap : δint ≤ 200 * (B₂ : ℝ) * Δcap := min_le_right _ _
  have hmul : (B₂ : ℝ) * (Δ : ℝ) ≤ (B₂ : ℝ) * Δcap := by
    linarith only [hsmall, hδcap]
  have hΔcap : (Δ : ℝ) ≤ Δcap := (mul_le_mul_iff_right₀ hB₂).mp hmul
  refine ⟨hreg, hΔcap.trans (min_le_left _ _), ?_⟩
  intro i
  exact (mul_le_mul_of_nonneg_left hΔcap hW.le).trans (hcapclip i)

/-- A normalized half-ball covering gives the physical covering in the original
unit ball. This is only Lipschitz transport of an already proved null set. -/
private theorem exists_lipschitz_cover_fourfold_ball
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ}
    (F : X → E) (o a : E) (ha : a ∈ ball o 1) (R : ℝ)
    (hcover : ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → E,
      (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
      (Measure.sphericalHausdorffMeasure k : Measure E)
        ((range F ∩ ball (0 : E) ((R + 1) / 4)) \ ⋃ j, range (f j)) = 0) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → E,
      (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
      (Measure.sphericalHausdorffMeasure k : Measure E)
        ((range (fun p => a + (4 : ℝ) • F p) ∩ ball o R) \ ⋃ j, range (f j)) = 0 := by
  classical
  obtain ⟨f, hLip, hnull⟩ := hcover
  let φ : E → E := fun z => a + (4 : ℝ) • z
  let S := (range F ∩ ball (0 : E) ((R + 1) / 4)) \ ⋃ j, range (f j)
  have hφ : LipschitzWith 4 φ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    dsimp only [φ]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
    norm_num [dist_eq_norm]
  have hraw : Measure.hausdorffMeasure (k : ℝ) S = 0 :=
    (Measure.sphericalHausdorffMeasure_null_iff k S).mp hnull
  have himage : (Measure.sphericalHausdorffMeasure k : Measure E) (φ '' S) = 0 := by
    apply (Measure.sphericalHausdorffMeasure_null_iff k (φ '' S)).mpr
    apply le_antisymm _ zero_le
    simpa only [hraw, mul_zero] using
      hφ.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ k) S
  refine ⟨fun j => φ ∘ f j, ?_, ?_⟩
  · intro j
    obtain ⟨K, hK⟩ := hLip j
    exact ⟨4 * K, hφ.comp hK⟩
  · have hsub :
        ((range (fun p => a + (4 : ℝ) • F p) ∩ ball o R) \
          ⋃ j, range (φ ∘ f j)) ⊆ φ '' S := by
      intro y hy
      obtain ⟨p, hp⟩ := hy.1.1
      have hya : dist y a < R + 1 := by
        have hy0 : dist y o < R := hy.1.2
        have ha0 : dist a o < 1 := ha
        have ht := dist_triangle y o a
        rw [dist_comm o a] at ht
        linarith only [hy0, ha0, ht]
      have hmove : dist y a = 4 * dist (F p) 0 := by
        rw [← hp, dist_eq_norm, add_sub_cancel_left, norm_smul, dist_zero_right]
        norm_num
      have hpball : F p ∈ ball (0 : E) ((R + 1) / 4) := by
        change dist (F p) 0 < (R + 1) / 4
        rw [hmove] at hya
        linarith only [hya]
      refine ⟨F p, ⟨⟨⟨p, rfl⟩, hpball⟩, ?_⟩, hp⟩
      intro hmem
      obtain ⟨j, z, hz⟩ := mem_iUnion.mp hmem
      apply hy.2
      exact mem_iUnion.mpr ⟨j, z, by
        change φ (f j z) = y
        rw [hz]
        exact hp⟩
    exact le_antisymm ((measure_mono hsub).trans_eq himage) zero_le

/-- The original unit-ball transport is an exact restriction. -/
private theorem exists_lipschitz_cover_fourfold_original_ball
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ}
    (F : X → E) (o a : E) (ha : a ∈ ball o 1)
    (hcover : ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → E,
      (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
      (Measure.sphericalHausdorffMeasure k : Measure E)
        ((range F ∩ ball (0 : E) (1 / 2)) \ ⋃ j, range (f j)) = 0) :
    ∃ f : ℕ → EuclideanSpace ℝ (Fin k) → E,
      (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
      (Measure.sphericalHausdorffMeasure k : Measure E)
        ((range (fun p => a + (4 : ℝ) • F p) ∩ ball o 1) \ ⋃ j, range (f j)) = 0 := by
  exact exists_lipschitz_cover_fourfold_ball F o a ha 1
    (by simpa only [show ((1 : ℝ) + 1) / 4 = 1 / 2 by norm_num] using hcover)

/-- One actual harmonic Gram family retains its boundary-sensitive finite-stage
bound and has finite outer collar mass and local Dini finiteness on the three-quarter ball.
Its Lipschitz covering transports to the full original physical radius-two ball. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_rectifiable_full_original_ball
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ : ℝ}, 0 < δann → 0 < εann → 0 < ζ →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
        (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
          2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
            (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
            ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
              ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
        IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
          Measure (EuclideanSpace ℝ (Fin d))).restrict
            (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64))) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
          ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) →
          (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
            Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
              (fun z => cv ((2 : ℝ) • z) / 2)
              (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
              y t ((10 : ℝ) ^ 13) ^ 2
                ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                  ∂(Measure.sphericalHausdorffMeasure k :
                    Measure (EuclideanSpace ℝ (Fin d))).restrict
                      (range (D.limitMap hF) ∩
                        ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64))) < ∞) ∧
        (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
          (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4)) \
              ⋃ j, range (f j)) = 0) ∧
        (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
          (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 2) \
              ⋃ j, range (f j)) = 0) ∧
        (∀ x ∈ range (D.limitMap hF),
          x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
          ∀ R : ℝ, 0 < R →
            R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (range (D.limitMap hF) ∩ ball x R) ≤
              (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
        (∀ m : ℕ, 2 ≤ m →
          ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
          ∀ r : ℝ, 0 < r →
            r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         have B₁ := F B₀
         have B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) ∧
          ∀ r : ℝ, ρ x < r → r ≤ 4 →
            IsQuantitativelySymmetric hu k δann x r ∧
              ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
              ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                  ENNReal.ofReal (δann * r) := by
  classical
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_outer_interior_mass_with_plane_bounds d hd
  choose δclip εclip Cclip hδclip _hεclip _hCclip hDini using
    fun i : Fin (d + 1) => exists_constants_gram_actual_limit_local_dini_le_outer d i hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  obtain ⟨δint, hδint, hδrequested, hcaps⟩ :=
    exists_rectifiable_request_below d M₁ M₂ δclip hδclip hδann
  obtain ⟨g, η, h, hg, hη, hh, hproduce⟩ :=
    hparameters Λ hΛ hδint hεann hζ
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  obtain ⟨L, hF, D, halpha, hplane, hinterior, hsmall, hreg, h8, hback, hfine, hjoint⟩ :=
    hproduce n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
  let ε₀ := (2 : ℝ) ^ (d + 1) * (F * εann)
  let hw := fun j => (hu j).compAddSmul a two_ne_zero
  let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
    (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
      16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
  let c := fun z => cv ((2 : ℝ) • z) / 2
  let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let T := range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64)
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := Measure.sphericalHausdorffMeasure k
  let μ := ν.restrict T
  let θ : ℝ := 1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))
  let i : Fin (d + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  obtain ⟨hregNN, _hΔquarter, hαall⟩ := hcaps Δ hreg
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀, F]; positivity
  have hactual := gram_actual_pinching_of_joint_envelope_certificates
    hstationary ha cv L hF D (fun x hx =>
      ⟨(hjoint x hx).1, (hjoint x hx).2.1,
        (hjoint x hx).2.2.1, (hjoint x hx).2.2.2.1⟩)
  have hactualT (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ T) :=
    hactual z ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
  let Pcoarse := P₀.toAffineSubspace.map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  have hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → Ln 0 s = Pcoarse := by
    intro s hs _hs2
    change (L ((2 : ℝ) • (0 : EuclideanSpace ℝ (Fin d))) (2 * s)).map _ = Pcoarse
    rw [smul_zero, hback 0 (2 * s) (by linarith only [hs])]
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθ1 : θ ≤ 1 := by norm_num [θ]
  have hstage : ∀ m : ℕ, 2 ≤ m → ∀ x ∈ D.finiteImage hF m,
      x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
      ∀ r : ℝ, 0 < r → r ≤ θ / 64 →
      (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
        (D.finiteImage hF m ∩ ball x r) ≤
          ((2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
    intro m hm x hx hxb r hr hrcap
    have hxnorm : ‖x‖ < (49 / 64 : ℝ) := by
      simpa only [mem_ball, dist_zero_right] using hxb
    have hxinterior : ‖x‖ < (25 / 32 : ℝ) := by linarith only [hxnorm]
    have hrmargin : r ≤ θ * (25 / 32 - ‖x‖) := by
      nlinarith only [hθ, hxnorm, hrcap]
    simpa only [ENNReal.coe_ofNat, ENNReal.ofReal_pow hr.le] using
      hinterior m hm x hx hxinterior r hr hrmargin
  have hlimit : ∀ z ∈ range (D.limitMap hF),
      z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
      ∀ t : ℝ, 0 < t → t ≤ θ / 128 →
      (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
        (range (D.limitMap hF) ∩ ball z t) ≤
          (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * t) ^ k := by
    intro z hz hzb t ht htcap
    have htr₀ : 2 * t ≤ θ / 64 := by linarith only [htcap]
    have ht8 : t ≤ 1 / 8 := by linarith only [htcap, hθ1]
    exact
      D.sphericalHausdorffMeasure_limitMap_inter_ball_le_of_uniform_finiteImage_mass_in_outer_ball
      hF hregNN Pcoarse hcoarse (49 / 64) (by norm_num) 2 hstage hzb hz ht htr₀ ht8
  let U : ℝ≥0 := 2 * 3200 ^ k
  let r₀ : ℝ := θ / 128
  have hr₀ : 0 < r₀ := by dsimp only [r₀, θ]; positivity
  have hmass : ∀ z ∈ T, ∀ t : ℝ, 0 < t → t ≤ r₀ →
      μ (ball z t) ≤ (U : ℝ≥0∞) * ENNReal.ofReal t ^ k := by
    intro z hz t ht htcap
    change ν.restrict T (ball z t) ≤ _
    rw [Measure.restrict_apply measurableSet_ball]
    calc
      ν (ball z t ∩ T) ≤ ν (range (D.limitMap hF) ∩ ball z t) := by
        exact measure_mono (fun _ hy => ⟨hy.2.1, hy.1⟩)
      _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * t) ^ k :=
        hlimit z hz.1 (ball_subset_ball (by norm_num) hz.2) t ht htcap
      _ = (U : ℝ≥0∞) * ENNReal.ofReal t ^ k := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3200), mul_pow]
        dsimp only [U]
        norm_num only [ENNReal.ofReal_ofNat, ENNReal.coe_mul, ENNReal.coe_pow,
          ENNReal.coe_ofNat]
        ring
  have hTmeas : MeasurableSet T :=
    (D.limitMap_isClosedEmbedding hF hsmall).isClosed_range.measurableSet.inter measurableSet_ball
  have hmassTotal := MeasureTheory.measure_inter_ball_le_of_internal_ball_bound
    μ T (0 : EuclideanSpace ℝ (Fin d)) (by norm_num : (0 : ℝ) ≤ 49 / 64)
    hr₀ ((U : ℝ≥0∞) * ENNReal.ofReal r₀ ^ k)
    (fun z hz => hmass z hz.1 r₀ hr₀ le_rfl)
  have hTcap : T ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) = T :=
    inter_eq_left.mpr inter_subset_right
  rw [hTcap] at hmassTotal
  have hμT : μ T = μ univ := by
    dsimp only [μ]
    rw [Measure.restrict_apply hTmeas, inter_self, Measure.restrict_apply_univ]
  have hμfinite : IsFiniteMeasure μ := ⟨by
    rw [← hμT]
    exact hmassTotal.trans_lt (by finiteness)⟩
  have hlocal : ∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
      ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 4) →
      (∫⁻ y in ball x R, ∫⁻ t in Icc (c y) (2 * R),
        Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1) c Ln
          y t ((10 : ℝ) ^ 13) ^ 2
            ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹)) ∂μ) < ∞ := by
    intro x R hR hball
    have hh := hDini i n u o hu a P₀ g ε₀ M hstationary ha hε₀
      L hback hfine hF D hregNN (hαall i)
      (3 / 4) (49 / 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      U r₀ hr₀ hmass
      x R ((10 : ℝ) ^ 13) ζ hR hball (by norm_num) le_rfl
      (fun z hz => (hactualT z hz).2.1)
      (fun z hz hcz => ((hactualT z hz).2.2.1
        (by change 0 < 4 * c z; positivity)).2.le)
      (fun z hz hcz => by
        obtain ⟨density, _hdensity, hlim, _hgap0, hgap⟩ :=
          (hactualT z hz).2.2.2 (by
            change c z = 0 at hcz
            change 4 * c z = 0
            rw [hcz, mul_zero])
        exact ⟨density, hlim, hgap.le⟩)
    exact hh.2.2
  have hquad := Reifenberg.quadratic_budget_of_stopping_graph_bound M₁ M₂ Δ hregNN
  have hcover := D.exists_lipschitz_sequence_cover_ball_of_restricted_local_dini
    hF hsmall hquad (3 / 4) (49 / 64) (by norm_num) (by norm_num) hlocal
  have hphysical := exists_lipschitz_cover_fourfold_ball (D.limitMap hF) o a ha 2
    (by simpa only [show ((2 : ℝ) + 1) / 4 = 3 / 4 by norm_num] using hcover)
  have hregRequested :
      (let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
       let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
       let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
       let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
       let B₂ := F (F B₀)
       ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) := by
    exact hreg.trans (min_le_min le_rfl
      (div_le_div_of_nonneg_right hδrequested (by norm_num)))
  refine ⟨L, hF, D, halpha, hplane.trans_le hδrequested, hμfinite, hlocal, hcover, hphysical,
    hlimit, hinterior, hsmall, hregRequested, h8, hback, hfine, ?_⟩
  dsimp only
  intro x hx
  obtain ⟨hc0, hcmax, hpositive, hzero, hall⟩ := hjoint x hx
  refine ⟨hc0, hcmax, hpositive, hzero, ?_⟩
  intro r hr hr4
  obtain ⟨hsym, hnonsym, Q, hQnonempty, hQdim, hQapprox⟩ := hall r hr hr4
  have hrpos : 0 < r := hsym.1
  refine ⟨?_, hnonsym, Q, hQnonempty, hQdim, ?_⟩
  · obtain ⟨hrpos, hsource, P, hPdim, hPscore⟩ := hsym
    exact ⟨hrpos, hsource, P, hPdim, hPscore.trans_le hδrequested⟩
  · exact hQapprox.trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hδrequested hrpos.le))

/-- The original outer-mass headline retains exactly its prior public type. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_rectifiable_outer_mass_with_plane_bounds
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ : ℝ}, 0 < δann → 0 < εann → 0 < ζ →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) ≤ 1 / 1000 ∧
        (3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
          2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) +
            (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2) *
            ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
              ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ))) < δann ∧
        IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
          Measure (EuclideanSpace ℝ (Fin d))).restrict
            (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
          ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
          (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
            Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
              (fun z => cv ((2 : ℝ) • z) / 2)
              (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
              y t ((10 : ℝ) ^ 13) ^ 2
                ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                  ∂(Measure.sphericalHausdorffMeasure k :
                    Measure (EuclideanSpace ℝ (Fin d))).restrict
                      (range (D.limitMap hF) ∩
                        ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
        (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
          (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
              ⋃ j, range (f j)) = 0) ∧
        (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
          (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
              ⋃ j, range (f j)) = 0) ∧
        (∀ x ∈ range (D.limitMap hF),
          x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
          ∀ R : ℝ, 0 < R →
            R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (range (D.limitMap hF) ∩ ball x R) ≤
              (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
        (∀ m : ℕ, 2 ≤ m →
          ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
          ∀ r : ℝ, 0 < r →
            r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         have B₁ := F B₀
         have B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) ∧
          ∀ r : ℝ, ρ x < r → r ≤ 4 →
            IsQuantitativelySymmetric hu k δann x r ∧
              ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
              ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                  ENNReal.ofReal (δann * r) := by
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_rectifiable_full_original_ball d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  obtain ⟨g, η, h, hg, hη, hh, hproduce⟩ := hparameters Λ hΛ hδann hεann hζ
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  obtain ⟨L, hF, D, hα, hplane, hfinite, hlocal, hcover, hphysical, hrest⟩ :=
    hproduce n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := Measure.sphericalHausdorffMeasure k
  let Tsmall := range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64)
  let Tlarge := range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64)
  have hsub : Tsmall ⊆ Tlarge :=
    inter_subset_inter_right _ (ball_subset_ball (by norm_num))
  refine ⟨L, hF, D, hα, hplane, ?_, ?_, ?_, ?_, hrest⟩
  · change IsFiniteMeasure (ν.restrict Tsmall)
    let : IsFiniteMeasure (ν.restrict Tlarge) := hfinite
    exact ⟨(Measure.restrict_mono_set ν hsub univ).trans_lt (measure_lt_top _ _)⟩
  · intro x R hR hball
    have hlarge := hlocal x R hR (hball.trans (ball_subset_ball (by norm_num)))
    exact (lintegral_mono'
      (Measure.restrict_mono_measure (Measure.restrict_mono_set ν hsub) (ball x R))
      (show _ ≤ _ from le_rfl)).trans_lt hlarge
  · obtain ⟨f, hf, hnull⟩ := hcover
    refine ⟨f, hf, le_antisymm ?_ zero_le⟩
    exact (measure_mono (sdiff_subset_sdiff_left
      (inter_subset_inter_right _
        (ball_subset_ball (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num))))).trans hnull.le
  · obtain ⟨f, hf, hnull⟩ := hphysical
    refine ⟨f, hf, le_antisymm ?_ zero_le⟩
    exact (measure_mono (sdiff_subset_sdiff_left
      (inter_subset_inter_right _
        (ball_subset_ball (show (1 : ℝ) ≤ 2 by norm_num))))).trans hnull.le

/-- Forget only the two retained assigned-plane scalar bounds on the same
construction; the original public contract is unchanged. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_rectifiable_outer_mass
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ : ℝ}, 0 < δann → 0 < εann → 0 < ζ →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
          Measure (EuclideanSpace ℝ (Fin d))).restrict
            (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
          ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
          (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
            Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
              (fun z => cv ((2 : ℝ) • z) / 2)
              (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
              y t ((10 : ℝ) ^ 13) ^ 2
                ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                  ∂(Measure.sphericalHausdorffMeasure k :
                    Measure (EuclideanSpace ℝ (Fin d))).restrict
                      (range (D.limitMap hF) ∩
                        ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
        (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
          (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
              ⋃ j, range (f j)) = 0) ∧
        (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
          (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
              ⋃ j, range (f j)) = 0) ∧
        (∀ x ∈ range (D.limitMap hF),
          x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (49 / 64) →
          ∀ R : ℝ, 0 < R →
            R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (range (D.limitMap hF) ∩ ball x R) ≤
              (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
        (∀ m : ℕ, 2 ≤ m →
          ∀ x ∈ D.finiteImage hF m, ‖x‖ < (25 / 32 : ℝ) →
          ∀ r : ℝ, 0 < r →
            r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (25 / 32 - ‖x‖) →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         have B₁ := F B₀
         have B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) ∧
          ∀ r : ℝ, ρ x < r → r ≤ 4 →
            IsQuantitativelySymmetric hu k δann x r ∧
              ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
              ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                  ENNReal.ofReal (δann * r) := by
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_rectifiable_outer_mass_with_plane_bounds d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  obtain ⟨g, η, h, hg, hη, hh, hfamily⟩ := hparameters Λ hΛ hδann hεann hζ
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  obtain ⟨L, hF, D, _hα, _hplane, hrest⟩ :=
    hfamily n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  exact ⟨L, hF, D, hrest⟩


/-- The original rectifiable statement restricts the mass windows of the same witnesses. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_rectifiable_interior
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ : ℝ}, 0 < δann → 0 < εann → 0 < ζ →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
          Measure (EuclideanSpace ℝ (Fin d))).restrict
            (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
          ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
          (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
            Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
              (fun z => cv ((2 : ℝ) • z) / 2)
              (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
              y t ((10 : ℝ) ^ 13) ^ 2
                ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                  ∂(Measure.sphericalHausdorffMeasure k :
                    Measure (EuclideanSpace ℝ (Fin d))).restrict
                      (range (D.limitMap hF) ∩
                        ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64))) < ∞) ∧
        (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
          (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) \
              ⋃ j, range (f j)) = 0) ∧
        (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
          (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            ((range (fun p => a + (4 : ℝ) • D.limitMap hF p) ∩ ball o 1) \
              ⋃ j, range (f j)) = 0) ∧
        (∀ x ∈ range (D.limitMap hF),
          x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64) →
          ∀ R : ℝ, 0 < R →
            R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 128 →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (range (D.limitMap hF) ∩ ball x R) ≤
              (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
        (∀ m : ℕ, 2 ≤ m →
          ∀ x ∈ D.finiteImage hF m, ‖x‖ < (17 / 32 : ℝ) →
          ∀ r : ℝ, 0 < r →
            r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) * (17 / 32 - ‖x‖) →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         have B₁ := F B₀
         have B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) ∧
          ∀ r : ℝ, ρ x < r → r ≤ 4 →
            IsQuantitativelySymmetric hu k δann x r ∧
              ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
              ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                  ENNReal.ofReal (δann * r) := by
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_rectifiable_outer_mass d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  obtain ⟨g, η, h, hg, hη, hh, hproduce⟩ :=
    hparameters Λ hΛ hδann hεann hζ
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  obtain ⟨L, hF, D, hfiniteMeasure, hlocal, hcover, hphysical, hlimit, hinterior, hrest⟩ :=
    hproduce n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  refine ⟨L, hF, D, hfiniteMeasure, hlocal, hcover, hphysical, ?_, ?_, hrest⟩
  · intro x hx hxb R hR hRcap
    exact hlimit x hx (ball_subset_ball (by norm_num) hxb) R hR hRcap
  · intro m hm x hx hxnorm r hr hrad
    apply hinterior m hm x hx (by linarith only [hxnorm]) r hr
    exact hrad.trans (mul_le_mul_of_nonneg_left (by linarith :
      (17 / 32 : ℝ) - ‖x‖ ≤ 25 / 32 - ‖x‖) (by positivity))


/-- The original quarter-window producer is a restriction of the same construction. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_rectifiable
    (d : ℕ) (hd : 0 < d) :
    ∃ M₁ M₂ : ℝ≥0, ∀ (Λ : ℝ), 0 ≤ Λ →
      ∀ {δann εann ζ : ℝ}, 0 < δann → 0 < εann → 0 < ζ →
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → k < d → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
        (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
          16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        IsFiniteMeasure ((Measure.sphericalHausdorffMeasure k :
          Measure (EuclideanSpace ℝ (Fin d))).restrict
            (range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 < R →
          ball x R ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) →
          (∫⁻ y in ball x R, ∫⁻ t in Icc (cv ((2 : ℝ) • y) / 2) (2 * R),
            Reifenberg.coherenceError (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
              (fun z => cv ((2 : ℝ) • z) / 2)
              (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
                (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
              y t ((10 : ℝ) ^ 13) ^ 2
                ∂(volume.withDensity (fun t : ℝ => ENNReal.ofReal t⁻¹))
                  ∂(Measure.sphericalHausdorffMeasure k :
                    Measure (EuclideanSpace ℝ (Fin d))).restrict
                      (range (D.limitMap hF) ∩
                        ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) < ∞) ∧
        (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
          (∀ j, ∃ K : ℝ≥0, LipschitzWith K (f j)) ∧
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            ((range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) \
              ⋃ j, range (f j)) = 0) ∧
        (∀ x ∈ range (D.limitMap hF),
          x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
          ∀ R : ℝ, 0 < R →
            R ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 64 →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (range (D.limitMap hF) ∩ ball x R) ≤
              (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k) ∧
        (∀ m : ℕ, 2 ≤ m →
          ∀ x ∈ D.finiteImage hF m,
            x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
          ∀ r : ℝ, 0 < r →
            r ≤ (1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))) / 32 →
          (Measure.sphericalHausdorffMeasure k : Measure (EuclideanSpace ℝ (Fin d)))
            (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k)) ∧
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (have M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         have k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         have F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         have B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         have B₁ := F B₀
         have B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δann / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d))
            (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d)),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
                k g ε₀ M z (q x r) ∧ dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ Q = k →
              (∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw P y) ≤
                ∫ y in ball z ((10 : ℝ) ^ 16 * r), weakTangentialEnergyDensity hw Q y) ∧
            w - z ∈ Pᗮ ∧ weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < 7 * g ∧
            ‖w - z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * r) ^ 2 * g / ε₀ ∧
            w ∈ ball x r ∧
            (∀ y ∈ ball z ((10 : ℝ) ^ 16 * r / 2),
              (ε₀ * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 2) /
                  (24 * ((k : ℝ) + 1))) *
                (infDist y (AffineSubspace.mk' w P : Set (EuclideanSpace ℝ (Fin d))) ^ 2 /
                  ((10 : ℝ) ^ 16 * r / 2) ^ 2) ≤
                ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
                  (regularizedDirichletEnergy hw y (4 * ((10 : ℝ) ^ 16 * r / 2)) -
                    regularizedDirichletEnergy hw y ((10 : ℝ) ^ 16 * r / 2))) ∧
            L x r = AffineSubspace.mk' w P) ∧
        have K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        have c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        have ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) ∧
          ∀ r : ℝ, ρ x < r → r ≤ 4 →
            IsQuantitativelySymmetric hu k δann x r ∧
              ¬ IsQuantitativelySymmetric hu (k + 1) εann x r ∧
              ∃ Q : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
                Nonempty Q ∧ Module.finrank ℝ Q.direction = k ∧
                hausdorffEDist (K ∩ ball x r) ((Q : Set _) ∩ ball x r) <
                  ENNReal.ofReal (δann * r) := by
  classical
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨M₁, M₂, hparameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_rectifiable_interior d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  obtain ⟨g, η, h, hg, hη, hh, hproduce⟩ := hparameters Λ hΛ hδann hεann hζ
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  obtain ⟨L, hF, D, hμfinite, hlocal, hcover, _hphysical, _hlimitCollar,
      hinterior, hsmall, hreg, h8, hback, hfine, hjoint⟩ :=
    hproduce n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
  let ε₀ := (2 : ℝ) ^ (d + 1) * (F * εann)
  let Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
    (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
      16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := Measure.sphericalHausdorffMeasure k
  let S := range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)
  let T := range (D.limitMap hF) ∩ ball (0 : EuclideanSpace ℝ (Fin d)) (33 / 64)
  have hST : S ⊆ T := inter_subset_inter_right _ (ball_subset_ball (by norm_num))
  let : IsFiniteMeasure (ν.restrict T) := hμfinite
  have hμhalf : IsFiniteMeasure (ν.restrict S) :=
    isFiniteMeasure_of_le (ν.restrict T) (Measure.restrict_mono_set ν hST)
  let θ : ℝ := 1 / (16 * (1 + 70 * (10 : ℝ) ^ 13))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθ1 : θ ≤ 1 := by norm_num [θ]
  have hfinite : ∀ m : ℕ, 2 ≤ m → ∀ x ∈ D.finiteImage hF m,
      x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
      ∀ r : ℝ, 0 < r → r ≤ θ / 32 →
      ν (D.finiteImage hF m ∩ ball x r) ≤ 2 * ENNReal.ofReal (r ^ k) := by
    intro m hm x hx hxhalf r hr hrcap
    have hxnorm : ‖x‖ < (1 / 2 : ℝ) := by
      simpa only [mem_ball, dist_zero_right] using hxhalf
    apply hinterior m hm x hx (by linarith only [hxnorm]) r hr
    nlinarith only [hθ, hxnorm, hrcap]
  have hstage : ∀ m : ℕ, 2 ≤ m → ∀ x ∈ D.finiteImage hF m,
      x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
      ∀ r : ℝ, 0 < r → r ≤ θ / 32 →
      ν (D.finiteImage hF m ∩ ball x r) ≤
        ((2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
    intro m hm x hx hxhalf r hr hrcap
    simpa only [ENNReal.coe_ofNat, ENNReal.ofReal_pow hr.le] using
      hfinite m hm x hx hxhalf r hr hrcap
  have hregNN :
      (let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
       let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
       let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
       let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
       F (F B₀) * Δ ≤ 1 / 100000) := by
    have hh := hreg.trans (min_le_left _ _)
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Δ, ε₀, F] using hh
  let Ln := fun z t => (L ((2 : ℝ) • z) (2 * t)).map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  let Pcoarse := P₀.toAffineSubspace.map
    (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  have hcoarse : ∀ s : ℝ, 1 ≤ s → s < 2 → Ln 0 s = Pcoarse := by
    intro s hs _hs2
    change (L ((2 : ℝ) • (0 : EuclideanSpace ℝ (Fin d))) (2 * s)).map _ = Pcoarse
    rw [smul_zero, hback 0 (2 * s) (by linarith only [hs])]
  have hlimit : ∀ x ∈ range (D.limitMap hF),
      x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) →
      ∀ R : ℝ, 0 < R → R ≤ θ / 64 →
      ν (range (D.limitMap hF) ∩ ball x R) ≤
        (2 : ℝ≥0∞) * ENNReal.ofReal (3200 * R) ^ k := by
    intro x hx hxhalf R hR hRcap
    exact D.sphericalHausdorffMeasure_limitMap_inter_ball_le_of_uniform_finiteImage_mass
      hF hregNN Pcoarse hcoarse 2 hstage hxhalf hx hR
      (by linarith only [hRcap]) (by linarith only [hRcap, hθ1])
  refine ⟨L, hF, D, hμhalf, ?_, ?_, hlimit, hfinite, hsmall, hreg,
    h8, hback, hfine, hjoint⟩
  · intro x R hR hball
    exact (lintegral_mono'
      (Measure.restrict_mono_measure (Measure.restrict_mono_set ν hST) (ball x R))
      le_rfl).trans_lt
        (hlocal x R hR (hball.trans (ball_subset_ball (by norm_num))))
  · obtain ⟨f, hLip, hnull⟩ := hcover
    refine ⟨f, hLip, ?_⟩
    apply le_antisymm _ zero_le
    refine (measure_mono ?_).trans_eq hnull
    intro x hx
    exact ⟨⟨hx.1.1, ball_subset_ball (by norm_num) hx.1.2⟩, hx.2⟩

end DeGiorgi
end
