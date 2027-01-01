/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.TangentPairs
import HarmonicMaps.Analysis.Sobolev.TangentTarget
import HarmonicMaps.QuantitativeStratification.PairSymmetry
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.QuantitativeStratification.SymmetricTangents
import HarmonicMaps.QuantitativeStratification.TangentPairSymmetry
import Mathlib.Analysis.SpecificLimits.Basic

import HarmonicMaps.QuantitativeStratification.SymmetryScaling


import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Classical tangent-pair strata and quantitative failure strata

Both strata retain the explicit query set. Actual tangent-pair compactness
and the pair-to-score bridge identify the classical stratum with the union
of quantitative failure strata, also along reciprocal tolerances.

Source: Chow--Jiang--Naber, Chapter5 `e:quant_strat:stratification_identity` and
`t:main_classical_strat` (the local set identity only),
complete working book V111.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- The classical stratum restricted to the displayed query set. -/
def classicalStratum (u : E → T) (A : Set E) (k : ℕ) : Set E :=
  {x ∈ A | ∀ (v : E → T) (ν : Measure E), IsTangentPairAt u x v ν →
    ¬ IsSymmetricPair (k + 1) v ν}

/-- Quantitative failure at every positive scale below one, on the query set. -/
def quantitativeStratum {Ω : Set E} {u : E → T}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : Set E) (k : ℕ) (ε : ℝ) : Set E :=
  {x ∈ A | ∀ r : ℝ, 0 < r → r < 1 → ¬ IsQuantitativelySymmetric hu (k + 1) ε x r}

end DeGiorgi
end


open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- A symmetric actual tangent pair forces a quantitatively symmetric scale
below one for every positive tolerance. -/
theorem IsTangentPairAt.exists_quantitatively_symmetric_scale
    {u v : E → T} {b : E} {ν : Measure E}
    (hpair : IsTangentPairAt u b v ν)
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball b ρ ⊆ Ω)
    {q : ℕ} (hsym : IsSymmetricPair q v ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ IsQuantitativelySymmetric hu q ε b r := by
  rcases hpair with ⟨_, hnfin, r, hr, hlim, μ, _, hmfin, hlocal⟩
  let := hmfin
  let := hnfin
  choose N hv htail _ hweak henergy using hlocal
  rcases hsym with ⟨P, hdim, _, w, hwv, _, hwtrans, _, hνinv⟩
  have hvtrans (a : E) (ha : a ∈ P) : (fun x => v (x + a)) =ᵐ[volume] v := by
    have hm := measurePreserving_add_right (volume : Measure E) a
    filter_upwards [hm.quasiMeasurePreserving.ae hwv, hwv] with x hx hy
    exact hx.symm.trans ((hwtrans a ha x).trans hy)
  have hg := tendsto_original_symmetryEnergy_of_pair_invariance h hΩ b hρ hball hr hlim
    (fun j => ⟨N j, htail j, fun φ hφ => (henergy j φ hφ).1⟩) hv
    (fun j φ hφ => (henergy j φ hφ).2) P hvtrans hνinv
  obtain ⟨i, hi, hi1⟩ := (hg.2 ε hε).exists
  exact ⟨r i, hr i, hi1, hdim ▸ hi⟩

/-- On any query set whose points have an interior source ball, quantitative
failure at all scales implies absence of a symmetric tangent pair. -/
theorem quantitativeStratum_subset_classicalStratum
    {u : E → T} {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω) (A : Set E)
    (hA : ∀ x ∈ A, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ Ω)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    quantitativeStratum hu A k ε ⊆ classicalStratum u A k := by
  rintro x ⟨hxA, hx⟩
  refine ⟨hxA, ?_⟩
  intro v ν hp hs
  obtain ⟨ρ, hρ, hball⟩ := hA x hxA
  obtain ⟨r, hr, hr1, hsym⟩ :=
    hp.exists_quantitatively_symmetric_scale h hΩ hρ hball hs hε
  exact hx r hr hr1 hsym

/-- The classical stratum on the same interior query set is the union of the
quantitative strata over positive tolerances. This identity alone asserts no
packing, rectifiability, or common plane for every tangent pair. -/
theorem classicalStratum_eq_iUnion_quantitativeStratum
    {u : E → T} {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (h : IsDomainStationary hu) (hΩ : IsOpen Ω) (A : Set E)
    (hA : ∀ x ∈ A, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ Ω)
    {K : Set T} (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) (k : ℕ) :
    classicalStratum u A k = ⋃ ε : ℝ, ⋃ _hε : 0 < ε, quantitativeStratum hu A k ε := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hxA, hx⟩
    by_contra hn
    have hgood : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        IsQuantitativelySymmetric hu (k + 1) ε x t := by
      intro ε hε
      by_contra hnone
      apply hn
      apply mem_iUnion.mpr
      refine ⟨ε, mem_iUnion.mpr ⟨hε, hxA, ?_⟩⟩
      intro t ht ht1 hsym
      exact hnone ⟨t, ht, ht1, hsym⟩
    obtain ⟨ρ, hρ, hball⟩ := hA x hxA
    obtain ⟨v, ν, _, hp, hs⟩ :=
      h.exists_symmetric_tangent_pair_of_arbitrarily_symmetric_scales hΩ x hρ hball
        (Nat.zero_lt_succ k) hgood hK hKb himage
    exact hx v ν hp hs
  · intro x hx
    obtain ⟨ε, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hε, hx⟩ := mem_iUnion.mp hx
    exact quantitativeStratum_subset_classicalStratum h hΩ.measurableSet A hA k hε hx

/-- Increasing the symmetry tolerance makes its failure stratum smaller. -/
theorem quantitativeStratum_antitone
    {u : E → T} (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : Set E) (k : ℕ) : Antitone (quantitativeStratum hu A k) := by
  intro ε δ hεδ x hx
  refine ⟨hx.1, ?_⟩
  intro r hr hr1 hsym
  obtain ⟨hr', hball, P, hdim, hscore⟩ := hsym
  exact hx.2 r hr hr1 ⟨hr', hball, P, hdim, hscore.trans_le hεδ⟩

/-- A countable family of reciprocal tolerances suffices for the classical
stratum identity on the same query set. -/
theorem classicalStratum_eq_iUnion_quantitativeStratum_reciprocal
    {u : E → T} {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (h : IsDomainStationary hu) (hΩ : IsOpen Ω) (A : Set E)
    (hA : ∀ x ∈ A, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ Ω)
    {K : Set T} (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) (k : ℕ) :
    classicalStratum u A k = ⋃ j : ℕ, quantitativeStratum hu A k (1 / ((j : ℝ) + 1)) := by
  rw [classicalStratum_eq_iUnion_quantitativeStratum h hΩ A hA hK hKb himage k]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨ε, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hε, hx⟩ := mem_iUnion.mp hx
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    obtain ⟨j, hj⟩ := ((tendsto_order.mp ht).2 ε hε).exists
    exact mem_iUnion.mpr ⟨j, quantitativeStratum_antitone hu A k hj.le hx⟩
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨1 / ((j : ℝ) + 1), mem_iUnion.mpr ⟨by positivity, hj⟩⟩

/-- The book's unit-ball identity, explicitly restricting the classical stratum
of the radius-two source to the same radius-one query ball. -/
theorem classicalStratum_inter_unitBall_eq_iUnion_quantitativeStratum
    (p : E) {u : E → T}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (Metric.ball p 2)}
    (h : IsDomainStationary hu)
    {K : Set T} (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict (Metric.ball p 2), u x ∈ K) (k : ℕ) :
    classicalStratum u (Metric.ball p 2) k ∩ Metric.ball p 1 =
      ⋃ j : ℕ, quantitativeStratum hu (Metric.ball p 1) k (1 / ((j : ℝ) + 1)) := by
  have hA : ∀ x ∈ Metric.ball p 1, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball x ρ ⊆ Metric.ball p 2 := by
    intro x hx
    refine ⟨1, zero_lt_one, Metric.ball_subset_ball' ?_⟩
    have hd : dist x p < 1 := hx
    linarith
  have hquery : classicalStratum u (Metric.ball p 2) k ∩ Metric.ball p 1 =
      classicalStratum u (Metric.ball p 1) k := by
    ext x
    constructor
    · rintro ⟨⟨_hx2, hx⟩, hx1⟩
      exact ⟨hx1, hx⟩
    · rintro ⟨hx1, hx⟩
      exact ⟨⟨Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hx1, hx⟩, hx1⟩
  rw [hquery]
  exact classicalStratum_eq_iUnion_quantitativeStratum_reciprocal h Metric.isOpen_ball
    (Metric.ball p 1) hA hK hKb himage k

end DeGiorgi

end

/-!
# Quantitative failure on the actual finite scale window

Source: Chapter5 `d:quant_strat:quant_strat` and `rem: 5.4 04032025`.
The zero endpoint retains the explicit positive tested scale; no score is
queried at radius zero. The upper endpoint remains strictly less than one.
-/

open Set
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- Quantitative failure for every positive scale in `[r,1)` on the query set. -/
def quantitativeStratumAtScale {u : E → T}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : Set E) (k : ℕ) (ε r : ℝ) : Set E :=
  {x ∈ A | ∀ s : ℝ, 0 < s → s < 1 → r ≤ s →
    ¬ IsQuantitativelySymmetric hu (k + 1) ε x s}

/-- The zero cutoff is exactly the all-positive-scale stratum. -/
theorem quantitativeStratumAtScale_zero {u : E → T}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : Set E) (k : ℕ) (ε : ℝ) :
    quantitativeStratumAtScale hu A k ε 0 = quantitativeStratum hu A k ε := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun s hs hs1 => h s hs hs1 hs.le⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun s hs hs1 _ => h s hs hs1⟩

/-- Raising the lower tested scale enlarges the failure set. -/
theorem quantitativeStratumAtScale_monotone {u : E → T}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : Set E) (k : ℕ) (ε : ℝ) :
    Monotone (quantitativeStratumAtScale hu A k ε) := by
  intro r t hrt x hx
  exact ⟨hx.1, fun s hs hs1 hts => hx.2 s hs hs1 (hrt.trans hts)⟩

/-- Failure at every positive lower cutoff is failure at every positive scale. -/
theorem quantitativeStratum_eq_iInter_quantitativeStratumAtScale {u : E → T}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : Set E) (k : ℕ) (ε : ℝ) :
    quantitativeStratum hu A k ε =
      ⋂ r : ℝ, ⋂ _hr : 0 < r, quantitativeStratumAtScale hu A k ε r := by
  ext x
  constructor
  · intro hx
    exact mem_iInter.mpr fun r => mem_iInter.mpr fun _ =>
      ⟨hx.1, fun s hs hs1 _ => hx.2 s hs hs1⟩
  · intro hx
    have h := fun r hr => mem_iInter.mp (mem_iInter.mp hx r) hr
    refine ⟨(h 1 zero_lt_one).1, ?_⟩
    intro s hs hs1
    exact (h s hs).2 s hs hs1 le_rfl

/-- One symmetric tested ball excludes its center from the finite-scale stratum. -/
theorem not_mem_quantitativeStratumAtScale_of_symmetry {u : E → T}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (A : Set E) {k : ℕ} {ε r s : ℝ} {x : E}
    (h : IsQuantitativelySymmetric hu (k + 1) ε x s)
    (hs : 0 < s) (hs1 : s < 1) (hrs : r ≤ s) :
    x ∉ quantitativeStratumAtScale hu A k ε r := by
  intro hx
  exact hx.2 s hs hs1 hrs h

end DeGiorgi
end

/-!
# Restricting finite-scale strata to an actual affine source chart

Only the direction needed by recursive upper estimates is asserted. A point
failing higher symmetry at every original tested scale also fails it at the
smaller scales tested in a child chart. The converse would need control of
the original scales above the chart radius and is not asserted.
-/

open Set
noncomputable section
namespace DeGiorgi

/-- Pulling back a stratum to a chart of radius at most one retains failure on
its entire local finite-scale window, with the correctly rescaled lower cutoff. -/
theorem preimage_quantitativeStratumAtScale_subset_compAddSmul
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (A : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) (ε r : ℝ)
    (b : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    (fun x => b + R • x) ⁻¹' quantitativeStratumAtScale hu A k ε r ⊆
      quantitativeStratumAtScale (fun j => (hu j).compAddSmul b hR.ne')
        ((fun x => b + R • x) ⁻¹' A) k ε (r / R) := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro s hs hs1 hrs hsym
  have hRs1 : R * s < 1 := by
    calc
      R * s < R * 1 := mul_lt_mul_of_pos_left hs1 hR
      _ ≤ 1 := by simpa only [mul_one] using hR1
  have hrRs : r ≤ R * s := by
    simpa only [mul_comm] using (div_le_iff₀ hR).mp hrs
  exact hx.2 (R * s) (mul_pos hR hs) hRs1 hrRs
    ((isQuantitativelySymmetric_compAddSmul_iff hu (k + 1) ε b x hR s).mp hsym)

/-- The same one-way restriction holds for the all-positive-scale stratum. -/
theorem preimage_quantitativeStratum_subset_compAddSmul
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (A : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) (ε : ℝ)
    (b : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    (fun x => b + R • x) ⁻¹' quantitativeStratum hu A k ε ⊆
      quantitativeStratum (fun j => (hu j).compAddSmul b hR.ne')
        ((fun x => b + R • x) ⁻¹' A) k ε := by
  simpa only [zero_div, quantitativeStratumAtScale_zero] using
    preimage_quantitativeStratumAtScale_subset_compAddSmul hu A k ε 0 b hR hR1

end DeGiorgi
end

/-!
# One-way finite-scale failure under source restriction

A symmetry of the restricted witness already supplies containment of its ball
in the smaller source. Thus the forward failure inclusion requires no extra
containment assumption on the query set. The second lemma composes this fact
with the existing positive affine-chart pullback, preserving its lower cutoff.
-/

open Set
noncomputable section
namespace DeGiorgi

/-- Restricting the actual Sobolev source can only enlarge finite-scale failure
sets on the same query set. No query-set or query-ball containment is assumed. -/
theorem quantitativeStratumAtScale_subset_restrict
    {d n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (A : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) (ε r : ℝ) :
    quantitativeStratumAtScale hu A k ε r ⊆
      quantitativeStratumAtScale (fun j => (hu j).restrict hU hUΩ) A k ε r := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro s hs hs1 hrs hsym
  obtain ⟨hspos, hball, P, hP, hscore⟩ := hsym
  apply hx.2 s hs hs1 hrs
  refine ⟨hspos, hball.trans hUΩ, P, hP, ?_⟩
  simpa only [weakSymmetryEnergy_restrict] using hscore

/-- Actual affine pullback followed by an open restriction preserves the
one-way finite-scale stratum inclusion. In particular U may be the literal
child B20 source; the target query set need not lie in U. -/
theorem preimage_quantitativeStratumAtScale_subset_restrict_compAddSmul
    {d n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (A : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) (ε r : ℝ)
    (b : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hU : IsOpen U) (hUΩ : U ⊆ (fun x => b + R • x) ⁻¹' Ω) :
    (fun x => b + R • x) ⁻¹' quantitativeStratumAtScale hu A k ε r ⊆
      quantitativeStratumAtScale
        (fun j => ((hu j).compAddSmul b hR.ne').restrict hU hUΩ)
        ((fun x => b + R • x) ⁻¹' A) k ε (r / R) := by
  exact (preimage_quantitativeStratumAtScale_subset_compAddSmul
    hu A k ε r b hR hR1).trans
      (quantitativeStratumAtScale_subset_restrict
        (fun j => (hu j).compAddSmul b hR.ne') hU hUΩ
        ((fun x => b + R • x) ⁻¹' A) k ε (r / R))

end DeGiorgi
end

section
/-!
# Uniqueness of a maximal symmetry plane for an actual tangent pair

At a point of the classical k-stratum, one actual tangent pair cannot have two
distinct k-dimensional symmetry planes. Their sum contains a (k+1)-plane and
preserves the same map class and defect. Existence of a plane common to every
tangent pair remains a separate geometric and analytic assertion.
-/
open MeasureTheory Set
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- At a classical-stratum point, symmetry planes of maximal allowed dimension
for the same actual tangent pair are unique. No existence or common-plane
assertion is included in this implication. -/
theorem IsTangentPairAt.eq_symmetry_planes_of_mem_classicalStratum
    {u v : E → T} {x : E} {ν : Measure E} (hpair : IsTangentPairAt u x v ν)
    {A : Set E} {k : ℕ} (hx : x ∈ classicalStratum u A k)
    {P Q : Submodule ℝ E} (hPdim : Module.finrank ℝ P = k)
    (hQdim : Module.finrank ℝ Q = k)
    (hP : IsSymmetricPairOn P v ν) (hQ : IsSymmetricPairOn Q v ν) : P = Q := by
  classical
  by_contra hne
  have hnot : ¬Q ≤ P := by
    intro hQP
    exact hne (Submodule.eq_of_le_of_finrank_eq hQP (hQdim.trans hPdim.symm)).symm
  obtain ⟨q, hqQ, hqP⟩ := Set.not_subset.mp hnot
  let L := P ⊔ Submodule.span ℝ {q}
  have hdim : Module.finrank ℝ L = k + 1 := by
    dsimp only [L]
    rw [Submodule.finrank_sup_span_singleton hqP, hPdim]
  have hL : L ≤ P ⊔ Q := by
    apply sup_le le_sup_left
    exact (Submodule.span_le.mpr (singleton_subset_iff.mpr hqQ)).trans le_sup_right
  have hsym : IsSymmetricPair (k + 1) v ν :=
    ⟨L, hdim, (hP.sup hQ hpair.aemeasurable).mono hL⟩
  exact hx.2 v ν hpair hsym

end DeGiorgi
end

end

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- Restricting the tangent-map quantifier to the original closed target
leaves the actual classical stratum unchanged on its original open source. -/
theorem classicalStratum_eq_target_restricted [NeZero d]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → T}
    {K : Set T} (hK : IsClosed K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) (k : ℕ) :
    classicalStratum u Ω k =
      {x ∈ Ω | ∀ (v : E → T) (ν : Measure E),
        IsTangentPairAt u x v ν → (∀ᵐ y ∂volume, v y ∈ K) →
          ¬ IsSymmetricPair (k + 1) v ν} := by
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨hx, fun v ν hv _ => hp v ν hv⟩
  · rintro ⟨hx, hp⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    exact ⟨hx, fun v ν hv => hp v ν hv (hv.ae_mem_closed hρ hball hK himage)⟩


end DeGiorgi
end
