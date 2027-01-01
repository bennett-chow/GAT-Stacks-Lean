/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.AnnularReducedSymmetry
import HarmonicMaps.QuantitativeStratification.AnnularPinching
import HarmonicMaps.QuantitativeStratification.AnnularApproximation
import HarmonicMaps.Analysis.Sobolev.EnergyDrop

/-!
# Simultaneous annular energy, graph, symmetry and approximation parameters

Scalar choices precede the map, target dimension, rank, anchor and baseline.
One selected family and its actual cutoff data satisfy the energy conclusions,
the graph budget, both symmetry conditions and affine approximation at every
required radius.
The outer nonsymmetry assumption is explicitly stronger than the desired
inner tolerance. Boundary compatibility, covering and packing remain separate.

Source: Chow–Jiang–Naber, Chapter9,
`p:annular_decomp:constructed_all_radii`, working revision2026-10-25-v59.
The bounded-window sibling corresponds to working revision2026-10-25-v70,
Chapter9, `p:annular_decomp:interior_window_joint`. Both public constructions
retain their distinct good-radius predicates and the same actual data within
each construction.

The shared normal-shift endpoint and joint Gram parameters correspond to
working v87, Chapter9, `p:annular_decomp:gram_window_joint`. They retain
the original Good deficit, selected fine score and normal shift separately.

The dimension-only fixed-budget primaries correspond to working v90,
Chapter9, `p:annular_decomp:gram_window_pinching` and
`p:annular_decomp:gram_window_joint`. Legacy types are exact specializations.

-/

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace DeGiorgi

private theorem joint_exists_positive_in_nhds {P : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝 (0 : ℝ), P t) : ∃ t : ℝ, 0 < t ∧ P t := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hP
  refine ⟨r / 2, by positivity, hb ?_⟩
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < r / 2)]
  linarith only [hr]

/-- Allocate genuine caller caps before the producer chooses its cutoff
budgets. Continuity at zero includes the vanishing-energy coefficient case. -/
private theorem joint_allocate_scalar_budgets (d : ℕ)
    (L N C H : ℝ) (hL : 0 < L) (hN : 0 ≤ N) (hH : 0 < H)
    {δ ε εmid η : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hεmid : 0 < εmid) (hη : 0 < η) :
    ∃ β gmax αmax : ℝ, 0 < β ∧ 0 < gmax ∧ 0 < αmax ∧
      (200 : ℝ) ^ d * β ≤ δ ∧ C * Real.sqrt (2 * β) ≤ ε ∧
      ∀ {g α : ℝ}, g ≤ gmax → 0 ≤ α → α ≤ αmax →
        g ≤ εmid / 4 ∧ L * g + N * α ^ 2 < β ∧ 4 * α / H ≤ η := by
  have hb₁ : Tendsto (fun b : ℝ => (200 : ℝ) ^ d * b) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_id : Tendsto (fun b : ℝ => b) (𝓝 0) (𝓝 0)).const_mul
        ((200 : ℝ) ^ d)
  have hb₂c : ContinuousAt (fun b : ℝ => C * Real.sqrt (2 * b)) 0 := by
    fun_prop
  have hb₂ : Tendsto (fun b : ℝ => C * Real.sqrt (2 * b)) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using hb₂c.tendsto
  obtain ⟨β, hβ, hβδ, hβε⟩ := joint_exists_positive_in_nhds
    ((hb₁.eventually_lt_const hδ).and (hb₂.eventually_lt_const hε))
  let gmax := min (εmid / 4) (β / (4 * L))
  have hgmax : 0 < gmax := by dsimp only [gmax]; positivity
  have ha₁c : ContinuousAt (fun a : ℝ => 4 * a / H) 0 := by fun_prop
  have ha₁ : Tendsto (fun a : ℝ => 4 * a / H) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, zero_div] using ha₁c.tendsto
  have ha₂c : ContinuousAt (fun a : ℝ => N * a ^ 2) 0 := by fun_prop
  have ha₂ : Tendsto (fun a : ℝ => N * a ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using ha₂c.tendsto
  obtain ⟨αmax, hαmax, hαnorm, hαplane⟩ := joint_exists_positive_in_nhds
    ((ha₁.eventually_lt_const hη).and
      (ha₂.eventually_lt_const (by positivity : 0 < β / 4)))
  refine ⟨β, gmax, αmax, hβ, hgmax, hαmax, hβδ.le, hβε.le, ?_⟩
  intro g α hg hα0 hα
  have hge : g ≤ εmid / 4 := hg.trans (min_le_left _ _)
  have hgb : g ≤ β / (4 * L) := hg.trans (min_le_right _ _)
  have hLg : L * g ≤ β / 4 := by
    calc
      _ ≤ L * (β / (4 * L)) := mul_le_mul_of_nonneg_left hgb hL.le
      _ = β / 4 := by field_simp [hL.ne']
  have hsq : α ^ 2 ≤ αmax ^ 2 := by nlinarith only [hα0, hαmax, hα]
  have hNα : N * α ^ 2 < β / 4 :=
    (mul_le_mul_of_nonneg_left hsq hN).trans_lt hαplane
  refine ⟨hge, by linarith only [hLg, hNα, hβ], ?_⟩
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hα (by norm_num : (0 : ℝ) ≤ 4)) hH.le).trans
      hαnorm.le

private theorem joint_radial_coefficient_pos {d : ℕ} (hd : 0 < d) :
    0 < ((d : ℝ) / 4) /
      ((10 : ℝ) ^ (-(d : ℝ)) - (16 : ℝ) ^ (-(d : ℝ))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hden : 0 < (10 : ℝ) ^ (-(d : ℝ)) - (16 : ℝ) ^ (-(d : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 10)
      (by norm_num : (10 : ℝ) < 16) (neg_neg_of_pos hd'))
  exact div_pos (div_pos hd' (by norm_num)) hden

/-- Internal selection of the two actual stopping predicates; no certificate
or desired conclusion is stored in this selector. -/
private def parameterJointGood (bounded : Bool)
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω)
    (D : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) (g ε M : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ → Prop :=
  match bounded with
  | false => annularGoodRadius hu D k g ε M
  | true => windowedAnnularGoodRadius hu D 1 k g ε M

private theorem joint_select_energy_parameters (bounded : Bool)
    (d : ℕ) (hd : 0 < d) (Λ : ℝ) (hΛ0 : 0 ≤ Λ)
    {ε ζ gmax αmax δgraph : ℝ} (hε : 0 < ε) (hζ : 0 < ζ)
    (hgmax : 0 < gmax) (hαmax : 0 < αmax) (hδgraph : 0 < δgraph) :
    ∃ M₁ M₂ : ℝ≥0, ∃ g η h : ℝ, 0 < g ∧ g ≤ gmax ∧ 0 < η ∧ 0 < h ∧
      (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) *
        (Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
          Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε)) : ℝ) ≤ αmax ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (parameterJointGood bounded hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      let Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
        Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε))
      let q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
        Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 ∧
        (let M : ℝ≥0 := 2000000 * M₁ + 4000000000000 * M₂
         let k₀ : ℝ≥0 := 4 * (1 + 3 * M)
         let F : ℝ≥0 → ℝ≥0 := fun B => (8 + 16 * M) * B + 24 * k₀ + 4
         let B₀ : ℝ≥0 := 32 * (Reifenberg.localGraphBound M₁ M₂ + 1)
         let B₁ := F B₀
         let B₂ := F B₁
         ((B₂ * Δ : ℝ≥0) : ℝ) ≤ min (1 / 100000 : ℝ) (δgraph / 200)) ∧
        weakSymmetryEnergy hu P₀ a 8 < g ∧
        (∀ x r, 1 / (10 : ℝ) ^ 16 ≤ r → L x r = P₀.toAffineSubspace) ∧
        (∀ x r, 0 < r → r < 1 / (10 : ℝ) ^ 16 → cv x ≤ r →
          ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
            parameterJointGood bounded hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
              k g ε M z (q x r) ∧
            dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g ∧
            L x r = AffineSubspace.mk' z P) ∧
        let K := range (fun p => a + (4 : ℝ) • D.limitMap hF p)
        let c := fun x => 2 * cv ((1 / 2 : ℝ) • (x - a))
        let ρ := fun x => min (c x) (2 * (1 / (10 : ℝ) ^ 16)) / 100
        ∀ x ∈ K ∩ ball a 4,
          0 ≤ c x ∧ c x ≤ 2 * (1 / (10 : ℝ) ^ 16) ∧
          (0 < c x →
            0 ≤ regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) ∧
              regularizedDirichletEnergy hu x 8 - regularizedDirichletEnergy hu x (ρ x) < ζ) ∧
          (c x = 0 → ∃ density : ℝ, 0 ≤ density ∧
            Tendsto (regularizedDirichletEnergy hu x) (𝓝[>] 0) (𝓝 density) ∧
            0 ≤ regularizedDirichletEnergy hu x 8 - density ∧
              regularizedDirichletEnergy hu x 8 - density < ζ) := by
  cases bounded with
  | false =>
    exact exists_annular_limit_energy_pinching_parameters d hd Λ hΛ0 hε hζ hgmax hαmax hδgraph
  | true =>
    exact exists_windowed_annular_limit_energy_pinching_parameters
        d hd Λ hΛ0 hε hζ hgmax hαmax hδgraph

private theorem joint_select_symmetry_threshold (bounded : Bool)
    {d : ℕ} (hd : 0 < d) (Λ : ℝ) {εann : ℝ} (hεann : 0 < εann) :
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ η : ℝ, 0 < η ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d))
        (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (k : ℕ)
        (M g β δann : ℝ),
      have hv : ∀ j : Fin n, MemW1pWitness 2
        (fun y : EuclideanSpace ℝ (Fin d) => u (a + (2 : ℝ) • y) j)
        ((fun y : EuclideanSpace ℝ (Fin d) => a + (2 : ℝ) • y) ⁻¹' ball o 20) :=
          fun j => (hu j).compAddSmul a two_ne_zero
      have cv : EuclideanSpace ℝ (Fin d) → ℝ := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (parameterJointGood bounded hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have q : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun z s => if cv z < s then s
        else min (3 * s / 2) ((s + 1 / (10 : ℝ) ^ 16) / 2)
      ∀ {M₁ M₂ : ℝ≥0} {Δ : ℝ≥0}
        (L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
        (hF : IsReifenbergSubspaceFamily k Δ (fun z => cv ((2 : ℝ) • z) / 2)
          (fun z s => (L ((2 : ℝ) • z) (2 * s)).map
            (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))))
        (D : Reifenberg.CutoffData (fun z => cv ((2 : ℝ) • z) / 2) M₁ M₂),
      IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      weakSymmetryEnergy hu P₀ a 4 < η →
      (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < η →
      weakSymmetryEnergy hu P₀ a 8 < g →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      Reifenberg.graphBound M₁ M₂ * Δ ≤ 1 / 100000 →
      (∀ z s, 1 / (10 : ℝ) ^ 16 ≤ s → L z s = P₀.toAffineSubspace) →
      (∀ z s, 0 < s → s < 1 / (10 : ℝ) ^ 16 → cv z ≤ s →
        ∃ (y : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
          parameterJointGood bounded hv (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε₀ M y (q z s) ∧
          dist y z < q z s / 2 ∧ q z s ≤ 3 * s / 2 ∧
          Module.finrank ℝ P = k ∧
          weakSymmetryEnergy hv P y ((10 : ℝ) ^ 16 * s) < g ∧
          L z s = AffineSubspace.mk' y P) →
      4 * ((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) /
        (10 : ℝ) ^ 16 ≤ η →
      g ≤ εmid / 4 →
      3 * (4 * (10 : ℝ) ^ 16) ^ d * g +
        2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) ^ 2) *
          ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
            ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ)) < β →
      (200 : ℝ) ^ d * β ≤ δann →
      ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
        ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
        ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) * (100 : ℝ) ^ d *
        Real.sqrt (((2 : ℝ) ^ (2 - (d : ℝ)) * Λ) /
          (16 * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) * Real.sqrt (2 * β) ≤ εann →
      ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ), ‖x - a‖ < 4 →
        (1 / 4 : ℝ) • (x - a) ∈ range (D.limitMap hF) →
        (2 * cv ((1 / 2 : ℝ) • (x - a))) / 100 < r → r ≤ 4 →
        IsQuantitativelySymmetric hu k δann x r ∧
          ¬ IsQuantitativelySymmetric hu (k + 1) εann x r := by
  cases bounded with
  | false =>
    exact exists_pos_symmetry_on_fourfold_reduced_cutoff hd Λ hεann
  | true =>
    exact exists_pos_symmetry_on_fourfold_windowed_reduced_cutoff hd Λ hεann

private theorem joint_parameter_engine (bounded : Bool)
    (d : ℕ) (hd : 0 < d) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    {δann εann ζ : ℝ} (hδann : 0 < δann) (hεann : 0 < εann) (hζ : 0 < ζ) :
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ M₁ M₂ : ℝ≥0, ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (parameterJointGood bounded hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
        Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε₀))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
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
          ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
            parameterJointGood bounded hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
              k g ε₀ M z (q x r) ∧
            dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g ∧
            L x r = AffineSubspace.mk' z P) ∧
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
  dsimp only
  let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
  let εmid := F * εann
  let ε₀ := (2 : ℝ) ^ (d + 1) * εmid
  let ε₁ := F * ε₀
  have hFpos : 0 < F := by dsimp only [F]; positivity
  have hεmid : 0 < εmid := mul_pos hFpos hεann
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
  obtain ⟨ηF, hηF, hsymmetry⟩ :=
    joint_select_symmetry_threshold bounded hd Λ hεann
  let ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let Λv := (2 : ℝ) ^ (2 - (d : ℝ)) * Λ
  let H : ℝ := (10 : ℝ) ^ 16
  let Lpos := 3 * (4 * H) ^ d
  let Npos := 2 * (4 / ((2 : ℝ) ^ d * ω)) * Λv
  let C :=
    ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
      ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
      ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) * (100 : ℝ) ^ d *
        Real.sqrt (Λv / (16 * ω))
  have hLpos : 0 < Lpos := by dsimp only [Lpos, H]; positivity
  have hNpos : 0 ≤ Npos := by
    dsimp only [Npos, Λv, ω]
    positivity
  obtain ⟨β, gmax, αmax, _hβ, hgmax, hαmax, hβδ, hβε, hcaps⟩ :=
    joint_allocate_scalar_budgets d Lpos Npos C H hLpos hNpos
      (by norm_num [H]) hδann hεann hεmid hηF
  let αcap := min αmax (min (1 / 1000 : ℝ) (δann / 808))
  have hαcap : 0 < αcap := by
    dsimp only [αcap]
    positivity
  obtain ⟨M₁, M₂, g, ηE, hE, hg, hgcapped, hηE, hhE, hαcapped, hproduce⟩ :=
    joint_select_energy_parameters bounded d hd Λ hΛ hε₀ hζ hgmax hαcap hδann
  let K10 := ((d : ℝ) / 4) /
    ((10 : ℝ) ^ (-(d : ℝ)) - (16 : ℝ) ^ (-(d : ℝ)))
  have hK10 : 0 < K10 := joint_radial_coefficient_pos hd
  let η := min ηE ηF
  let h := min hE (ηF / (2 * K10))
  have hη : 0 < η := lt_min hηE hηF
  have hh : 0 < h := by dsimp only [h]; positivity
  refine ⟨M₁, M₂, g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hP₀ henergy hupper hanchor hscore houter
  have hscoreE : weakSymmetryEnergy hu P₀ a 4 < ηE :=
    hscore.trans_le (min_le_left _ _)
  have hscoreF : weakSymmetryEnergy hu P₀ a 4 < ηF :=
    hscore.trans_le (min_le_right _ _)
  have hanchorE : M - hE ≤ regularizedDirichletEnergy hu a 1 := by
    have hh' : h ≤ hE := min_le_left _ _
    linarith only [hanchor, hh']
  obtain ⟨L, hF, D, hsmall, hreg, h8, hback, hfine, hpinch⟩ :=
    hproduce n u o hu a P₀ k M hstationary ha hP₀ henergy hupper hanchorE hscoreE
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    (parameterJointGood bounded hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε₀ M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
    Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε₀))
  let α := (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hαold : α ≤ αmax := hαcapped.trans (min_le_left _ _)
  have hαbudget : α ≤ 1 / 1000 :=
    hαcapped.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαerror : 404 * α ≤ δann / 2 := by
    have hh : α ≤ δann / 808 :=
      hαcapped.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hh]
  obtain ⟨hgoodBudget, hplaneBudget, hnormalBudget⟩ := hcaps hgcapped hα0 hαold
  have h16 : ball a 16 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have ha' : dist a o < 1 := ha
    linarith only [ha']
  have hradial := hstationary.radial_energy_le_of_anchor hd measurableSet_ball
    isBounded_ball a (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 10)
    (by norm_num : (10 : ℝ) < 16) h16 hupper hanchor
  have hKh : K10 * h ≤ ηF / 2 := by
    calc
      _ ≤ K10 * (ηF / (2 * K10)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hK10.le
      _ = ηF / 2 := by field_simp [hK10.ne']
  have hradialF : (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < ηF :=
    (hradial.trans hKh).trans_lt (by linarith only [hηF])
  have hplaneBudget' :
      3 * (4 * (10 : ℝ) ^ 16) ^ d * g +
        2 * (((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) ^ 2) *
          ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
            ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ)) < β := by
    convert hplaneBudget using 1
    dsimp only [Lpos, Npos, H, α, Λv, ω]
    ring
  refine ⟨L, hF, D, hsmall, hreg, h8, hback, hfine, ?_⟩
  intro x hx
  obtain ⟨hc0, hcmax, hpositive, hzero⟩ := hpinch x hx
  refine ⟨hc0, hcmax, hpositive, hzero, ?_⟩
  intro r hr hr4
  have hr' : (2 * cv ((1 / 2 : ℝ) • (x - a))) / 100 < r := by
    change min (2 * cv ((1 / 2 : ℝ) • (x - a))) (2 * (1 / (10 : ℝ) ^ 16)) / 100 < r at hr
    change 2 * cv ((1 / 2 : ℝ) • (x - a)) ≤ 2 * (1 / (10 : ℝ) ^ 16) at hcmax
    rwa [min_eq_left hcmax] at hr
  have hxnorm : ‖x - a‖ < 4 := by simpa only [mem_ball, dist_eq_norm] using hx.2
  have hxrange : (1 / 4 : ℝ) • (x - a) ∈ range (D.limitMap hF) := by
    obtain ⟨p, hp⟩ := hx.1
    refine ⟨p, ?_⟩
    have hsub : x - a = (4 : ℝ) • D.limitMap hF p := by
      rw [← hp, add_sub_cancel_left]
    rw [hsub, smul_smul]
    norm_num
  have hsym := hsymmetry n u o hu a P₀ k M g β δann L hF D hstationary ha hP₀
    henergy hscoreF hradialF h8 houter hsmall hback hfine hnormalBudget
    hgoodBudget hplaneBudget' hβδ hβε x r hxnorm hxrange hr' hr4
  refine ⟨hsym.1, hsym.2, ?_⟩
  have hrpos : 0 < r := (div_nonneg hc0 (by norm_num)).trans_lt hr'
  have hcphys : 4 * (cv ((2 : ℝ) • ((1 / 4 : ℝ) • (x - a))) / 2) / 100 ≤ r := by
    rw [smul_smul, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    linarith only [hr']
  obtain ⟨Q, hQnonempty, hQdim, hQapprox⟩ :=
    D.range_fourfold_limitMap_exists_approximating_plane hF a x hx.2 hx.1
      hrpos hr4 hcphys hαbudget
  refine ⟨Q, hQnonempty, hQdim, hQapprox.trans_lt ?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hδann hrpos)).mpr
  have hh := mul_le_mul_of_nonneg_right hαerror hrpos.le
  have hstrict : δann / 2 * r < δann * r := by
    nlinarith only [mul_pos hδann hrpos]
  have hcoef : 404 * (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) *
      (Δ : ℝ) * r = (404 * α) * r := by
    dsimp only [α]
    ring
  rw [hcoef]
  exact hh.trans_lt hstrict


/-- One actual enlarged limit has both reduced-cutoff energy pinching and
all-radii symmetry. At cutoff zero the energy endpoint is its genuine density.
The tolerance gap is explicit; the original source and baseline M are retained.
The returned graph budget belongs to this SAME family and is usable by the
actual fourfold graph theorem. No full annular, covering or packing conclusion
is asserted here. -/
theorem exists_annular_limit_energy_symmetry_parameters
    (d : ℕ) (hd : 0 < d) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    {δann εann ζ : ℝ} (hδann : 0 < δann) (hεann : 0 < εann) (hζ : 0 < ζ) :
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ M₁ M₂ : ℝ≥0, ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (annularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
        Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε₀))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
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
          ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
            annularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3)
              k g ε₀ M z (q x r) ∧
            dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g ∧
            L x r = AffineSubspace.mk' z P) ∧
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
  exact joint_parameter_engine false d hd Λ hΛ hδann hεann hζ

/-- One actual bounded-window family has joint energy, graph-budget, symmetry
and same-ball approximation through physical radius4. The strong outer
nonsymmetry premise is retained, and all scalar choices precede the map. -/
theorem exists_windowed_annular_limit_energy_symmetry_parameters
    (d : ℕ) (hd : 0 < d) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    {δann εann ζ : ℝ} (hδann : 0 < δann) (hεann : 0 < εann) (hζ : 0 < ζ) :
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ M₁ M₂ : ℝ≥0, ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (o : EuclideanSpace ℝ (Fin d))
        (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) (ball o 20))
        (a : EuclideanSpace ℝ (Fin d)) (P₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
        (k : ℕ) (M : ℝ),
      IsDomainStationary hu → a ∈ ball o 1 → Module.finrank ℝ P₀ = k →
      (∫ y in ball o 20, weakEnergyDensity hu y) ≤ Λ →
      regularizedDirichletEnergy hu a 16 ≤ M →
      M - h ≤ regularizedDirichletEnergy hu a 1 →
      weakSymmetryEnergy hu P₀ a 4 < η →
      ¬ IsQuantitativelySymmetric hu (k + 1) (3 * ε₁) a 10 →
      have hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
      have cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
        (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
        (P₀ : Set (EuclideanSpace ℝ (Fin d)))
      have Δ := Real.toNNReal (40000 * (10 : ℝ) ^ 13 *
        Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * g / ε₀))
      have q := fun x r => if cv x < r then r
        else min (3 * r / 2) ((r + 1 / (10 : ℝ) ^ 16) / 2)
      ∃ L : EuclideanSpace ℝ (Fin d) → ℝ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      ∃ hF : IsReifenbergSubspaceFamily k Δ (fun x => cv ((2 : ℝ) • x) / 2)
        (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
          (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))),
      ∃ D : Reifenberg.CutoffData (fun x => cv ((2 : ℝ) • x) / 2) M₁ M₂,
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
          ∃ (z : EuclideanSpace ℝ (Fin d)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
            windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1
              k g ε₀ M z (q x r) ∧
            dist z x < q x r / 2 ∧ q x r ≤ 3 * r / 2 ∧
            Module.finrank ℝ P = k ∧
            weakSymmetryEnergy hw P z ((10 : ℝ) ^ 16 * r) < g ∧
            L x r = AffineSubspace.mk' z P) ∧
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
  exact joint_parameter_engine true d hd Λ hΛ hδann hεann hζ


/-- One actual bounded-window Gram family has joint energy pinching,
graph budget, all-radii symmetry and bilateral approximation through physical
radius 4. The original Good tolerance g, the selected score 7g and retained
normal anchors remain distinct. All scalar choices precede the map and rank.
The full selected-plane minimization and spatial-fit tuple is retained on this
same L,hF,D. No earlier-carrier identity, covering or packing is asserted.
The cutoff bounds precede all energy and annular tolerance requests.
The same output also retains the approximation coefficient and selected-plane
score budget already proved during this construction. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_energy_symmetry_with_plane_bounds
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
  obtain ⟨M₁, M₂, henergyParameters⟩ :=
    exists_fixed_cutoff_bounds_windowed_annular_gram_energy_pinching d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  dsimp only
  let F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
  let εmid := F * εann
  let ε₀ := (2 : ℝ) ^ (d + 1) * εmid
  let ε₁ := F * ε₀
  have hFpos : 0 < F := by dsimp only [F]; positivity
  have hεmid : 0 < εmid := mul_pos hFpos hεann
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; positivity
  obtain ⟨ηF, hηF, hsymmetry⟩ :=
    exists_pos_symmetry_on_fourfold_windowed_reduced_cutoff_of_normal_shifts hd Λ hεann
  let ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let Λv := (2 : ℝ) ^ (2 - (d : ℝ)) * Λ
  let H : ℝ := (10 : ℝ) ^ 16
  let Lpos := 7 * (3 * (4 * H) ^ d)
  let Npos := 2 * (4 / ((2 : ℝ) ^ d * ω)) * Λv
  let C :=
    ((d : ℝ) * (48 * (d : ℝ) + 2) * (16 : ℝ) ^ d *
      ((2 : ℝ) ^ (1 - (d : ℝ)) + (3 : ℝ) ^ (1 - (d : ℝ))) /
      ((2 : ℝ) ^ (-(d : ℝ)) - (3 : ℝ) ^ (-(d : ℝ)))) * (100 : ℝ) ^ d *
        Real.sqrt (Λv / (16 * ω))
  have hLpos : 0 < Lpos := by dsimp only [Lpos, H]; positivity
  have hNpos : 0 ≤ Npos := by
    dsimp only [Npos, Λv, ω]
    positivity
  obtain ⟨β, gmax, αmax, hβ, hgmax, hαmax, hβδ, hβε, hcaps⟩ :=
    joint_allocate_scalar_budgets d Lpos Npos C H hLpos hNpos
      (by norm_num [H]) hδann hεann hεmid hηF
  let αcap := min αmax (min (1 / 1000 : ℝ) (δann / 808))
  have hαcap : 0 < αcap := by
    dsimp only [αcap]
    positivity
  obtain ⟨g, ηE, hE, hg, hgcapped, hηE, hhE, hαcapped, hproduce⟩ :=
    henergyParameters Λ hΛ hε₀ hζ hgmax hαcap hδann
  let K10 := ((d : ℝ) / 4) /
    ((10 : ℝ) ^ (-(d : ℝ)) - (16 : ℝ) ^ (-(d : ℝ)))
  have hK10 : 0 < K10 := joint_radial_coefficient_pos hd
  let η := min ηE ηF
  let h := min hE (ηF / (2 * K10))
  have hη : 0 < η := lt_min hηE hηF
  have hh : 0 < h := by dsimp only [h]; positivity
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  have hscoreE : weakSymmetryEnergy hu P₀ a 4 < ηE :=
    hscore.trans_le (min_le_left _ _)
  have hscoreF : weakSymmetryEnergy hu P₀ a 4 < ηF :=
    hscore.trans_le (min_le_right _ _)
  have hanchorE : M - hE ≤ regularizedDirichletEnergy hu a 1 := by
    have hh' : h ≤ hE := min_le_left _ _
    linarith only [hanchor, hh']
  obtain ⟨L, hF, D, hsmall, hreg, h8, hback, hfine, hpinch⟩ :=
    hproduce n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchorE hscoreE
  let hw := fun j => (hu j).compAddSmul a (by norm_num : (2 : ℝ) ≠ 0)
  let cv := witnessRadiusEnvelope (1 / 2) (1 / (10 : ℝ) ^ 16)
    (windowedAnnularGoodRadius hw (ball (0 : EuclideanSpace ℝ (Fin d)) 3) 1 k g ε₀ M)
    (P₀ : Set (EuclideanSpace ℝ (Fin d)))
  let Δ := Real.toNNReal ((10 : ℝ) ^ 13 *
    (40000 * Real.sqrt ((8 * (10 : ℝ) ^ 13) ^ d * (7 * g) / ε₀) +
      16 * (10 : ℝ) ^ 16 * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)))
  let α := (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)
  let ξ := H * Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hξ0 : 0 ≤ ξ := by dsimp only [ξ, H]; positivity
  have hαle : α ≤ α + ξ := le_add_of_nonneg_right hξ0
  have hαeff : α + ξ ≤ αcap := hαcapped k hk
  have hαold : α + ξ ≤ αmax := hαeff.trans (min_le_left _ _)
  have hαbudget : α ≤ 1 / 1000 :=
    hαle.trans (hαeff.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαerror : 404 * α ≤ δann / 2 := by
    have hh : α ≤ δann / 808 :=
      hαle.trans (hαeff.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [hh]
  obtain ⟨hgoodBudget, hplaneBudget, hnormalEffective⟩ :=
    hcaps hgcapped (add_nonneg hα0 hξ0) hαold
  have hnormalBudget : 4 * α / H ≤ ηF :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hαle (by norm_num : (0 : ℝ) ≤ 4))
      (by norm_num [H] : 0 ≤ H)).trans hnormalEffective
  have h16 : ball a 16 ⊆ ball o 20 := by
    apply ball_subset_ball'
    have ha' : dist a o < 1 := ha
    linarith only [ha']
  have hradial := hstationary.radial_energy_le_of_anchor hd measurableSet_ball
    isBounded_ball a (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 10)
    (by norm_num : (10 : ℝ) < 16) h16 hupper hanchor
  have hKh : K10 * h ≤ ηF / 2 := by
    calc
      _ ≤ K10 * (ηF / (2 * K10)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hK10.le
      _ = ηF / 2 := by field_simp [hK10.ne']
  have hradialF : (∫ y in ball a 10, ‖weakDifferential hu y (y - a)‖ ^ 2) < ηF :=
    (hradial.trans hKh).trans_lt (by linarith only [hηF])
  have hplaneBudget' :
      3 * (4 * (10 : ℝ) ^ 16) ^ d * (7 * g) +
        2 * ((((33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ)) + ξ) ^ 2) *
          ((4 / ((2 : ℝ) ^ d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1))) *
            ((2 : ℝ) ^ (2 - (d : ℝ)) * Λ)) < β := by
    convert hplaneBudget using 1
    dsimp only [Lpos, Npos, H, α, Λv, ω]
    ring
  have hβann : β ≤ δann := by
    have h200 : (1 : ℝ) ≤ (200 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hmul : β ≤ (200 : ℝ) ^ d * β := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h200 hβ.le
    exact hmul.trans hβδ
  refine ⟨L, hF, D, hαbudget, hplaneBudget'.trans_le hβann,
    hsmall, hreg, h8, hback, hfine, ?_⟩
  intro x hx
  obtain ⟨hc0, hcmax, hpositive, hzero⟩ := hpinch x hx
  refine ⟨hc0, hcmax, hpositive, hzero, ?_⟩
  intro r hr hr4
  have hr' : (2 * cv ((1 / 2 : ℝ) • (x - a))) / 100 < r := by
    change min (2 * cv ((1 / 2 : ℝ) • (x - a))) (2 * (1 / (10 : ℝ) ^ 16)) / 100 < r at hr
    change 2 * cv ((1 / 2 : ℝ) • (x - a)) ≤ 2 * (1 / (10 : ℝ) ^ 16) at hcmax
    rwa [min_eq_left hcmax] at hr
  have hxnorm : ‖x - a‖ < 4 := by simpa only [mem_ball, dist_eq_norm] using hx.2
  have hxrange : (1 / 4 : ℝ) • (x - a) ∈ range (D.limitMap hF) := by
    obtain ⟨p, hp⟩ := hx.1
    refine ⟨p, ?_⟩
    have hsub : x - a = (4 : ℝ) • D.limitMap hF p := by
      rw [← hp, add_sub_cancel_left]
    rw [hsub, smul_smul]
    norm_num
  have hgσ : g ≤ 7 * g := by linarith only [hg]
  have hsym := hsymmetry n u o hu a P₀ k M g (7 * g) ξ β δann L hF D hξ0 hgσ
    hstationary ha hP₀ henergy hscoreF hradialF h8 houter hsmall hback
    (fun z s hs hscap hcs => by
      obtain ⟨y, P, v, hGood, hyz, hq, hP, _hmin, hn, hS, hshift, _hv, _hfit, hL⟩ :=
        hfine z s hs hscap hcs
      refine ⟨y, P, v, hGood, hyz, hq, hP, hS, hn, ?_, hL⟩
      have hχsq : (Real.sqrt (12 * ((k : ℝ) + 1) * g / ε₀)) ^ 2 =
          12 * ((k : ℝ) + 1) * g / ε₀ := Real.sq_sqrt (by positivity)
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hξ0 hs.le)).mp
      calc
        ‖v - y‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * ((10 : ℝ) ^ 16 * s) ^ 2 * g / ε₀ :=
          hshift
        _ = (ξ * s) ^ 2 := by
          dsimp only [ξ, H]
          simp only [mul_pow, hχsq]
          ring)
    hnormalBudget hgoodBudget hplaneBudget' hβδ hβε x r hxnorm hxrange hr' hr4
  refine ⟨hsym.1, hsym.2, ?_⟩
  have hrpos : 0 < r := (div_nonneg hc0 (by norm_num)).trans_lt hr'
  have hcphys : 4 * (cv ((2 : ℝ) • ((1 / 4 : ℝ) • (x - a))) / 2) / 100 ≤ r := by
    rw [smul_smul, show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    linarith only [hr']
  obtain ⟨Q, hQnonempty, hQdim, hQapprox⟩ :=
    D.range_fourfold_limitMap_exists_approximating_plane hF a x hx.2 hx.1
      hrpos hr4 hcphys hαbudget
  refine ⟨Q, hQnonempty, hQdim, hQapprox.trans_lt ?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hδann hrpos)).mpr
  have hh := mul_le_mul_of_nonneg_right hαerror hrpos.le
  have hstrict : δann / 2 * r < δann * r := by
    nlinarith only [mul_pos hδann hrpos]
  have hcoef : 404 * (33000 * (Reifenberg.graphBound M₁ M₂ : ℝ) + 4) *
      (Δ : ℝ) * r = (404 * α) * r := by
    dsimp only [α]
    ring
  rw [hcoef]
  exact hh.trans_lt hstrict


/-- Forget only the assigned-plane scalar bounds from the stronger one-family
construction. The original public joint energy/symmetry contract is unchanged. -/
theorem exists_fixed_cutoff_bounds_windowed_annular_gram_energy_symmetry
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
    exists_fixed_cutoff_bounds_windowed_annular_gram_energy_symmetry_with_plane_bounds d hd
  refine ⟨M₁, M₂, ?_⟩
  intro Λ hΛ δann εann ζ hδann hεann hζ
  obtain ⟨g, η, h, hg, hη, hh, hfamily⟩ := hparameters Λ hΛ hδann hεann hζ
  refine ⟨g, η, h, hg, hη, hh, ?_⟩
  intro n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  obtain ⟨L, hF, D, _hα, _hplane, hrest⟩ :=
    hfamily n u o hu a P₀ k M hstationary ha hk hP₀ henergy hupper hanchor hscore houter
  exact ⟨L, hF, D, hrest⟩


/-- The original joint-parameter contract follows by selecting the fixed
cutoff bounds first. Its actual family, rank-uniform thresholds and strong
outer nonsymmetry requirement are unchanged. -/
theorem exists_windowed_annular_gram_limit_energy_symmetry_parameters
    (d : ℕ) (hd : 0 < d) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    {δann εann ζ : ℝ} (hδann : 0 < δann) (hεann : 0 < εann) (hζ : 0 < ζ) :
    have F : ℝ := (192 * (d : ℝ) + 8) * (4 : ℝ) ^ d + 1
    have εmid := F * εann
    have ε₀ := (2 : ℝ) ^ (d + 1) * εmid
    have ε₁ := F * ε₀
    ∃ M₁ M₂ : ℝ≥0, ∃ g η h : ℝ, 0 < g ∧ 0 < η ∧ 0 < h ∧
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
    exists_fixed_cutoff_bounds_windowed_annular_gram_energy_symmetry d hd
  exact ⟨M₁, M₂, hparameters Λ hΛ hδann hεann hζ⟩

end DeGiorgi
end
