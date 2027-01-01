/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SmoothSeqParabolicRescaleSplit

/-! # Child (a3) of (R1-a): the row Nash entropy is scale invariant (J392)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.657–659 (`𝒩_{(μ_{i,t})}(τ)`), for the
parabolically rescaled rows `g'_{i,t} = λ² g_{i, λ⁻² t}` of `SmoothSeqParabolicRescaleSplit.lean`.

`rowNashParabolicRescale : RowNashParabolicRescaleStatement n`: if conjugate heat flows `μ'_i`
of the rescaled rows integrate like `μ_{i, λ⁻² ·}` (`IntegralMatch`), then
`𝒩_{(μ'_{i,t})}(λ² τ) = 𝒩_{(μ_{i,t})}(τ)` for every `τ`.

*Proof.* The domain conditions agree (`-λ² τ ∈ (-λ² T_i, 0) ↔ -τ ∈ (-T_i, 0)`), so both sides
are junk `0` together. Otherwise the rescaled kernel is `K'(y, -λ²τ/2; z, -λ²τ) =
(λ²)^{-n/2} K_i(y, -τ/2; z, -τ)`, so by `IntegralMatch` at `-λ²τ/2` the reproduction density is
`v' = (λ²)^{-n/2} v`, where `v(z) = ∫ K_i(y, -τ/2; z, -τ) dμ_{i,-τ/2}(y) > 0` (the kernel is
positive and continuous on the compact `M_i`, `μ_{i,-τ/2}` a probability measure). Then
`-log v' - (n/2) log(4π λ² τ) = -log v - (n/2) log(4πτ)` pointwise, and `IntegralMatch` at
`-λ²τ` turns the outer integral into the original one. No volume scaling is needed.

No route through hstar, `NashTransferCoreStatement'`, `NashRowOriginalRadius*`, `Lem_tdrrm`(g),
SC / FX inputs or `Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

namespace SmoothSeq.ParabolicRescaleRow

variable {n : ℕ} [NeZero n] (S : SmoothSeq n) (lam : ℝ≥0) [NeZero lam] (i : ℕ)

/-- `t ∈ (-T_i, 0)` gives `λ² t ∈ (-λ² T_i, 0)`. -/
theorem mul_mem_lifespan {t : ℝ} (ht : t ∈ limitTimes (S.T i)) :
    (lam : ℝ) ^ 2 * t ∈ limitTimes (lifespan S lam i) := by
  have hl : 0 < (lam : ℝ) ^ 2 := sq_scale_pos
  have hc : ENNReal.ofReal ((lam : ℝ) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hl).ne'
  refine ⟨mul_neg_of_pos_of_neg hl ht.1, ?_⟩
  have he : ENNReal.ofReal (-((lam : ℝ) ^ 2 * t)) =
      ENNReal.ofReal ((lam : ℝ) ^ 2) * ENNReal.ofReal (-t) := by
    rw [← ENNReal.ofReal_mul hl.le, mul_neg]
  rw [he]
  exact (ENNReal.mul_lt_mul_iff_right hc ENNReal.ofReal_ne_top).mpr ht.2

/-- Integrals against the row measures only see the time, not its membership proof, and
pointwise equal integrands. -/
theorem integral_row_congr {t t' : limitTimes (S.T i)} (h : (t : ℝ) = t')
    {f f' : S.M i → ℝ} (hf : ∀ x, f x = f' x) :
    ∫ x : (S.rowFlow i).Slice t, f x ∂((S.μ i).probability t : Measure _) =
      ∫ x : (S.rowFlow i).Slice t', f' x ∂((S.μ i).probability t' : Measure _) := by
  obtain rfl : t = t' := Subtype.ext h
  exact integral_congr_ae (Eventually.of_forall hf)

end SmoothSeq.ParabolicRescaleRow

open SmoothSeq.ParabolicRescaleRow

/-- **The reproduction density of a row is positive**: for `0 < τ` with `-τ, -τ/2 ∈ (-T_i, 0)`,
`v(z) = ∫ K_i(y, -τ/2; z, -τ) dμ_{i,-τ/2}(y) > 0` at every `z`. -/
theorem SmoothSeq.rowNash_density_pos {n : ℕ} [NeZero n] (S : SmoothSeq n) (i : ℕ) {τ : ℝ}
    (hτ : 0 < τ) (h1 : -τ ∈ limitTimes (S.T i)) (h2 : -(τ / 2) ∈ limitTimes (S.T i))
    (z : S.M i) :
    0 < ∫ y : (S.rowFlow i).Slice ⟨-(τ / 2), h2⟩, S.K i y (-(τ / 2)) z (-τ)
      ∂((S.μ i).probability ⟨-(τ / 2), h2⟩ : Measure _) := by
  have hK : IsEvolvingHeatKernel (S.g i) (-τ) (-(τ / 2)) (S.K i) :=
    S.isKernel i (-τ) (-(τ / 2)) (by linarith) ((limitTimes_ordConnected _).out h1 h2)
  have hpos : ∀ y : S.M i, 0 < S.K i y (-(τ / 2)) z (-τ) := fun y =>
    hK.positive _ _ le_rfl (by linarith) le_rfl y z
  have hcont : Continuous fun y : S.M i => S.K i y (-(τ / 2)) z (-τ) :=
    (continuous_of_kernelSmoothOn hK.smooth le_rfl (by linarith) le_rfl).comp
      (continuous_id.prodMk continuous_const)
  have : BorelSpace (S.M i) := borelSpace_borelOf (S.M i)
  have hprob : IsProbabilityMeasure (ProbabilityMeasure.toMeasure
      ((S.μ i).probability ⟨-(τ / 2), h2⟩) : Measure (S.M i)) :=
    ((S.μ i).probability ⟨-(τ / 2), h2⟩).prop
  change 0 < ∫ y : S.M i, S.K i y (-(τ / 2)) z (-τ)
    ∂(ProbabilityMeasure.toMeasure ((S.μ i).probability ⟨-(τ / 2), h2⟩) : Measure (S.M i))
  have hint : Integrable (fun y : S.M i => S.K i y (-(τ / 2)) z (-τ))
      (ProbabilityMeasure.toMeasure ((S.μ i).probability ⟨-(τ / 2), h2⟩) : Measure (S.M i)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) hint]
  have hsupp : Function.support (fun y : S.M i => S.K i y (-(τ / 2)) z (-τ)) = univ :=
    eq_univ_of_forall fun y => (hpos y).ne'
  rw [hsupp, measure_univ]
  exact one_pos

/-- **Child (a3) of (R1-a) holds**: the row Nash entropy is invariant under the parabolic
rescaling `g'_{i,t} = λ² g_{i, λ⁻² t}`, `𝒩'(λ² τ) = 𝒩(τ)`. -/
theorem rowNashParabolicRescale (n : ℕ) [NeZero n] : RowNashParabolicRescaleStatement n := by
  intro S lam _ μ' hvar hmatch i τ
  have hl : 0 < (lam : ℝ) ^ 2 := sq_scale_pos
  have hl0 : (lam : ℝ) ≠ 0 := fun h => hl.ne' (by rw [h]; ring)
  by_cases hτ : 0 < τ ∧ -τ ∈ limitTimes (S.T i) ∧ -(τ / 2) ∈ limitTimes (S.T i)
  · obtain ⟨hτ0, h1, h2⟩ := hτ
    have h1' : -((lam : ℝ) ^ 2 * τ) ∈ limitTimes (lifespan S lam i) := by
      have h := mul_mem_lifespan S lam i h1
      rwa [mul_neg] at h
    have h2' : -((lam : ℝ) ^ 2 * τ / 2) ∈ limitTimes (lifespan S lam i) := by
      have h := mul_mem_lifespan S lam i h2
      convert h using 1
      ring
    have hc : 0 < (lam : ℝ) ^ 2 * τ ∧
        -((lam : ℝ) ^ 2 * τ) ∈ limitTimes ((seq S lam μ' hvar).T i) ∧
        -((lam : ℝ) ^ 2 * τ / 2) ∈ limitTimes ((seq S lam μ' hvar).T i) :=
      ⟨mul_pos hl hτ0, h1', h2'⟩
    have hc' : 0 < τ ∧ -τ ∈ limitTimes (S.T i) ∧ -(τ / 2) ∈ limitTimes (S.T i) := ⟨hτ0, h1, h2⟩
    rw [SmoothSeq.rowNash, dite_eq_left_of_eq_true (eq_true hc), SmoothSeq.rowNash,
      dite_eq_left_of_eq_true (eq_true hc')]
    congr 1
    refine (hmatch i ⟨_, h1'⟩ _).trans (integral_row_congr S i ?_ fun z => ?_)
    · change -((lam : ℝ) ^ 2 * τ) / (lam : ℝ) ^ 2 = -τ
      field_simp
    -- the inner integral: `v'(z) = (λ²)^{-n/2} v(z)`
    have hinner := hmatch i ⟨_, h2'⟩ fun y =>
      SmoothSeq.ParabolicRescaleRow.kernel S lam i y (-((lam : ℝ) ^ 2 * τ / 2)) z
        (-((lam : ℝ) ^ 2 * τ))
    have hv : (∫ y : (S.rowFlow i).Slice ⟨((⟨-((lam : ℝ) ^ 2 * τ / 2), h2'⟩ :
          limitTimes (lifespan S lam i)) : ℝ) / (lam : ℝ) ^ 2, div_mem S lam i h2'⟩,
          SmoothSeq.ParabolicRescaleRow.kernel S lam i y (-((lam : ℝ) ^ 2 * τ / 2)) z
            (-((lam : ℝ) ^ 2 * τ))
          ∂((S.μ i).probability ⟨((⟨-((lam : ℝ) ^ 2 * τ / 2), h2'⟩ :
            limitTimes (lifespan S lam i)) : ℝ) / (lam : ℝ) ^ 2, div_mem S lam i h2'⟩ :
              Measure _)) =
        ((lam : ℝ) ^ 2) ^ (-(n : ℝ) / 2) * ∫ y : (S.rowFlow i).Slice ⟨-(τ / 2), h2⟩,
          S.K i y (-(τ / 2)) z (-τ) ∂((S.μ i).probability ⟨-(τ / 2), h2⟩ : Measure _) := by
      rw [← integral_const_mul]
      refine integral_row_congr S i ?_ fun y => ?_
      · change -((lam : ℝ) ^ 2 * τ / 2) / (lam : ℝ) ^ 2 = -(τ / 2)
        field_simp
      · simp only [SmoothSeq.ParabolicRescaleRow.kernel, rescaledKernel, zero_add]
        congr 2
        · field_simp
        · field_simp
    change -Real.log (∫ y : (flow S lam i).Slice ⟨-((lam : ℝ) ^ 2 * τ / 2), h2'⟩,
        SmoothSeq.ParabolicRescaleRow.kernel S lam i y (-((lam : ℝ) ^ 2 * τ / 2)) z
          (-((lam : ℝ) ^ 2 * τ))
        ∂((μ' i).probability ⟨-((lam : ℝ) ^ 2 * τ / 2), h2'⟩ : Measure _)) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * ((lam : ℝ) ^ 2 * τ)) = _
    rw [hinner, hv, Real.log_mul (Real.rpow_pos_of_pos hl _).ne'
      (S.rowNash_density_pos i hτ0 h1 h2 z).ne', Real.log_rpow hl,
      show 4 * Real.pi * ((lam : ℝ) ^ 2 * τ) = (lam : ℝ) ^ 2 * (4 * Real.pi * τ) by ring,
      Real.log_mul hl.ne' (by positivity)]
    ring
  · have hneg : ¬(0 < (lam : ℝ) ^ 2 * τ ∧
        -((lam : ℝ) ^ 2 * τ) ∈ limitTimes ((seq S lam μ' hvar).T i) ∧
        -((lam : ℝ) ^ 2 * τ / 2) ∈ limitTimes ((seq S lam μ' hvar).T i)) := by
      rintro ⟨hp, h1', h2'⟩
      refine hτ ⟨(mul_pos_iff_of_pos_left hl).mp hp, ?_, ?_⟩
      · have h := div_mem S lam i h1'
        have e : -((lam : ℝ) ^ 2 * τ) / (lam : ℝ) ^ 2 = -τ := by field_simp
        rwa [e] at h
      · have h := div_mem S lam i h2'
        have e : -((lam : ℝ) ^ 2 * τ / 2) / (lam : ℝ) ^ 2 = -(τ / 2) := by field_simp
        rwa [e] at h
    rw [SmoothSeq.rowNash, dite_eq_right_of_eq_false (eq_false hneg), SmoothSeq.rowNash,
      dite_eq_right_of_eq_false (eq_false hτ)]

end RicciFlow.Bamler.Structure
