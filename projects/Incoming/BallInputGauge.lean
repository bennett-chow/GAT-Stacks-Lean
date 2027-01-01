/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialGeometricRicci
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import Mathlib.Tactic.Module

/-! # The affine segment in the outgoing Sobolev estimate

A proper endpoint has a positive ambient representative. Changing to that
representative changes the evolving potential by the corresponding fraction
of a fixed smooth function on the compact resolution.
-/

open Set Filter Manifold DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm (pullback pullback_add pullback_smul)
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [CompactSpace M]

attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)

/-- The endpoint identity is needed only on the regular open. The initial trace
is measured in the gauge of the determinant barrier, before the correction. -/
theorem outgoing_sobolev_gauge (Ω : TopologicalSpace.Opens M)
    (A B : DifferentialForm II M 2) (ρ : DifferentialForm II Ω 2)
    (g : ℝ → SmoothRiemannianMetric II Ω) (F : ℝ → Ω → ℝ) (U : M → ℝ)
    (b : C^∞⟮II, M; ℝ⟯) (T : ℝ) (hT : 0 < T)
    (hU : Continuous U) (ε : ℝ → ℝ) (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (trace : ∀ᶠ t in 𝓝[>] 0, ∀ x : Ω, |F t x - U x| ≤ ε t)
    (smooth : ∀ t ∈ Ioo 0 T, ContMDiff II 𝓘(ℝ) ∞ (F t))
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) :
    let j := (Subtype.val : Ω → M)
    let R := fun α : DifferentialForm II M 2 => pullback j contMDiff_subtype_val α
    let J := canonicalRealTangentJ (E := E) (M := Ω)
    let hb : ContMDiff II 𝓘(ℝ) ∞ (b ∘ j) := b.contMDiff.comp contMDiff_subtype_val
    R B = R A - (2 * T) • ρ + manifoldDdc J (b ∘ j) hb →
    (∀ t (ht : t ∈ Ioo 0 T), canonicalFundamentalForm (g t) =
      R A - (2 * t) • ρ + manifoldDdc J (F t) (smooth t ht)) →
    ∃ (φ : ℝ → C^∞⟮II, Ω; ℝ⟯) (L : ℝ), 0 ≤ L ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ x, |φ t x| ≤ L) ∧
        CanonicalKahlerPotential.IsKahler (g t) ∧
        canonicalFundamentalForm (g t) =
          R ((1 - t / T) • A + (t / T) • B) + manifoldDdc J (φ t) (φ t).contMDiff := by
  intro j R J hb hend hω
  classical
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hU.continuousOn
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    b.contMDiff.continuous.continuousOn
  let q : ∀ t ∈ Ioo 0 T, C^∞⟮II, Ω; ℝ⟯ := fun t ht =>
    ⟨_, contMDiff_affine (smooth t ht) hb (-(t / T)) 0⟩
  let φ : ℝ → C^∞⟮II, Ω; ℝ⟯ := fun t =>
    if ht : t ∈ Ioo 0 T then q t ht else ContMDiffMap.const 0
  refine ⟨φ, 1 + |L| + |K|, by positivity, ?_⟩
  have h₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [trace, h₀, (gt_mem_nhds hT).filter_mono nhdsWithin_le_nhds,
    hε.eventually (gt_mem_nhds zero_lt_one)] with t ht hp htT hεt
  have ht' : t ∈ Ioo 0 T := ⟨hp, htT⟩
  have hs := div_pos hp hT
  have hsmall := (div_le_one hT).mpr htT.le
  have hq : φ t = q t ht' := by simp only [φ, dite_eq_left ht']
  rw [hq]
  refine ⟨?_, hg t ht', ?_⟩
  · intro x
    change |F t x + -(t / T) * b (j x) + 0| ≤ _
    rw [add_zero]
    have hu : |U (j x)| ≤ |L| := by
      rw [← Real.norm_eq_abs]
      exact (hL _ (mem_univ _)).trans (le_abs_self _)
    have hqbound : |b (j x)| ≤ |K| := by
      rw [← Real.norm_eq_abs]
      exact (hK _ (mem_univ _)).trans (le_abs_self _)
    have hf : |F t x| ≤ 1 + |L| := by
      rw [← sub_add_cancel (F t x) (U (j x))]
      exact (abs_add_le _ _).trans (add_le_add ((ht x).trans hεt.le) hu)
    refine (abs_add_le _ _).trans (add_le_add hf ?_)
    rw [abs_mul, abs_neg, abs_of_pos hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hsmall).trans hqbound
  have hr : R ((1 - t / T) • A + (t / T) • B) = (1 - t / T) • R A + (t / T) • R B := by
    dsimp only [R]
    rw [pullback_add, pullback_smul, pullback_smul]
  have he : t / T * (2 * T) = 2 * t := by
    linarith only [div_mul_cancel₀ t hT.ne']
  rw [hω t ht', hr, hend, smul_add (t / T), smul_sub, smul_smul, he]
  have hd : manifoldDdc J (q t ht') (q t ht').contMDiff =
      manifoldDdc J (F t) (smooth t ht') + -(t / T) • manifoldDdc J (b ∘ j) hb :=
    manifoldDdc_affine (smooth t ht') hb (-(t / T)) 0
      (contMDiff_affine (smooth t ht') hb (-(t / T)) 0)
  rw [hd]
  module

end MMPCheck.Projective
