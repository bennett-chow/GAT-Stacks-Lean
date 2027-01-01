/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GeometricPatternCover
import RicciFlow.Combinatorics.SetFamily.BoundedPatternCover

/-! # Assembling actual covers over all bounded scale patterns

This separates the finite geometric assembly from the entropy argument
that produces a uniform bound on exceptional scales. Staticity uses the
explicitly normalized contract throughout.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

open Classical in
/-- A pointwise bound on exceptional scales gives an actual cover of the
normalized stratum. The extra polynomial factor counts all support sizes
up to q. The construction works at m=0 by using m+1 as the ambient number
of pattern positions. All geometric covers and their centers are produced;
only the exceptional-scale bound and original geometric data are inputs. -/
theorem exists_finset_stratum_cover_of_bad_scale_count
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ r₁ : ℝ} {r₂ : ℝ≥0∞} (k : ℕ) (o : M × ℝ)
    (R : ℝ≥0) (hR : 0 < (R : ℝ)) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (m q : ℕ) (bad : ℕ → M × ℝ → Prop)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedWeakQuantitativeStratum S K ε k r₁ r₂ ∩
      kernelParabolicBall hK o R)
    (hcount : ∀ z ∈ Q, ((Finset.range m).filter (fun j => bad j z)).card ≤ q)
    (hscales : ∀ j < m, ∀ z ∈ Q, ¬ bad j z → r₁ < σ ^ (j + 1) * R ∧
      ENNReal.ofReal (σ ^ (j + 1) * R) < r₂)
    (hss : ∀ j < m, ∀ z ∈ Q, ¬ bad j z →
      IsAlmostSelfsimilar S K z.2 δ (σ ^ (j + 1) * R) z.1)
    (hanchor : ∀ j < m, ∀ z ∈ Q, -Y ≤ pointedNashEntropy S.base.metric K
      (z.2 - (σ ^ (j + 1) * R) ^ 2) z.2 z.1)
    (ha : ∀ j < m, ∀ z ∈ Q, ¬ bad j z →
      a ≤ splittingStart z.2 δ (σ ^ (j + 1) * R))
    (hrough : ∀ j < m, ∀ z ∈ Q, a ≤ z.2 - 2 * (σ ^ (j + 1) * R) ^ 2)
    (hao : a ≤ o.2 - 2 * (R : ℝ) ^ 2) :
    let σ₀ : ℝ≥0 := ⟨σ, hσ.1.le⟩
    let G := max 1 (parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
      (σ⁻¹) ^ k)
    let H := max 1 (transportCoveringConstant (Module.finrank ℝ E) 1 1 1 1 /
      σ ^ (Module.finrank ℝ E + 2))
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ ((q + 1) * (m + 1) ^ q : ℕ) * H ^ (q + 1) * G ^ m ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (σ₀ ^ (m + 1) * R) := by
  classical
  dsimp only
  let σ₀ : ℝ≥0 := ⟨σ, hσ.1.le⟩
  let G := max 1 (parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
    (σ⁻¹) ^ k)
  let H := max 1 (transportCoveringConstant (Module.finrank ℝ E) 1 1 1 1 /
    σ ^ (Module.finrank ℝ E + 2))
  let B := H ^ (q + 1) * G ^ m
  have hB : 0 ≤ B := mul_nonneg
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  let pattern := fun z : M × ℝ => (Finset.range m).filter (fun j => bad j z)
  let U := fun z => kernelParabolicBall hK z (σ₀ ^ (m + 1) * R)
  have hpattern (z : M × ℝ) (hz : z ∈ Q) :
      pattern z ⊆ Finset.range (m + 1) ∧ (pattern z).card ≤ q := by
    refine ⟨?_, hcount z hz⟩
    intro j hj
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  have hcells (p : Finset ℕ) (_hp : p ⊆ Finset.range (m + 1)) (hpq : p.card ≤ q) :
      ∃ v : Finset (M × ℝ), (v : Set (M × ℝ)) ⊆ {z ∈ Q | pattern z = p} ∧
        (v.card : ℝ) ≤ B ∧ {z ∈ Q | pattern z = p} ⊆ ⋃ z ∈ v, U z := by
    let C := {z ∈ Q | pattern z = p}
    change ∃ v : Finset (M × ℝ), (v : Set (M × ℝ)) ⊆ C ∧
      (v.card : ℝ) ≤ B ∧ C ⊆ ⋃ z ∈ v, U z
    by_cases hC : C = ∅
    · rw [hC]
      exact ⟨∅, by simp, by simpa only [Finset.card_empty, Nat.cast_zero] using hB, by simp⟩
    obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hC
    have hmark (z : M × ℝ) (hz : z ∈ C) (j : ℕ) (hj : j < m) :
        j ∈ p ↔ bad j z := by
      rw [← hz.2]
      simp only [pattern, Finset.mem_filter, Finset.mem_range, hj, true_and]
    have hpc : ((Finset.range m).filter (fun j => j ∈ p)).card ≤ q := by
      apply (Finset.card_le_card ?_).trans hpq
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    exact exists_finset_selfsimilar_pattern_cover k o R hR hσ hS hK hg hflow hcarrier
      hε hsmall m q (fun j => j ∈ p) hpc C (fun _ hz => hQ hz.1)
      (fun j hj hpj => hscales j hj z₀ hz₀.1 (fun hb => hpj ((hmark z₀ hz₀ j hj).mpr hb)))
      (fun j hj hpj z hz => hss j hj z hz.1 (fun hb => hpj ((hmark z hz j hj).mpr hb)))
      (fun j hj z hz => hanchor j hj z hz.1)
      (fun j hj hpj z hz => ha j hj z hz.1 (fun hb => hpj ((hmark z hz j hj).mpr hb)))
      (fun j hj z hz => hrough j hj z hz.1) hao
  obtain ⟨u, huQ, hcard, hcover⟩ := exists_finset_cover_of_bounded_patterns
    (Finset.range (m + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
    q Q pattern U B hB hpattern hcells
  refine ⟨u, huQ, ?_, hcover⟩
  simpa only [Finset.card_range, B, mul_assoc] using hcard

end RicciFlow.Bamler.Structure
