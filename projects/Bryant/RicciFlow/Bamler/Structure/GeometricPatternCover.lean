/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarStratumCover
import RicciFlow.Analysis.Heat.Evolving.ParabolicRoughCover
import RicciFlow.Combinatorics.SetFamily.PatternCover

/-! # Actual Ricci-flow covers for one finite selfsimilarity pattern

This is the per-pattern induction in Bamler III's preliminary
stratification proof, with explicitly normalized staticity. The initial
cover, every local refinement, and the final centers are constructed
from the original flow. The physical bands and entropy anchors remain
explicit; their uniform production is a later step of the full theorem.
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

/-- One fixed pattern with at most q exceptional scales has an actual
P-star cover with at most H^(q+1)*G^m centers in the original subset.
G=max(1,C(n,Y)*lambda^-k) and H=max(1,C(n)*lambda^(-n-2)).
No local covers, packing bounds or center families are supplied. -/
theorem exists_finset_selfsimilar_pattern_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ r₁ : ℝ} {r₂ : ℝ≥0∞} (k : ℕ) (o : M × ℝ)
    (R : ℝ≥0) (hR : 0 < (R : ℝ)) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (m q : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hq : ((Finset.range m).filter P).card ≤ q)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedWeakQuantitativeStratum S K ε k r₁ r₂ ∩
      kernelParabolicBall hK o R)
    (hscales : ∀ j < m, ¬ P j → r₁ < σ ^ (j + 1) * R ∧
      ENNReal.ofReal (σ ^ (j + 1) * R) < r₂)
    (hss : ∀ j < m, ¬ P j → ∀ z ∈ Q,
      IsAlmostSelfsimilar S K z.2 δ (σ ^ (j + 1) * R) z.1)
    (hanchor : ∀ j < m, ∀ z ∈ Q, -Y ≤ pointedNashEntropy S.base.metric K
      (z.2 - (σ ^ (j + 1) * R) ^ 2) z.2 z.1)
    (ha : ∀ j < m, ¬ P j → ∀ z ∈ Q,
      a ≤ splittingStart z.2 δ (σ ^ (j + 1) * R))
    (hrough : ∀ j < m, ∀ z ∈ Q, a ≤ z.2 - 2 * (σ ^ (j + 1) * R) ^ 2)
    (hao : a ≤ o.2 - 2 * (R : ℝ) ^ 2) :
    let σ₀ : ℝ≥0 := ⟨σ, hσ.1.le⟩
    let G := max 1 (parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
      (σ⁻¹) ^ k)
    let H := max 1 (transportCoveringConstant (Module.finrank ℝ E) 1 1 1 1 /
      σ ^ (Module.finrank ℝ E + 2))
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ H ^ (q + 1) * G ^ m ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (σ₀ ^ (m + 1) * R) := by
  classical
  dsimp only
  let σ₀ : ℝ≥0 := ⟨σ, hσ.1.le⟩
  let ρ : ℕ → ℝ≥0 := fun j => σ₀ ^ (j + 1) * R
  let G := max 1 (parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
    (σ⁻¹) ^ k)
  let H := max 1 (transportCoveringConstant (Module.finrank ℝ E) 1 1 1 1 /
    σ ^ (Module.finrank ℝ E + 2))
  have hG : 1 ≤ G := le_max_left _ _
  have hH : 1 ≤ H := le_max_left _ _
  have hρ (j : ℕ) : 0 < (ρ j : ℝ) := mul_pos (pow_pos hσ.1 _) hR
  have hnext (j : ℕ) : ρ (j + 1) = σ₀ * ρ j := by
    dsimp only [ρ]
    rw [pow_succ]
    ring
  obtain ⟨u₀, hu₀Q, hcard₀, hcover₀⟩ := exists_finset_kernelParabolicBall_subset_cover
    o R hR hS hK hg hflow hcarrier hσ hao Q (hQ.trans inter_subset_right)
  let U := fun j z => kernelParabolicBall hK z (ρ j)
  have hcover₀' : Q ⊆ ⋃ z ∈ u₀, U 0 z := by
    simpa only [U, ρ, zero_add, pow_one] using hcover₀
  have hstep : ∀ j < m, ∀ x ∈ Q, ∃ v : Finset (M × ℝ), (v : Set (M × ℝ)) ⊆ Q ∧
      (v.card : ℝ) ≤ (if P j then H else G) ∧ Q ∩ U j x ⊆ ⋃ z ∈ v, U (j + 1) z := by
    intro j hj x hx
    by_cases hp : P j
    · obtain ⟨v, hvQ, hvcard, hvcover⟩ := exists_finset_kernelParabolicBall_subset_cover
        x (ρ j) (hρ j) hS hK hg hflow hcarrier hσ
        (hrough j hj x hx) (Q ∩ U j x) inter_subset_right
      refine ⟨v, hvQ.trans inter_subset_left, ?_, ?_⟩
      · rw [ite_eq_left hp]
        exact hvcard.trans (le_max_right _ _)
      · change Q ∩ U j x ⊆ ⋃ z ∈ v, kernelParabolicBall hK z (ρ (j + 1))
        rw [hnext]
        exact hvcover
    · obtain ⟨v, hvQ, hvcard, hvcover⟩ := exists_finset_selfsimilar_scaleNormalized_stratum_cover
        k x (ρ j) (hρ j) (hscales j hj hp).1 (hscales j hj hp).2 hS hK hg hflow hcarrier
        hε hσ hsmall (Q ∩ U j x)
        (fun z hz => ⟨(hQ hz.1).1, hz.2⟩)
        (fun z hz => hss j hj hp z hz.1) (fun z hz => hanchor j hj z hz.1)
        (fun z hz => ha j hj hp z hz.1)
      refine ⟨v, hvQ.trans inter_subset_left, ?_, ?_⟩
      · rw [ite_eq_right hp]
        exact hvcard.trans (le_max_right _ _)
      · change Q ∩ U j x ⊆ ⋃ z ∈ v, kernelParabolicBall hK z (ρ (j + 1))
        rw [hnext]
        exact hvcover
  obtain ⟨u, huQ, hcard, hcover⟩ := exists_finset_cover_iterated_of_bad_scale_count
    Q U P hG hH u₀ hu₀Q hcover₀' m q hq hstep
  refine ⟨u, huQ, ?_, hcover⟩
  have hfirst : (u₀.card : ℝ) ≤ H := hcard₀.trans (le_max_right _ _)
  calc
    (u.card : ℝ) ≤ (u₀.card : ℝ) * H ^ q * G ^ m := hcard
    _ ≤ H * H ^ q * G ^ m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfirst (pow_nonneg (zero_le_one.trans hH) _))
      (pow_nonneg (zero_le_one.trans hG) _)
    _ = H ^ (q + 1) * G ^ m := by rw [pow_succ]; ring

end RicciFlow.Bamler.Structure
