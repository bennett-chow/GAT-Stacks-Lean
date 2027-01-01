/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousRefinedStrongStratificationCover
import RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhoodRoughCover
import RicciFlow.Bamler.Entropy.NashLowerBudgetContinuity

/-! # Strong-stratum covers on general parabolic neighborhoods -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal Topology

namespace RicciFlow.Bamler.Structure

/-- Jointly continuous large coefficient on the original six-parameter domain. -/
def continuousGeneralStrongStratificationCoverConstant (n : ℕ) :
    C((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ), ℝ) :=
  ⟨fun p =>
    let ε : ℝ := p.2.2
    let Cr := transportCoveringConstant n p.2.1.1 p.2.1.2.1 p.2.1.2.2 (ε / 2)
    let Yloc := parabolicNeighborhoodNashLowerBudget n p.1.1 p.1.2
      p.2.1.1 p.2.1.2.1 p.2.1.2.2 ε
    1 + (Cr / (ε / 4) ^ (n + 2) *
      continuousRefinedStrongStratificationCoverConstant n
        ((Yloc, p.2.2), ⟨1 / 8, by norm_num⟩) +
      Cr / (ε * (ε / 4) / 8) ^ (n + 2)), by
    let X := (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ)
    let ε : X → ℝ := fun p => p.2.2
    let Cr : X → ℝ := fun p =>
      transportCoveringConstant n p.2.1.1 p.2.1.2.1 p.2.1.2.2 (ε p / 2)
    let Yloc : X → ℝ := fun p => parabolicNeighborhoodNashLowerBudget n p.1.1 p.1.2
      p.2.1.1 p.2.1.2.1 p.2.1.2.2 (ε p)
    have hε : Continuous ε :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have hA : Continuous (fun p : X => p.2.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_snd)
    have hTm : Continuous (fun p : X => p.2.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
    have hTp : Continuous (fun p : X => p.2.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))
    have hεpos (p : X) : 0 < ε p := p.2.2.property
    have hCr : Continuous Cr :=
      (continuousOn_transportCoveringConstant n).comp_continuous
        (f := fun p : X => ((p.2.1.1 : ℝ), (p.2.1.2.1 : ℝ),
          (p.2.1.2.2 : ℝ), ε p / 2))
        ((NNReal.continuous_coe.comp hA).prodMk
          ((NNReal.continuous_coe.comp hTm).prodMk
            ((NNReal.continuous_coe.comp hTp).prodMk (hε.div_const 2))))
        (fun p => ⟨half_pos (hεpos p),
          add_nonneg p.2.1.2.1.coe_nonneg p.2.1.2.2.coe_nonneg⟩)
    have hYloc : Continuous Yloc :=
      continuous_parabolicNeighborhoodNashLowerBudget (X := X) n
        (fun p => p.1.1) (fun p => p.1.2) ε
        (fun p => p.2.1.1) (fun p => p.2.1.2.1) (fun p => p.2.1.2.2)
        (continuous_fst.comp continuous_fst)
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) hε hA hTm hTp
        (fun p => p.1.2.property) hεpos
    have hCs : Continuous (fun p : X => continuousRefinedStrongStratificationCoverConstant n
        ((Yloc p, p.2.2), ⟨1 / 8, by norm_num⟩)) :=
      (continuousRefinedStrongStratificationCoverConstant n).continuous.comp
        ((hYloc.prodMk (continuous_snd.comp continuous_snd)).prodMk continuous_const)
    change Continuous (fun p : X => 1 + (Cr p / (ε p / 4) ^ (n + 2) *
      continuousRefinedStrongStratificationCoverConstant n
        ((Yloc p, p.2.2), ⟨1 / 8, by norm_num⟩) +
      Cr p / (ε p * (ε p / 4) / 8) ^ (n + 2)))
    have hfour (p : X) : ε p / 4 ≠ 0 :=
      div_ne_zero (hεpos p).ne' (by norm_num)
    have height (p : X) : ε p * (ε p / 4) / 8 ≠ 0 :=
      div_ne_zero (mul_ne_zero (hεpos p).ne' (hfour p)) (by norm_num)
    exact continuous_const.add
      (((hCr.div ((hε.div_const 4).pow (n + 2))
        (fun p => pow_ne_zero _ (hfour p))).mul hCs).add
          (hCr.div (((hε.mul (hε.div_const 4)).div_const 8).pow (n + 2))
            (fun p => pow_ne_zero _ (height p))))⟩

/-- The coefficient is large, including zero neighborhood extents. -/
theorem one_lt_continuousGeneralStrongStratificationCoverConstant
    (n : ℕ) (Y : ℝ) (τ₀ ε : Ioi (0 : ℝ)) (A Tm Tp : ℝ≥0) :
    1 < continuousGeneralStrongStratificationCoverConstant n ((Y, τ₀), (A, Tm, Tp), ε) := by
  have hε : 0 < (ε : ℝ) := ε.property
  have hCr : 0 < transportCoveringConstant n A Tm Tp ((ε : ℝ) / 2) :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (half_pos hε)
      (add_nonneg Tm.coe_nonneg Tp.coe_nonneg))
  have hCs := zero_lt_one.trans
    (one_lt_continuousRefinedStrongStratificationCoverConstant n
      (parabolicNeighborhoodNashLowerBudget n Y τ₀ A Tm Tp ε) hε
      (show (0 : ℝ) < 1 / 8 by norm_num))
  change 1 < 1 + (transportCoveringConstant n A Tm Tp ((ε : ℝ) / 2) /
    ((ε : ℝ) / 4) ^ (n + 2) * continuousRefinedStrongStratificationCoverConstant n
      ((parabolicNeighborhoodNashLowerBudget n Y τ₀ A Tm Tp ε, ε),
        ⟨1 / 8, by norm_num⟩) +
    transportCoveringConstant n A Tm Tp ((ε : ℝ) / 2) /
      ((ε : ℝ) * ((ε : ℝ) / 4) / 8) ^ (n + 2))
  have hp : 0 < transportCoveringConstant n A Tm Tp ((ε : ℝ) / 2) /
      ((ε : ℝ) / 4) ^ (n + 2) * continuousRefinedStrongStratificationCoverConstant n
        ((parabolicNeighborhoodNashLowerBudget n Y τ₀ A Tm Tp ε, ε),
          ⟨1 / 8, by norm_num⟩) +
      transportCoveringConstant n A Tm Tp ((ε : ℝ) / 2) /
        ((ε : ℝ) * ((ε : ℝ) / 4) / 8) ^ (n + 2) := by positivity
  linarith only [hp]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Cover the original general-neighborhood stratum with a continuous coefficient. -/
theorem exists_finset_general_strong_stratum_cover_with_continuous_bound
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b Y τ₀ ε : ℝ} (k : ℕ) (o : M × ℝ) (A Tm Tp σ : ℝ≥0)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : (σ : ℝ) ∈ Ioo (0 : ℝ) ε) (hτ₀ : 0 < τ₀)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedStrongQuantitativeStratum S K ε k σ (ENNReal.ofReal ε) ∩
      kernelParabolicNeighborhood hK o A Tm Tp)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - τ₀) o.2 o.1)
    (hanchor : a ≤ o.2 - τ₀) (hpast : a ≤ o.2 - (Tm : ℝ) - ε ^ 2) :
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ continuousGeneralStrongStratificationCoverConstant
        (Module.finrank ℝ E) ((Y, ⟨τ₀, hτ₀⟩), (A, Tm, Tp), ⟨ε, hε.1⟩) * (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (σ / 8) := by
  classical
  have hε0 : 0 < ε := hε.1
  have hσ0 : 0 < (σ : ℝ) := hσ.1
  let n := Module.finrank ℝ E
  let r : ℝ≥0 := ⟨ε / 4, by positivity⟩
  let Cr := transportCoveringConstant n A Tm Tp (ε / 2)
  let Yloc := parabolicNeighborhoodNashLowerBudget n Y τ₀ A Tm Tp ε
  let Cs := continuousRefinedStrongStratificationCoverConstant n
    ((Yloc, ⟨ε, hε.1⟩), ⟨1 / 8, by norm_num⟩)
  let N0 := Cr / (r : ℝ) ^ (n + 2)
  let N1 := Cr / (ε * (r : ℝ) / 8) ^ (n + 2)
  have hr : 0 < (r : ℝ) := by change 0 < ε / 4; positivity
  have hr1 : (r : ℝ) ≤ 1 := by change ε / 4 ≤ 1; linarith only [hε.2]
  have hCr : 0 < Cr := zero_lt_one.trans
    (one_lt_transportCoveringConstant _ _ _ _ (by positivity)
      (add_nonneg Tm.coe_nonneg Tp.coe_nonneg))
  have hCs : 0 < Cs := zero_lt_one.trans
    (one_lt_continuousRefinedStrongStratificationCoverConstant n Yloc hε.1 (by norm_num))
  have hN0 : 0 < N0 := div_pos hCr (pow_pos hr _)
  have hN1 : 0 < N1 := div_pos hCr (pow_pos (by positivity) _)
  have hpow : 1 ≤ (σ : ℝ) ^ (-(k : ℝ) - ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hσ.1 (hσ.2.trans hε.2).le
      (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk, hε.1])
  have hpast' : a ≤ o.2 - (Tm : ℝ) - (ε / 2) ^ 2 := by
    nlinarith only [hpast, sq_nonneg ε]
  suffices hx : ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ (N0 * Cs + N1) * (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (σ / 8) by
    obtain ⟨u, huQ, hcard, hcover⟩ := hx
    refine ⟨u, huQ, hcard.trans ?_, hcover⟩
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg σ.coe_nonneg _)
    change N0 * Cs + N1 ≤ 1 + (N0 * Cs + N1)
    exact le_add_of_nonneg_left zero_le_one
  by_cases hsmall : (σ : ℝ) < ε * r
  · obtain ⟨u, huQ, hcard, hcover⟩ :=
      exists_finset_kernelParabolicNeighborhood_subset_cover o A Tm Tp r (ε / 2)
        (by positivity) ⟨hr, by change ε / 4 ≤ ε / 2; linarith only [hε.1]⟩
        hS hK hg hflow hcarrier hpast' Q (fun _ hx => (hQ hx).2)
    have hstep : ∀ x ∈ Q, ∃ v : Finset (M × ℝ), (v : Set (M × ℝ)) ⊆ Q ∧
        (v.card : ℝ) ≤ Cs * (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
        Q ∩ kernelParabolicBall hK x r ⊆ ⋃ z ∈ v, kernelParabolicBall hK z (σ / 8) := by
      intro x hx
      let τ : ℝ≥0 := σ / r
      have hτeq : (τ : ℝ) * r = σ := by
        change ((σ : ℝ) / r) * r = σ
        exact div_mul_cancel₀ _ hr.ne'
      have hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) ε :=
        ⟨div_pos hσ.1 hr, (div_lt_iff₀ hr).mpr hsmall⟩
      have hlocal : Q ∩ kernelParabolicBall hK x r ⊆
          scaleNormalizedStrongQuantitativeStratum S K ε k
            ((τ : ℝ) * r) (ENNReal.ofReal (ε * r)) ∩ kernelParabolicBall hK x r := by
        rintro z ⟨hz, hzball⟩
        refine ⟨⟨(hQ hz).1.1, ?_⟩, hzball⟩
        intro s hs₁ hs₂
        rw [hτeq] at hs₁
        exact (hQ hz).1.2 s hs₁ (hs₂.trans_le (ENNReal.ofReal_le_ofReal
          (by nlinarith only [hr1, hε.1])))
      have hNlocal : -Yloc ≤ pointedNashEntropy S.base.metric K
          (x.2 - (r : ℝ) ^ 2) x.2 x.1 :=
        pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood S hS hK hg hflow hcarrier
          o x A Tm Tp hτ₀ hε.1 hanchor hpast (hQ hx).2
          ⟨hr, by change ε / 4 ≤ ε / 2; linarith only [hε.1]⟩ hN
      have hlow := (kernelParabolicNeighborhood_time_bounds hK (hQ hx).2).2.2.1
      have hmargin : a ≤ x.2 - 2 * (r : ℝ) ^ 2 := by
        change a ≤ x.2 - 2 * (ε / 4) ^ 2
        nlinarith only [hpast, hlow, sq_nonneg ε]
      obtain ⟨v, hvQ, hvcard, hvcover⟩ :=
        exists_finset_strong_stratum_refined_cover_with_continuous_bound k x r τ (1 / 8) hr hε
          hτ (by norm_num) hS hK hg hflow hcarrier
          (Q ∩ kernelParabolicBall hK x r) hlocal hNlocal hmargin
      have hrpow : 1 ≤ (r : ℝ) ^ (-(k : ℝ) - ε) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1
          (by have hk := Nat.cast_nonneg (α := ℝ) k; linarith only [hk, hε.1])
      have hτpow : (τ : ℝ) ^ (-(k : ℝ) - ε) ≤ (σ : ℝ) ^ (-(k : ℝ) - ε) := by
        change ((σ : ℝ) / r) ^ (-(k : ℝ) - ε) ≤ _
        rw [Real.div_rpow σ.coe_nonneg r.coe_nonneg]
        exact div_le_self (Real.rpow_nonneg σ.coe_nonneg _) hrpow
      have hrad : (1 / 8 : ℝ≥0) * τ * r = σ / 8 := by
        apply Subtype.ext
        change (1 / 8 : ℝ) * (τ : ℝ) * r = (σ : ℝ) / 8
        rw [mul_assoc, hτeq]
        ring
      refine ⟨v, hvQ.trans inter_subset_left,
        hvcard.trans (mul_le_mul_of_nonneg_left hτpow hCs.le), ?_⟩
      simpa only [hrad] using hvcover
    obtain ⟨v, hvQ, hvcard, hvcover⟩ := Set.exists_finset_cover_refinement Q
      (fun x => kernelParabolicBall hK x r) (fun x => kernelParabolicBall hK x (σ / 8))
      u huQ hcover (Cs * (σ : ℝ) ^ (-(k : ℝ) - ε)) hstep
    refine ⟨v, hvQ, ?_, hvcover⟩
    calc
      (v.card : ℝ) ≤ (u.card : ℝ) * (Cs * (σ : ℝ) ^ (-(k : ℝ) - ε)) := hvcard
      _ ≤ N0 * (Cs * (σ : ℝ) ^ (-(k : ℝ) - ε)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hCs.le (zero_le_one.trans hpow))
      _ = (N0 * Cs) * (σ : ℝ) ^ (-(k : ℝ) - ε) := (mul_assoc _ _ _).symm
      _ ≤ (N0 * Cs + N1) * (σ : ℝ) ^ (-(k : ℝ) - ε) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN1.le) (zero_le_one.trans hpow)
  · have hlarge : ε * (r : ℝ) ≤ σ := le_of_not_gt hsmall
    obtain ⟨v, hvQ, hvcard, hvcover⟩ :=
      exists_finset_kernelParabolicNeighborhood_subset_cover o A Tm Tp (σ / 8) (ε / 2)
        (by positivity) ⟨by change 0 < (σ : ℝ) / 8; positivity,
          by change (σ : ℝ) / 8 ≤ ε / 2; linarith only [hσ.2, hε.1]⟩
        hS hK hg hflow hcarrier hpast' Q (fun _ hx => (hQ hx).2)
    refine ⟨v, hvQ, ?_, hvcover⟩
    calc
      (v.card : ℝ) ≤ Cr / ((σ : ℝ) / 8) ^ (n + 2) := hvcard
      _ ≤ N1 := div_le_div_of_nonneg_left hCr.le (pow_pos (by positivity) _)
        (pow_le_pow_left₀ (by positivity) (by linarith only [hlarge]) _)
      _ ≤ N0 * Cs + N1 := le_add_of_nonneg_left (mul_nonneg hN0.le hCs.le)
      _ ≤ (N0 * Cs + N1) * (σ : ℝ) ^ (-(k : ℝ) - ε) :=
        le_mul_of_one_le_right (add_nonneg (mul_nonneg hN0.le hCs.le) hN1.le) hpow

end RicciFlow.Bamler.Structure
