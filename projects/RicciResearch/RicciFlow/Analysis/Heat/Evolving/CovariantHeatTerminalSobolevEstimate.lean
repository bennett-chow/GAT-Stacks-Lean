/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CovariantHeatLocalH1Estimate
import RicciFlow.Analysis.Heat.Evolving.SmoothStrongCovariantHeatPair
import RicciFlow.Analysis.Heat.Evolving.StrongCovariantHeatSmoothingOperator

/-! Uniform terminal Sobolev estimates for the actual geometric potential
heat equation, obtained from a bound on its L² norm throughout the interval. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Every positive integer terminal Sobolev norm is bounded by one constant
times the uniform L² bound of the solution. The constant is chosen before
all solutions and their bounds, for the fixed geometric coefficients. -/
theorem exists_covariant_heat_terminal_sobolev_estimate
    (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ → SmoothCcTensor (g 0) 0 rank,
      (∀ n : ℕ, ContDiffOn ℝ ∞
        (fun r => ccTensorToHs (g 0) rank (n : ℝ) (F r)) (Icc 0 b)) →
      (∀ (n : ℕ) r, r ∈ Icc 0 b →
        HasDerivWithinAt (fun a => ccTensorToHs (g 0) rank (n : ℝ) (F a))
          (covariantHeatHs (g 0) (g r) rank n (V r)
            (ccTensorToHs (g 0) rank ((n + 2 : ℕ) : ℝ) (F r))) (Icc 0 b) r) →
      ∀ D : ℝ, (∀ r ∈ Icc 0 b, ‖F r‖ ≤ D) →
        ‖ccTensorToHs (g 0) rank ((k + 1 : ℕ) : ℝ) (F b)‖ ≤ C * D := by
  obtain ⟨T, hT, hTb, C, hC, hlocal⟩ :=
    exists_covariant_heat_local_H1_estimate g rank V hb hg hV
  let c := T / 2
  have hc : 0 < c := half_pos hT
  have hcT : c ≤ T := (half_lt_self hT).le
  have hcb : c < b := (half_lt_self hT).trans_le hTb
  have hbc : 0 < b - c := sub_pos.mpr hcb
  let G := fun r => g (c + r)
  let W := fun r => V (c + r)
  have hmap : MapsTo (fun r => c + r) (Icc 0 (b - c)) (Icc 0 b) := by
    intro r hr
    constructor <;> linarith [hr.1, hr.2]
  have hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (G z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 (b - c)) :=
    hg.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.add contMDiffOn_snd))
      (fun _ hz => ⟨hz.1, hmap hz.2⟩)
  have hW : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, W z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 (b - c)) :=
    hV.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.add contMDiffOn_snd))
      (fun _ hz => ⟨hz.1, hmap hz.2⟩)
  obtain ⟨B, hB, _⟩ := exists_unique_strong_covariant_heat_smoothing_operator
    G rank W hbc hG hW 0 k (g 0) ⟨hbc, le_rfl⟩
  refine ⟨‖B‖ * (C / c), mul_nonneg (norm_nonneg _) (div_nonneg hC hc.le),
    fun F hs hd D hbound => ?_⟩
  obtain ⟨p, hp, hpoint, _⟩ := exists_strong_pair_of_smooth_sobolev_covariant_heat
    g rank V hb (g 0) F hs hd 0
  have hw : p.1.toFun c = tensorHsInclusion
      (by norm_num : ((0 : ℕ) : ℝ) ≤ ((0 + 1 : ℕ) : ℝ))
      (ccTensorToHs (g 0) rank ((0 + 1 : ℕ) : ℝ) (F c)) := by
    rw [hpoint c ⟨hc.le, hcb.le⟩, tensorHsInclusion_ccTensorToHs]
  have hslice := hp.slice hc.le le_rfl hw
  have hBcore : B (ccTensorToHs (g 0) rank ((0 + 1 : ℕ) : ℝ) (F c)) =
      ccTensorToHs (g 0) rank ((0 + k + 1 : ℕ) : ℝ) (F b) := by
    apply tensorHsInclusion_injective
      (by exact_mod_cast Nat.zero_le (0 + k + 1) :
        ((0 : ℕ) : ℝ) ≤ ((0 + k + 1 : ℕ) : ℝ))
    rw [hB _ _ hslice, timeH1.slice_toFun p.1 c b hc.le le_rfl ⟨hbc.le, le_rfl⟩,
      show c + (b - c) = b by ring, hpoint b ⟨hb.le, le_rfl⟩,
      tensorHsInclusion_ccTensorToHs]
  have hn := B.le_opNorm (ccTensorToHs (g 0) rank ((0 + 1 : ℕ) : ℝ) (F c))
  rw [hBcore] at hn
  have hn' : ‖ccTensorToHs (g 0) rank ((k + 1 : ℕ) : ℝ) (F b)‖ ≤
      ‖B‖ * ‖ccTensorToHs (g 0) rank 1 (F c)‖ := by
    have he1 := congrArg (fun a : ℝ => ‖ccTensorToHs (g 0) rank a (F b)‖)
      (by norm_num : ((0 + k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ))
    have he2 := congrArg (fun a : ℝ => ‖ccTensorToHs (g 0) rank a (F c)‖)
      (by norm_num : ((0 + 1 : ℕ) : ℝ) = (1 : ℝ))
    rw [he1, he2] at hn
    exact hn
  exact hn'.trans ((mul_le_mul_of_nonneg_left
    (hlocal F hs hd D hbound c ⟨hc, hcT⟩) (norm_nonneg B)).trans_eq (by ring))

end RicciFlow.Analysis.Heat
