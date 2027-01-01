/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeLocalH1Lift
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeSmoothingOperator
import RicciFlow.Analysis.Heat.Evolving.ClassicalStrongHodgePair
import RicciFlow.Analysis.Heat.Evolving.OneFormSlice
import RicciFlow.Analysis.Heat.Evolving.HodgeL2Propagator
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCoreL2

/-! Positive-time smoothing of the actual L² Hodge propagator to arbitrary
integer Sobolev order, with agreement on the original smooth initial data. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc 0 b))
  (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)

/-- For every positive terminal time, the actual Hodge propagator extends
uniquely from geometric L² data to every positive integer Sobolev order,
measured in any fixed reference metric. -/
theorem exists_unique_oneFormHeatMap_L2_to_Hs
    (q : SmoothRiemannianMetric I M) (k : ℕ) :
    ∃! A : TensorL2 0 1 (g 0) →L[ℝ] TensorHs q 0 1 ((k + 1 : ℕ) : ℝ),
      ∀ S : SmoothCcTensor (g 0) 0 1,
        A (SmoothCcTensor.toL2 S) = ccTensorToHs q 1 ((k + 1 : ℕ) : ℝ)
          (compactCovariantTensor q
            (oneFormHeatMap g hb hg hflow (compactTensorToCovariant (g 0) S))) := by
  obtain ⟨T, hT, hTb, _, _, hlocal⟩ := exists_local_oneFormHeatEvolution_L2_to_H1 g hb hg hflow
  let c := T / 2
  have hc : 0 < c := half_pos hT
  have hcT : c ≤ T := (half_lt_self hT).le
  have hcb : c < b := (half_lt_self hT).trans_le hTb
  have hbc : 0 < b - c := sub_pos.mpr hcb
  obtain ⟨A0, _, hA0, _⟩ := hlocal c ⟨hc, hcT⟩
  let G := fun r => g (c + r)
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
  have hflowG : ∀ r ∈ Icc 0 (b - c), ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (G a).inner x v w)
        (-2 * ricciTensor (G r) x v w) (Icc 0 (b - c)) r := by
    intro r hr x v w
    have hd := (hflow (c + r) (hmap hr) x v w).comp r
      ((hasDerivWithinAt_id r (Icc 0 (b - c))).const_add c) hmap
    simpa only [Function.comp_def, id_eq, mul_one] using! hd
  obtain ⟨B, hB, _⟩ := exists_unique_strong_hodge_smoothing_operator
    G hbc hG hflowG 0 k (g 0) ⟨hbc, le_rfl⟩
  let J0 := tensorHsInclusion (g := g 0) (r := 0) (s := 1)
    (by norm_num : ((0 + 1 : ℕ) : ℝ) ≤ (1 : ℝ))
  let Jk := tensorHsInclusion (g := g 0) (r := 0) (s := 1)
    (by exact_mod_cast (show k + 1 ≤ 0 + k + 1 by omega) :
      ((k + 1 : ℕ) : ℝ) ≤ ((0 + k + 1 : ℕ) : ℝ))
  let Q := (covariantHsMetricEquiv (g 0) q 1 (k + 1)).toContinuousLinearMap
  let A := Q.comp (Jk.comp (B.comp (J0.comp A0)))
  have hA (S : SmoothCcTensor (g 0) 0 1) :
      A (SmoothCcTensor.toL2 S) = ccTensorToHs q 1 ((k + 1 : ℕ) : ℝ)
        (compactCovariantTensor q
          (oneFormHeatMap g hb hg hflow (compactTensorToCovariant (g 0) S))) := by
    let η := compactTensorToCovariant (g 0) S
    let alpha := oneFormHeatEvolution g hb hg hflow η
    obtain ⟨p, hp, hpoint, _⟩ := exists_strong_pair_of_oneFormHeatEvolution
      G hbc hG hflowG (g 0) 0 (alpha c)
    have hrestart := oneFormHeatEvolution_unique G hbc hG hflowG (alpha c)
      ((oneFormHeatEvolution_isSolution g hb hg hflow η).slice hc.le le_rfl)
      (by change alpha (c + 0) = alpha c; rw [add_zero])
    have hterminal : oneFormHeatEvolution G hbc hG hflowG (alpha c) (b - c) = alpha b := by
      have h := hrestart ⟨hbc.le, le_rfl⟩
      change alpha (c + (b - c)) = _ at h
      rw [show c + (b - c) = b by ring] at h
      exact h.symm
    have hBcore : B (ccTensorToHs (g 0) 1 ((0 + 1 : ℕ) : ℝ)
        (compactCovariantTensor (g 0) (alpha c))) =
        ccTensorToHs (g 0) 1 ((0 + k + 1 : ℕ) : ℝ)
          (compactCovariantTensor (g 0) (alpha b)) := by
      apply tensorHsInclusion_injective
        (by exact_mod_cast (show 0 ≤ 0 + k + 1 by omega) :
          ((0 : ℕ) : ℝ) ≤ ((0 + k + 1 : ℕ) : ℝ))
      rw [hB _ p hp, hpoint (b - c) ⟨hbc.le, le_rfl⟩,
        hterminal, tensorHsInclusion_ccTensorToHs]
    change Q (Jk (B (J0 (A0 (SmoothCcTensor.toL2 S))))) = _
    rw [hA0 S]
    change Q (Jk (B (J0 (ccTensorToHs (g 0) 1 1
      (compactCovariantTensor (g 0) (alpha c)))))) = _
    rw [tensorHsInclusion_ccTensorToHs, hBcore, tensorHsInclusion_ccTensorToHs]
    exact covariantHsMetricEquiv_ccTensorToHs (g 0) q 1 (k + 1)
      (compactCovariantTensor (g 0) (alpha b))
  refine ⟨A, hA, fun R hR => ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  refine SmoothCcTensor.denseRange_toL2.induction_on u ?_ ?_
  · exact isClosed_eq R.continuous A.continuous
  · intro S
    rw [hR S, hA S]

/-- The Sobolev lift represents the previously constructed geometric L²
propagator itself after the canonical inclusion at the terminal metric. -/
theorem exists_oneFormHeatL2_sobolev_lift (k : ℕ) :
    ∃ A : TensorL2 0 1 (g 0) →L[ℝ] TensorHs (g b) 0 1 ((k + 1 : ℕ) : ℝ),
      (tensorHsToL2 (tensorResolventL2_isCompactOperator (g b) 0 1)
        (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).comp A =
          oneFormHeatL2 g hb hg hflow := by
  obtain ⟨A, hA, _⟩ := exists_unique_oneFormHeatMap_L2_to_Hs g hb hg hflow (g b) k
  refine ⟨A, ?_⟩
  apply oneFormHeatL2_unique
  intro S
  rw [ContinuousLinearMap.comp_apply, hA S, tensorHsToL2_ccTensorToHs]

end RicciFlow.Analysis.Heat.Evolving
