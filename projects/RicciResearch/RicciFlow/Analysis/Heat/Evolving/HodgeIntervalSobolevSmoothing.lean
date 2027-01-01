/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeL2SobolevSmoothing

/-! Positive-time Hodge smoothing on an arbitrary closed time interval,
with the original initial and terminal geometric L² spaces. -/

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

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

/-- The actual Hodge propagator between arbitrary distinct times is
bounded from the initial geometric L² norm to every positive integer
Sobolev norm in a fixed reference metric, uniformly over smooth data. -/
theorem exists_oneFormHeatMap_sobolev_bound (q : SmoothRiemannianMetric I M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : Tensor0SField (I := I) (M := M) ∞ 1,
      ‖ccTensorToHs q 1 ((k + 1 : ℕ) : ℝ)
        (compactCovariantTensor q (oneFormHeatMap g hst hg hflow η))‖ ≤
        C * ‖compactCovariantTensor (g s) η‖ := by
  let G := fun r => g (s + r)
  have hdt : 0 < t - s := sub_pos.mpr hst
  have hmap : MapsTo (fun r => s + r) (Icc 0 (t - s)) (Icc s t) := by
    intro r hr
    constructor <;> linarith [hr.1, hr.2]
  have hG : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (G z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 (t - s)) :=
    hg.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.add contMDiffOn_snd))
      (fun _ hz => ⟨hz.1, hmap hz.2⟩)
  have hflowG : ∀ r ∈ Icc 0 (t - s), ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (G a).inner x v w)
        (-2 * ricciTensor (G r) x v w) (Icc 0 (t - s)) r := by
    intro r hr x v w
    have hd := (hflow (s + r) (hmap hr) x v w).comp r
      ((hasDerivWithinAt_id r (Icc 0 (t - s))).const_add s) hmap
    simpa only [Function.comp_def, id_eq, mul_one] using! hd
  obtain ⟨A, hA, _⟩ := exists_unique_oneFormHeatMap_L2_to_Hs G hdt hG hflowG q k
  refine ⟨‖A‖, norm_nonneg _, fun η => ?_⟩
  have he := oneFormHeatEvolution_unique G hdt hG hflowG η
    ((oneFormHeatEvolution_isSolution g hst hg hflow η).slice le_rfl le_rfl)
    (by
      rw [add_zero, oneFormHeatEvolution_initial])
  have hterminal : oneFormHeatMap G hdt hG hflowG η = oneFormHeatMap g hst hg hflow η := by
    have h := he ⟨hdt.le, le_rfl⟩
    change oneFormHeatEvolution g hst hg hflow η (s + (t - s)) = _ at h
    rw [show s + (t - s) = t by ring] at h
    exact h.symm
  have hnorm : ‖compactCovariantTensor (G 0) η‖ = ‖compactCovariantTensor (g s) η‖ :=
    congrArg (fun a : SmoothRiemannianMetric I M => ‖compactCovariantTensor a η‖)
      (by dsimp only [G]; rw [add_zero])
  have hn := A.le_opNorm (SmoothCcTensor.toL2 (compactCovariantTensor (G 0) η))
  rw [hA, compactTensorToCovariant_compactCovariantTensor, hterminal,
    SmoothCcTensor.norm_toL2, hnorm] at hn
  exact hn

/-- The arbitrary-interval Hodge propagator extends uniquely from its
actual initial L² space to any prescribed positive integer Sobolev order. -/
theorem exists_unique_oneFormHeatL2_sobolev_extension
    (q : SmoothRiemannianMetric I M) (k : ℕ) :
    ∃! A : TensorL2 0 1 (g s) →L[ℝ] TensorHs q 0 1 ((k + 1 : ℕ) : ℝ),
      ∀ S : SmoothCcTensor (g s) 0 1,
        A (SmoothCcTensor.toL2 S) = ccTensorToHs q 1 ((k + 1 : ℕ) : ℝ)
          (compactCovariantTensor q
            (oneFormHeatMap g hst hg hflow (compactTensorToCovariant (g s) S))) := by
  obtain ⟨C, _, hC⟩ := exists_oneFormHeatMap_sobolev_bound g hst hg hflow q k
  let B := (ccToHsLin q 1 ((k + 1 : ℕ) : ℝ)).comp
    (((compactTensorToCovariantEquiv q 1).symm.toLinearMap.comp
      (oneFormHeatMap g hst hg hflow)).comp
      (compactTensorToCovariantEquiv (g s) 1).toLinearMap)
  have hB (S : SmoothCcTensor (g s) 0 1) : ‖B S‖ ≤ C * ‖S‖ := by
    have h := hC (compactTensorToCovariant (g s) S)
    rw [compactCovariantTensor_compactTensorToCovariant] at h
    exact h
  let A := SmoothCcTensor.extendL2 (B.mkContinuous C hB)
  have hA (S : SmoothCcTensor (g s) 0 1) : A (SmoothCcTensor.toL2 S) = B S :=
    SmoothCcTensor.extendL2_apply_toL2 _ S
  refine ⟨A, hA, fun R hR => ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  refine SmoothCcTensor.denseRange_toL2.induction_on u ?_ ?_
  · exact isClosed_eq R.continuous A.continuous
  · intro S
    rw [hR S, hA S]
    rfl

/-- At arbitrary distinct times, the all-order Sobolev extension represents
the previously constructed geometric L² propagator at the terminal metric. -/
theorem oneFormHeatL2_has_sobolev_lift (k : ℕ) :
    ∃ A : TensorL2 0 1 (g s) →L[ℝ] TensorHs (g t) 0 1 ((k + 1 : ℕ) : ℝ),
      (tensorHsToL2 (tensorResolventL2_isCompactOperator (g t) 0 1)
        (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))).comp A =
          oneFormHeatL2 g hst hg hflow := by
  obtain ⟨A, hA, _⟩ := exists_unique_oneFormHeatL2_sobolev_extension g hst hg hflow (g t) k
  refine ⟨A, ?_⟩
  apply oneFormHeatL2_unique
  intro S
  rw [ContinuousLinearMap.comp_apply, hA S, tensorHsToL2_ccTensorToHs]

end RicciFlow.Analysis.Heat.Evolving
