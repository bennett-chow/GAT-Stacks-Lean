/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedGapFirstOrderLocal
import RicciFlow.VolumeDichotomy.SignedBandRadialBounds

import RicciFlow.VolumeDichotomy.SignedRadialDirection
import RicciFlow.VolumeDichotomy.SignedIntrinsicCoreGerm
import RicciFlow.VolumeDichotomy.SignedInnerTopDomain

/-! # Radial derivative of the actual horizontal curvature coefficients -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory ProbabilityTheory Matrix DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
private theorem radial_frame_slot_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (U : Fin 4 → TangentSpace 𝓘(ℝ, E) x) (hU : ∀ i, tangentMetricNorm g x (U i) = 1)
    (k : Fin 4) (Z : TangentSpace 𝓘(ℝ, E) x) :
    |metricRm04 g x (Function.update U k Z)| ≤ curvDerivNorm 0 g x * tangentMetricNorm g x Z := by
  have h := abs_apply_le_norm0S g x 4 (metricRm04 g x) (Function.update U k Z)
  have he (i : Fin 4) : tangentMetricNorm g x (Function.update U k Z i) =
      if i = k then tangentMetricNorm g x Z else 1 := by
    by_cases hi : i = k
    · subst i
      simp
    · simp [hi,hU]
  change _ ≤ curvDerivNorm 0 g x * ∏ i, tangentMetricNorm g x (Function.update U k Z i) at h
  simpa only [he,Finset.prod_ite_eq',Finset.mem_univ,ite_true] using h

/-- Every synchronous horizontal coefficient has radial derivative O(e_f), including
the derivatives of all four horizontal slots. -/
theorem original_radial_hodge_derivative_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (b : Fin 3 → TangentSpace 𝓘(ℝ, E) x) (G : PotentialSynchronousFrameAt g f x b)
        (i j : Fin 3), |mvfderiv 𝓘(ℝ, E)
          (fun y => horizontalHodgeSectionalMatrix g G.horizontal y i j) x
          (potentialUnitNormal g f x)| ≤ C*signedBandError (f x) := by
  obtain ⟨F₀,K,hF₀,hK,hR⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨F₁,D,_,hD,hdir⟩ := original_curvature_potential_direction_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨F₂,B,_,hB,hν⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max F₀ (max F₁ F₂),D+4*K*B,hF₀.trans (le_max_left _ _),by positivity,?_⟩
  intro x hf hS b G i j
  have hx₀ := (le_max_left _ _).trans hf
  have hx₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hf)
  have hx₂ := (le_max_right _ _).trans ((le_max_right _ _).trans hf)
  have hp : 0 < normGradSqFun g f x := by linarith only [hn.2.2 x,hF₀,hx₀,hS]
  let ν := G.normal
  let Y := G.horizontal
  let ef := signedBandError (f x)
  have hef : 0 ≤ ef := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hframe := G.orthonormal_germ.self_of_nhds
  have hnorm := hν x hx₂ hS (ν x) hframe.1
  change tangentMetricNorm g x (metricCov g (potentialUnitNormal g f) x (ν x)) ≤ B*ef at hnorm
  rw [← G.normal_covDerivative hp] at hnorm
  let V : Fin 4 → SmoothTangentField (I := 𝓘(ℝ, E)) (M := M) :=
    ![Y (horizontalHodgePair i).1,Y (horizontalHodgePair i).2,
      Y (horizontalHodgePair j).2,Y (horizontalHodgePair j).1]
  have hu (k : Fin 3) : g.inner x (Y k x) (Y k x) = 1 := by
    simpa only [ite_true] using hframe.2.2 k k
  have hU (k : Fin 4) : g.inner x (V k x) (V k x) = 1 := by fin_cases k <;> exact hu _
  have hunit (k : Fin 4) : tangentMetricNorm g x (V k x) = 1 := by
    simp only [tangentMetricNorm,hU,Real.sqrt_one]
  have hDY (k : Fin 3) : tangentMetricNorm g x (metricCov g (fun y => Y k y) x (ν x)) ≤ B*ef := by
    rw [G.synchronous (ν x) k]
    dsimp only [tangentMetricNorm]
    rw [Riemannian.sqrt_inner_smul,hframe.1,Real.sqrt_one,mul_one,abs_neg]
    have h := Riemannian.abs_inner_le_sqrt_mul_sqrt g x (Y k x)
      (metricCov g (fun y => ν y) x (ν x))
    rw [hu,Real.sqrt_one,one_mul] at h
    exact h.trans hnorm
  have hDV (k : Fin 4) : tangentMetricNorm g x (metricCov g (fun y => V k y) x (ν x)) ≤ B*ef := by
    fin_cases k <;> exact hDY _
  have hs (k : Fin 4) := (radial_frame_slot_bound g x (fun i => V i x) hunit k _).trans
    (mul_le_mul_of_nonneg_left (hDV k) (Real.sqrt_nonneg _))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun k _ => hs k)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hraw := hdir x hx₁ hS (V 0 x) (V 1 x) (V 2 x) (V 3 x)
    (hU 0) (hU 1) (hU 2) (hU 3)
  have hv : Fin.cons (ν x) (fun k => V k x) =
      ![potentialUnitNormal g f x,V 0 x,V 1 x,V 2 x,V 3 x] := by
    funext k
    fin_cases k
    · exact G.normal_center
    all_goals rfl
  have hraw' : |curvCovDeriv g 1 x (Fin.cons (ν x) (fun i => V i x))| ≤ D*ef := by
    rw [hv]
    exact hraw
  rw [← G.normal_center]
  change |mvfderiv 𝓘(ℝ, E) (fun y => metricRm04 g y (fun k => V k y)) x (ν x)| ≤ _
  rw [curvatureEvaluation_directional_derivative]
  let vterm := fun i : Fin 4 => metricRm04 g x (Function.update (fun j => V j x) i
    (metricCov g (fun y => V i y) x (ν x)))
  have hsum' := Finset.abs_sum_le_sum_abs vterm Finset.univ
  have hx := (abs_add_le _ _).trans (add_le_add hraw' hsum')
  change (∑ i : Fin 4, |vterm i|) ≤ _ at hsum
  change |curvCovDeriv g 1 x (Fin.cons (ν x) (fun i => V i x)) + ∑ i, vterm i| ≤ _
  have hK' : curvDerivNorm 0 g x ≤ K := hR x hx₀ hS
  have hscale := mul_le_mul_of_nonneg_right hK' (mul_nonneg hB.le hef)
  change _ ≤ (D+4*K*B)*ef
  norm_num1 at hsum
  exact hx.trans (by linarith only [hsum,hscale])

end RicciFlow.VolumeDichotomy
