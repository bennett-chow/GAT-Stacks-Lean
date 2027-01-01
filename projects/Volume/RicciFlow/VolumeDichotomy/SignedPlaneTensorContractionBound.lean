/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPlaneTensorContractionFiniteJets

/-! # Uniform finite - jet bounds for the actual signed plane tensor -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [T2Space M] in
/-- The two existing insertion APIs give the same actual lowered normal. -/
theorem signedNormalCovector_eq_partialEval (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) :
    smoothTensorInsertFirst (metricTensorField g) ν =
      partialEval0SField (metricTensorField g) ν := by
  ext x v
  rw [smoothTensorInsertFirst_apply,partialEval0SField_apply,tensor0S_curry_apply_cons]

private theorem double_bound (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (β : Tensor0SField (I := I) (M := M) ∞ 1) (x : M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : signedTensorJetsBound g A a x) (hB : signedTensorJetsBound g β b x) :
    signedTensorJetsBound g (signedDoubleInsertion g A β)
      (signedInsertionJetConstant 0 (signedInsertionJetConstant 1 a b) b) x := by
  apply signedTensorJetsBound_insertion g hdim _ β x
    (by unfold signedInsertionJetConstant; positivity) hb
  · exact signedTensorJetsBound_insertion g hdim A β x ha hb hA hB
  · exact hB

/-- Uniform bounds for the input jets give a constant for all three output
jets. The constant precedes the point and both tensor fields, so it is uniform
over arbitrary smooth representatives of the normal covector. -/
theorem exists_signedPlaneContractionPolynomial_jet_bound
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (K N : ℝ) (hK : 0 ≤ K) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : M)
      (R : Tensor0SField (I := I) (M := M) ∞ 4)
      (β : Tensor0SField (I := I) (M := M) ∞ 1),
      signedTensorJetsBound g R K x → signedTensorJetsBound g β N x →
      signedTensorJetsBound g (signedPlaneContractionPolynomial g R β) C x := by
  let J := signedInsertionJetConstant
  let D : ℝ → ℝ := fun a => J 0 (J 1 a N) N
  let r := (4:ℝ)^6 * K
  let s := (4:ℝ)^4 * r
  let h := (4 * ((1/2) * s + D r) * 2 + r) + J 2 (J 3 K N) N
  let c := h + 4 * N * (J 1 h N) + 4 * (J 1 h N) * N + 4 * (D h) * (4 * N * N)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hD : ∀ a : ℝ, 0 ≤ a → 0 ≤ D a := by
    intro a ha
    dsimp [D,J,signedInsertionJetConstant]
    positivity
  have hh : 0 ≤ h := by
    dsimp [h]
    have := hD r hr
    dsimp [J,signedInsertionJetConstant]
    positivity
  have hc : 0 ≤ c := by
    dsimp [c]
    have := hD h hh
    dsimp [J,signedInsertionJetConstant]
    positivity
  refine ⟨c + 1,by linarith,?_⟩
  intro x R β hR hβ
  have hRic : signedTensorJetsBound g (signedRicciContraction g R) r x :=
    signedTensorJetsBound_trace g hdim _ x
      (signedTensorJetsBound_permutation g R covariantFourTracePerm x hR)
  have hSc : signedTensorJetsBound g (signedScalarContraction g R) s x :=
    signedTensorJetsBound_trace g hdim _ x hRic
  have hdRic := double_bound g hdim _ β x hr hN hRic hβ
  have hHalf := signedTensorJetsBound_smul g _ (1/2 : ℝ) x hSc
  norm_num only [show |(1/2 : ℝ)| = 1/2 by norm_num] at hHalf
  have hF := signedTensorJetsBound_sub g _ _ x hHalf hdRic
  have hProd := signedTensorJetsBound_product g _ (metricTensorField g) x
    (add_nonneg (by positivity) (hD r hr)) (by norm_num) hF
    (signedTensorJetsBound_metric g hdim x)
  have hRad1 := signedTensorJetsBound_insertion g hdim
    (Tensor0SField.domDomCongr ∞ covariantFourTracePerm R) β x hK hN
    (signedTensorJetsBound_permutation g R covariantFourTracePerm x hR) hβ
  have hRad := signedTensorJetsBound_insertion g hdim _ β x
    (by dsimp [signedInsertionJetConstant]; positivity) hN hRad1 hβ
  have hH : signedTensorJetsBound g (signedHorizontalContraction g R β) h x :=
    signedTensorJetsBound_add g _ _ x
      (signedTensorJetsBound_sub g _ _ x hProd hRic) hRad
  have hI := signedTensorJetsBound_insertion g hdim _ β x hh hN hH hβ
  have hIswap := signedTensorJetsBound_insertion g hdim
    (Tensor0SField.domDomCongr ∞ (Equiv.swap 0 1) (signedHorizontalContraction g R β)) β x
    hh hN (signedTensorJetsBound_permutation g _ (Equiv.swap 0 1) x hH) hβ
  have hP1 := signedTensorJetsBound_product g β _ x hN
    (by dsimp [J,signedInsertionJetConstant]; positivity) hβ hI
  have hP2 := signedTensorJetsBound_product g _ β x
    (by dsimp [J,signedInsertionJetConstant]; positivity) hN hIswap hβ
  have hDbl := double_bound g hdim _ β x hh hN hH hβ
  have hββ := signedTensorJetsBound_product g β β x hN hN hβ hβ
  have hP3 := signedTensorJetsBound_product g _ _ x (hD h hh)
    (by positivity) hDbl hββ
  have hE : signedTensorJetsBound g (signedPlaneContractionPolynomial g R β) c x :=
    signedTensorJetsBound_add g _ _ x
      (signedTensorJetsBound_sub g _ _ x
        (signedTensorJetsBound_sub g _ _ x hH hP1) hP2) hP3
  intro j hj
  exact (hE j hj).trans (by linarith)

/-- The same uniform estimate for the actual curvature tensor and actual
lowered normal. No eigenframe, eigenvalue simplicity, or unit extension is needed. -/
theorem exists_signedPlaneTensor_jet_bound (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (K N : ℝ) (hK : 0 ≤ K) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : M) (ν : SmoothTangentField (I := I) (M := M)),
      signedTensorJetsBound g (metricRm04 g) K x →
      signedTensorJetsBound g (partialEval0SField (metricTensorField g) ν) N x →
      signedTensorJetsBound g (signedPlaneTensor g ν) C x := by
  obtain ⟨C,hC,h⟩ := exists_signedPlaneContractionPolynomial_jet_bound g hdim K N hK hN
  refine ⟨C,hC,?_⟩
  intro x ν hR hν
  have hν' : signedTensorJetsBound g
      (smoothTensorInsertFirst (metricTensorField g) ν) N x := by
    simpa only [signedNormalCovector_eq_partialEval] using hν
  simpa only [signedPlaneContractionPolynomial_actual] using
    h x (metricRm04 g) (smoothTensorInsertFirst (metricTensorField g) ν) hR hν'

end RicciFlow.VolumeDichotomy
