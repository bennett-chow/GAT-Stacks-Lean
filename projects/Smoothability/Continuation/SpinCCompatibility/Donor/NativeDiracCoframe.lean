import Continuation.SpinCCompatibility.Donor.NativeDirac4

/-! Selected donor NativeDiracCoframe declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def cliffordAction : EuclideanSpace ℝ (Fin 4) →L[ℝ]
    (SpinorFiber →L[ℝ] SpinorFiber) :=
  matrixActionCLM.comp symbol.toContinuousLinearMap

@[simp] theorem cliffordAction_apply (v : EuclideanSpace ℝ (Fin 4))
    (ψ : SpinorFiber) : cliffordAction v ψ = fiberSymbol v ψ := by
  exact congrArg (fun L : Module.End ℂ SpinorFiber => L ψ) (fiberSymbol_eq v).symm

theorem clifford_contraction_orthonormal
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] SpinorFiber) :
    (∑ i, cliffordAction (b i) (L (b i))) =
      ∑ i, matrixAction (clifford i) (L (EuclideanSpace.single i 1)) := by
  have hspan (v : EuclideanSpace ℝ (Fin 4)) :
      ∑ i, v i • EuclideanSpace.single i 1 = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hspan' (j : Fin 4) : ∑ i, b i j • b i = EuclideanSpace.single j 1 := by
    simpa only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] using
      b.sum_repr' (EuclideanSpace.single j 1)
  have hc (v : EuclideanSpace ℝ (Fin 4)) (ψ : SpinorFiber) :
      cliffordAction v ψ = ∑ j, v j • cliffordAction (EuclideanSpace.single j 1) ψ := by
    calc
      _ = cliffordAction (∑ j, v j • EuclideanSpace.single j 1) ψ := by rw [hspan]
      _ = _ := by simp only [map_sum, map_smul, sum_apply, smul_apply]
  rw [show (∑ i, cliffordAction (b i) (L (b i))) =
    ∑ i, ∑ j, b i j • cliffordAction (EuclideanSpace.single j 1) (L (b i)) from
      Finset.sum_congr rfl (fun i _ => hc (b i) (L (b i)))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = cliffordAction (EuclideanSpace.single j 1) (∑ i, b i j • L (b i)) := by
      simp only [map_sum, map_smul]
    _ = cliffordAction (EuclideanSpace.single j 1) (L (∑ i, b i j • b i)) := by
      simp only [map_sum, map_smul]
    _ = cliffordAction (EuclideanSpace.single j 1) (L (EuclideanSpace.single j 1)) := by rw [hspan']
    _ = _ := by
      change matrixAction (symbol (EuclideanSpace.single j 1)) _ = _
      rw [← representation_symbol, representation_basis]

theorem chiralContractionPlus_orthonormal
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] positiveSpinors) :
    (∑ a, chiralSymbolPlus (b a) (L (b a))) =
      ∑ a, chiralSymbolPlus (EuclideanSpace.single a 1) (L (EuclideanSpace.single a 1)) := by
  apply Subtype.ext
  have h := clifford_contraction_orthonormal b ((positiveSpinors.subtypeL.restrictScalars ℝ).comp L)
  change (∑ a, (symbol (b a)).toEuclideanLin (L (b a) : SpinorFiber)) =
    ∑ a, (clifford a).toEuclideanLin (L (EuclideanSpace.single a 1) : SpinorFiber) at h
  simp only [Submodule.coe_sum]
  change (∑ a, fiberSymbol (b a) (L (b a) : SpinorFiber)) =
    ∑ a, fiberSymbol (EuclideanSpace.single a 1) (L (EuclideanSpace.single a 1) : SpinorFiber)
  simpa only [fiberSymbol_eq, ← representation_symbol, representation_basis] using h

theorem chiralContractionMinus_orthonormal
    (b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] negativeSpinors) :
    (∑ a, chiralSymbolMinus (b a) (L (b a))) =
      ∑ a, chiralSymbolMinus (EuclideanSpace.single a 1) (L (EuclideanSpace.single a 1)) := by
  apply Subtype.ext
  have h := clifford_contraction_orthonormal b ((negativeSpinors.subtypeL.restrictScalars ℝ).comp L)
  change (∑ a, (symbol (b a)).toEuclideanLin (L (b a) : SpinorFiber)) =
    ∑ a, (clifford a).toEuclideanLin (L (EuclideanSpace.single a 1) : SpinorFiber) at h
  simp only [Submodule.coe_sum]
  change (∑ a, fiberSymbol (b a) (L (b a) : SpinorFiber)) =
    ∑ a, fiberSymbol (EuclideanSpace.single a 1) (L (EuclideanSpace.single a 1) : SpinorFiber)
  simpa only [fiberSymbol_eq, ← representation_symbol, representation_basis] using h

theorem chiralContractionPlus_coframe
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (q p : T ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (L : T →L[ℝ] positiveSpinors) :
    (∑ a, chiralSymbolPlus (q (p.symm (EuclideanSpace.single a 1)))
      (L (p.symm (EuclideanSpace.single a 1)))) =
    ∑ a, chiralSymbolPlus (EuclideanSpace.single a 1) (L (q.symm (EuclideanSpace.single a 1))) := by
  simpa only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply,
    LinearIsometryEquiv.trans_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.symm_apply_apply] using
    chiralContractionPlus_orthonormal
      ((EuclideanSpace.basisFun (Fin 4) ℝ).map (p.symm.trans q))
      (L.comp q.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem chiralContractionMinus_coframe
    {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (q p : T ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (L : T →L[ℝ] negativeSpinors) :
    (∑ a, chiralSymbolMinus (q (p.symm (EuclideanSpace.single a 1)))
      (L (p.symm (EuclideanSpace.single a 1)))) =
    ∑ a, chiralSymbolMinus (EuclideanSpace.single a 1)
      (L (q.symm (EuclideanSpace.single a 1))) := by
  simpa only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply,
    LinearIsometryEquiv.trans_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.symm_apply_apply] using
    chiralContractionMinus_orthonormal
      ((EuclideanSpace.basisFun (Fin 4) ℝ).map (p.symm.trans q))
      (L.comp q.symm.toContinuousLinearEquiv.toContinuousLinearMap)

section Manifold
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

theorem bundleDiracPlus_coframe (s : ∀ x, C.positiveCore.Fiber x) (x : M)
    (p : MetricTangentCoframe g x) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    bundleDiracPlus A g q s x =
      ∑ a : Fin 4, C.bundleCliffordPlus q x (p.symm (EuclideanSpace.single a 1))
        (A.positiveCovariantDerivative s x (p.symm (EuclideanSpace.single a 1))) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  change (∑ a : Fin 4, chiralSymbolPlus
    (q (C.indexAt x) x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))
      (A.positiveCovariantDerivative s x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))) =
    ∑ a : Fin 4, chiralSymbolPlus (q (C.indexAt x) x (p.symm (EuclideanSpace.single a 1)))
      (A.positiveCovariantDerivative s x (p.symm (EuclideanSpace.single a 1)))
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact (chiralContractionPlus_coframe (q (C.indexAt x) x) p
    (show TangentSpace I x →L[ℝ] positiveSpinors from A.positiveCovariantDerivative s x)).symm

theorem bundleDiracMinus_coframe (s : ∀ x, C.negativeCore.Fiber x) (x : M)
    (p : MetricTangentCoframe g x) :
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    bundleDiracMinus A g q s x =
      ∑ a : Fin 4, C.bundleCliffordMinus q x (p.symm (EuclideanSpace.single a 1))
        (A.negativeCovariantDerivative s x (p.symm (EuclideanSpace.single a 1))) := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  change (∑ a : Fin 4, chiralSymbolMinus
    (q (C.indexAt x) x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))
      (A.negativeCovariantDerivative s x ((q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))) =
    ∑ a : Fin 4, chiralSymbolMinus (q (C.indexAt x) x (p.symm (EuclideanSpace.single a 1)))
      (A.negativeCovariantDerivative s x (p.symm (EuclideanSpace.single a 1)))
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact (chiralContractionMinus_coframe (q (C.indexAt x) x) p
    (show TangentSpace I x →L[ℝ] negativeSpinors from A.negativeCovariantDerivative s x)).symm

end Manifold

end
end IndexTheory.Index.Spin4
