import SpinCIndex.evidence.ProChiralAlgebraConsumer
import SpinCIndex.evidence.ProCurvatureMatrixConsumer

/-! A bounded original-carrier check of the remaining finite-curvature interface.
The hypotheses are FULL block-operator matches. The chiral projection maps are
not asserted to preserve products of arbitrary matrices. This file constructs
no geometric curvature match and no heat coefficient. -/

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
open IndexTheory.SpinCIndex.ProGradedFrameConsumer
open IndexTheory.SpinCIndex.ProGradedCoefficientConsumer
open IndexTheory.SpinCIndex.ProCurvatureMatrixConsumer
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.SpinCIndex.ProPairedCurvatureConsumer

private local instance : NormedAddCommGroup OriginalChiralEndPair :=
  @NonUnitalNormedRing.toNormedAddCommGroup OriginalChiralEndPair
    (inferInstance : NonUnitalNormedRing OriginalChiralEndPair)
private local instance : NormedSpace ℝ OriginalChiralEndPair :=
  NormedAlgebra.toNormedSpace OriginalChiralEndPair
private local instance : NormedAddCommGroup OriginalFiberEnd :=
  @NonUnitalNormedRing.toNormedAddCommGroup OriginalFiberEnd
    (inferInstance : NonUnitalNormedRing OriginalFiberEnd)
private local instance : NormedSpace ℝ OriginalFiberEnd :=
  NormedAlgebra.toNormedSpace OriginalFiberEnd

/-- An EVEN matrix is recovered from its two actual chiral restrictions.
The commutation hypothesis is essential for this full operator equality; no
multiplicativity of the projections on arbitrary matrices is asserted. -/
theorem originalChiralAlgebraBlock_matrix_of_commute
    (A : SpinMatrix) (hA : chirality * A = A * chirality) :
    originalChiralAlgebraBlock (positiveActionMatrixCLM A, negativeActionMatrixCLM A) =
      A.toEuclideanLin.toContinuousLinearMap := by
  have hc : fiberChirality * A.toEuclideanLin = A.toEuclideanLin * fiberChirality := by
    apply LinearMap.ext
    intro ψ
    have h := congrArg (fun T : SpinMatrix => T.toEuclideanLin ψ) hA
    change chirality.toEuclideanLin (A.toEuclideanLin ψ) =
      A.toEuclideanLin (chirality.toEuclideanLin ψ)
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h
  have hp (v : positiveSpinors) : A.toEuclideanLin (v : SpinorFiber) ∈ positiveSpinors := by
    have hv : fiberChirality (v : SpinorFiber) = (v : SpinorFiber) := by
      have h := v.property
      simpa only [positiveSpinors, Module.End.mem_eigenspace_iff, one_smul] using h
    change A.toEuclideanLin (v : SpinorFiber) ∈ fiberChirality.eigenspace (1 : ℂ)
    rw [Module.End.mem_eigenspace_iff, one_smul]
    have h := congrArg (fun T : Module.End ℂ SpinorFiber => T (v : SpinorFiber)) hc
    change fiberChirality (A.toEuclideanLin (v : SpinorFiber)) =
      A.toEuclideanLin (fiberChirality (v : SpinorFiber)) at h
    exact h.trans (congrArg A.toEuclideanLin hv)
  have hm (v : negativeSpinors) : A.toEuclideanLin (v : SpinorFiber) ∈ negativeSpinors := by
    have hv : fiberChirality (v : SpinorFiber) = -(v : SpinorFiber) := by
      have h := v.property
      simpa only [negativeSpinors, Module.End.mem_eigenspace_iff, neg_one_smul] using h
    change A.toEuclideanLin (v : SpinorFiber) ∈ fiberChirality.eigenspace (-1 : ℂ)
    rw [Module.End.mem_eigenspace_iff, neg_one_smul]
    have h := congrArg (fun T : Module.End ℂ SpinorFiber => T (v : SpinorFiber)) hc
    change fiberChirality (A.toEuclideanLin (v : SpinorFiber)) =
      A.toEuclideanLin (fiberChirality (v : SpinorFiber)) at h
    simpa only [hv, map_neg] using h
  have hpval (v : positiveSpinors) :
      ((positiveActionMatrixCLM A) v : SpinorFiber) = A.toEuclideanLin (v : SpinorFiber) := by
    let w : positiveSpinors := ⟨A.toEuclideanLin (v : SpinorFiber), hp v⟩
    exact congrArg (fun z : positiveSpinors => (z : SpinorFiber))
      (positiveSpinorEquiv.apply_symm_apply w)
  have hmval (v : negativeSpinors) :
      ((negativeActionMatrixCLM A) v : SpinorFiber) = A.toEuclideanLin (v : SpinorFiber) := by
    let w : negativeSpinors := ⟨A.toEuclideanLin (v : SpinorFiber), hm v⟩
    exact congrArg (fun z : negativeSpinors => (z : SpinorFiber))
      (negativeSpinorEquiv.apply_symm_apply w)
  apply ContinuousLinearMap.ext
  intro ψ
  change ((positiveActionMatrixCLM A) (originalChiralSplit ψ).1 : SpinorFiber) +
    ((negativeActionMatrixCLM A) (originalChiralSplit ψ).2 : SpinorFiber) = A.toEuclideanLin ψ
  rw [hpval, hmval, ← map_add]
  exact congrArg A.toEuclideanLin (originalChiralSplit.symm_apply_apply ψ)

/-- The original finite Dirac potential is even, so its actual chiral blocks
recover the SAME full matrix action. -/
theorem originalChiralAlgebraBlock_diracPotential (s : ℝ) (F : Fin 6 → ℂ) :
    originalChiralAlgebraBlock
      (positiveActionMatrixCLM (diracPotential s F), negativeActionMatrixCLM (diracPotential s F)) =
      (diracPotential s F).toEuclideanLin.toContinuousLinearMap :=
  originalChiralAlgebraBlock_matrix_of_commute _ (chirality_commutes_diracPotential s F)

/-- The ordered spin-curvature matrix is even, for the same determinant
entries and the same tangent curvature coordinates. -/
theorem originalChiralAlgebraBlock_spinCurvatureOrdered
    (R : Matrix (Fin 6) (Fin 6) ℝ) (F : SpinMatrix) (i j : Fin 4) :
    originalChiralAlgebraBlock
      (positiveActionMatrixCLM (spinCurvatureOrdered R F i j),
        negativeActionMatrixCLM (spinCurvatureOrdered R F i j)) =
      (spinCurvatureOrdered R F i j).toEuclideanLin.toContinuousLinearMap := by
  apply originalChiralAlgebraBlock_matrix_of_commute
  simp [spinCurvatureOrdered, mul_add, add_mul, chirality_commutes_twoFormClifford]

/-- A FULL original block match preserves the trace of its ordered square.
An equality only of linear traces would not suffice. -/
theorem originalPairSquareTrace_of_block_match
    (B : OriginalChiralEndPair) (A : SpinMatrix)
    (h : originalChiralAlgebraBlock B = A.toEuclideanLin.toContinuousLinearMap) :
    chiralRealTrace (B * B) = (supertrace (A * A)).re := by
  rw [originalChiralPairTrace_eq_full, originalChiralAlgebraBlock_mul, h,
    originalFiberRealSupertrace_matrix_mul]

/-- The same geometric heat potential is K=-E. Its square keeps that sign
conversion without changing either chiral carrier or the complex trace. -/
theorem originalPairPotentialSquareTrace
    (K : OriginalChiralEndPair) (s : ℝ) (F : Fin 6 → ℂ)
    (h : originalChiralAlgebraBlock (-K) =
      (diracPotential s F).toEuclideanLin.toContinuousLinearMap) :
    chiralRealTrace (K * K) = -(complexWedgeTop F F).re := by
  have ht := originalPairSquareTrace_of_block_match (-K) (diracPotential s F) h
  have hn : (-K) * (-K) = K * K := by
    apply Prod.ext
    · exact neg_mul_neg K.1 K.1
    · exact neg_mul_neg K.2 K.2
  rw [hn, supertrace_diracPotential_sq, Complex.neg_re] at ht
  exact ht

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M] [T2Space M]

/-- FULL center curvature matches give the original metric Pontryagin
contraction. All ordered tangent pairs and the same original frame are retained. -/
theorem originalPairCurvatureSquareTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (F : SpinMatrix) (Ω : Fin 4 → Fin 4 → OriginalChiralEndPair)
    (h : ∀ i j, originalChiralAlgebraBlock (Ω i j) =
      (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b)
        F i j).toEuclideanLin.toContinuousLinearMap) :
    (∑ i, ∑ j, chiralRealTrace (Ω i j * Ω i j)) =
      -(8 * Real.pi ^ 2) * metricPontryaginFourForm g x b := by
  simp_rw [originalPairSquareTrace_of_block_match _ _ (h _ _)]
  have ht := congrArg Complex.re
    (original_metric_spin_curvature_trace_eq_pontryagin g x b hb F)
  simpa only [Complex.re_sum, Complex.ofReal_re] using ht

/-- The normalized coefficient after FULL geometric matches, in the SAME
actual tangent frame. The coefficient equality is the intermediate output of
the proved U2 theorem, not a public index hypothesis. The curvature two-form F
is shared by BOTH matches. No orientation or integral-Chern comparison follows
from this pointwise algebraic result alone. -/
theorem normalizedOriginalPairCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (s : ℝ)
    (F : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x [⋀^Fin 2]→L[ℝ] ℂ)
    (K U2 : OriginalChiralEndPair) (Ω : Fin 4 → Fin 4 → OriginalChiralEndPair)
    (hK : originalChiralAlgebraBlock (-K) =
      (diracPotential s (TwoFormWedge4.coordinates F b)).toEuclideanLin.toContinuousLinearMap)
    (hΩ : ∀ i j, originalChiralAlgebraBlock (Ω i j) =
      (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g b) b)
        (fun k l => F ![b k, b l]) i j).toEuclideanLin.toContinuousLinearMap)
    (hU2 : chiralRealTrace U2 =
      (1 / 2 : ℝ) * chiralRealTrace (K * K) +
      (1 / 12 : ℝ) * ∑ i, ∑ j, chiralRealTrace (Ω i j * Ω i j)) :
    ((4 * Real.pi) ^ 2)⁻¹ * chiralRealTrace U2 =
      -(ContinuousAlternatingMap.wedgeProduct F F (ContinuousLinearMap.mul ℝ ℂ) b).re /
        (32 * Real.pi ^ 2) - metricPontryaginFourForm g x b / 24 := by
  rw [hU2, originalPairPotentialSquareTrace K s _ hK, complexWedgeTop_coordinates,
    originalPairCurvatureSquareTrace g x b hb _ Ω hΩ]
  field_simp [Real.pi_ne_zero]
  ring

#check @originalChiralAlgebraBlock_matrix_of_commute
#print axioms originalChiralAlgebraBlock_matrix_of_commute
#check @originalChiralAlgebraBlock_diracPotential
#print axioms originalChiralAlgebraBlock_diracPotential
#check @originalChiralAlgebraBlock_spinCurvatureOrdered
#print axioms originalChiralAlgebraBlock_spinCurvatureOrdered
#check @originalPairSquareTrace_of_block_match
#print axioms originalPairSquareTrace_of_block_match
#check @originalPairPotentialSquareTrace
#print axioms originalPairPotentialSquareTrace
#check @originalPairCurvatureSquareTrace
#print axioms originalPairCurvatureSquareTrace

#check @normalizedOriginalPairCoefficient
#print axioms normalizedOriginalPairCoefficient

end IndexTheory.SpinCIndex.ProPairedCurvatureConsumer
