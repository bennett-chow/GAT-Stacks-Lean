import SpinCIndex.evidence.ProCocycleMatrixCurvatureConsumer
import SpinCIndex.evidence.ProCurvatureCoordinatesConsumer

/-! Actual LC Cartan curvature and all ordered two-form entries. The same metric,
local coframe and original tangent connection are retained. No symmetry or
six-pair-to-ordered-pair identification is supplied as an assumption. -/

noncomputable section
open Bundle Manifold DifferentialGeometry Filter Set
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open IndexTheory.Index IndexTheory.Index.Spin4 IndexTheory.Index.TwoFormRepresentation4
open IndexTheory.SpinCIndex.ProLocalCurvatureConsumer
open IndexTheory.SpinCIndex.ProCocycleMatrixCurvatureConsumer
open scoped Manifold ContDiff Topology Matrix
namespace IndexTheory.SpinCIndex.ProLCCartanCurvatureConsumer

/-- Six increasing-pair coordinates recover EVERY ordered evaluation of the
same actual alternating form, including repeated and reversed inputs. -/
theorem skewMatrix_coordinates {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (form : V [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → V) (a b : Fin 4) :
    skewMatrix (TwoFormWedge4.coordinates form v) a b = form ![v a, v b] := by
  have hs (i j : Fin 4) : form ![v j, v i] = -form ![v i, v j] := by
    have h := form.toAlternatingMap.map_swap ![v i, v j] (show (0 : Fin 2) ≠ 1 by decide)
    have he : (![v i, v j] ∘ Equiv.swap (0 : Fin 2) 1) = ![v j, v i] := by
      ext k
      fin_cases k <;> rfl
    exact he ▸ h
  have h := skewMatrix_entries (fun i j => form ![v i, v j]) hs
  exact congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B a b) h

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual LC Cartan expression is the original intrinsic curvature in a
locally smooth metric coframe. The moving-field bracket is retained. -/
theorem leviCivitaCartan_curvature
    (g : SmoothRiemannianMetric I M) (q : ∀ y, MetricTangentCoframe g y)
    {U : Set M} (hU : IsOpen U)
    (hq : ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {x : M} (hx : x ∈ U) (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (w : EuclideanSpace ℝ (Fin 4)) :
    (q x).toContinuousLinearEquiv g
      (riemannOp (LeviCivita g) x (X x) (Y x) (((q x).toContinuousLinearEquiv g).symm w)) =
      (mvfderiv I (fun y => leviCivitaCartanForm g q y (Y y)) x (X x) -
        mvfderiv I (fun y => leviCivitaCartanForm g q y (X y)) x (Y x) +
        (leviCivitaCartanForm g q x (X x)).comp (leviCivitaCartanForm g q x (Y x)) -
        (leviCivitaCartanForm g q x (Y x)).comp (leviCivitaCartanForm g q x (X x)) -
        leviCivitaCartanForm g q x (VectorField.mlieBracket I X Y x)) w := by
  have hi := intrinsic_curvature_eq_local (LeviCivita g) hU hx hX hY (hq w)
  rw [hi]
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  let := LeviCivita_isContMDiff g
  have hqn : ∀ᶠ y in 𝓝 x, ∀ u : EuclideanSpace ℝ (Fin 4),
      ContMDiffAt I I.tangent 2
        (fun z => (⟨z, (q z).symm u⟩ : TangentBundle I M)) y := by
    filter_upwards [hU.mem_nhds hx] with y hy u
    exact ((hq u).contMDiffAt (hU.mem_nhds hy)).of_le (by simp)
  have hc := @column_curvature_constFrame (EuclideanSpace ℝ (Fin 4)) H M
    (EuclideanSpace ℝ (Fin 4)) _ _ _ _ I _ _ _ _ _ _ _ (TangentSpace I)
    (metricTangentNormedAddCommGroup g) (metricTangentInnerProductSpace g)
    _ _ _ _ _ (LeviCivita g) (LeviCivita_isContMDiff g) q x hqn X Y
    ((hX.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
    ((hY.contMDiffAt (hU.mem_nhds hx)).of_le (by simp)) w
  exact hc

/-- The actual intrinsic curvature in the supplied metric coframe has the
ordered entries used by the finite spin representation. No pair-symmetry
assumption or exchange of endomorphism and tangent pair indices is needed. -/
theorem originalIntrinsicCurvature_rotationCoordinates
    (g : SmoothRiemannianMetric I M) (x : M) (q : MetricTangentCoframe g x)
    (a b : Fin 4) (r : Fin 6) :
    let B := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q
    rotationCoefficients
      ((q.toContinuousLinearEquiv g).toContinuousLinearMap.comp
        ((riemannOp (LeviCivita g) x (B a) (B b)).comp
          (q.toContinuousLinearEquiv g).symm.toContinuousLinearMap)) r =
      skewMatrix (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g B) B r) a b := by
  dsimp only
  change ((q.toContinuousLinearEquiv g)
    (riemannOp (LeviCivita g) x
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q a)
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q b)
      ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairSecond r) 1))))
        (pairFirst r) = _
  rw [show curvatureCoordinates (metricCurvatureTwoFormMatrixAt g
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q))
      (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q) r =
      TwoFormWedge4.coordinates
        (metricCurvatureTwoFormMatrixAt g
          (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q)
            (pairFirst r) (pairSecond r))
        (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g q) from rfl,
    skewMatrix_coordinates]
  simp only [metricCurvatureTwoFormMatrixAt, metricCurvatureTwoFormAt_apply,
    metricRm04StandardAt_apply, metricRm04At_inner, metricCov, Matrix.cons_val_zero, Matrix.cons_val_one,
    metricCoframeBasis_apply4]
  change _ = g.inner x
    (riemannOp (LeviCivita g) x
      ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
      ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1))
      ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairSecond r) 1)))
    ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairFirst r) 1))
  have h := MetricTangentCoframe.inner_symm_continuousLinearEquiv g q
    ((q.toContinuousLinearEquiv g)
      (riemannOp (LeviCivita g) x
        ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
        ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1))
        ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single (pairSecond r) 1))))
    (EuclideanSpace.single (pairFirst r) 1)
  simpa [EuclideanSpace.inner_single_right] using h.symm

/-- For the actual original LC spin-c connection factory, the tangent Cartan
component match is DERIVED on every ordered tangent pair. The determinant data
are retained unchanged; their global curvature comparison is separate. -/
theorem originalLCTangentCartan_rotationCoordinates
    {ι : Type*} {C : SpinCCocycle4 I M ι}
    (g : SmoothRiemannianMetric I M) (q : ι → ∀ y, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (α : ι → ∀ y : M, TangentSpace I y →L[ℝ] ℂ)
    (hαimag : ∀ i, ∀ y ∈ C.baseSet i, ∀ X : TangentSpace I y,
      star (α i y X) = -α i y X)
    (hαoverlap : ∀ i j, ∀ y ∈ C.baseSet i ∩ C.baseSet j, ∀ X : TangentSpace I y,
      α j y X = α i y X - (spinCDeterminant (C.transition i j y) : ℂ)⁻¹ *
        mvfderiv I (fun z => (spinCDeterminant (C.transition i j z) : ℂ)) y X)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) (a b : Fin 4) :
    let A := leviCivitaSpinCConnectionForms g q hmatch hq α hαimag hαoverlap
    let B := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q i x)
    rotationCoefficients (originalTangentCartan A i
      (fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
      (fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1)) x) =
        fun r => skewMatrix (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g B) B r) a b := by
  dsimp only
  let A := leviCivitaSpinCConnectionForms g q hmatch hq α hαimag hαoverlap
  let B := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (q i x)
  let X : ∀ y, TangentSpace I y :=
    fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
  let Y : ∀ y, TangentSpace I y :=
    fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1)
  have hT : originalTangentCartan A i X Y x =
      ((q i x).toContinuousLinearEquiv g).toContinuousLinearMap.comp
        ((riemannOp (LeviCivita g) x (B a) (B b)).comp
          ((q i x).toContinuousLinearEquiv g).symm.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro w
    have h := leviCivitaCartan_curvature g (q i) (C.isOpen_baseSet i) (hq i) hx X Y
      (hq i (EuclideanSpace.single a 1)) (hq i (EuclideanSpace.single b 1)) w
    simpa only [A, originalTangentCartan, leviCivitaSpinCConnectionForms, B,
      metricCoframeBasis_apply4, X, Y, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] using h.symm
  change rotationCoefficients (originalTangentCartan A i X Y x) = _
  rw [hT]
  funext r
  exact originalIntrinsicCurvature_rotationCoordinates g x (q i x) a b r

#check @originalLCTangentCartan_rotationCoordinates
#print axioms originalLCTangentCartan_rotationCoordinates

#check @originalIntrinsicCurvature_rotationCoordinates
#print axioms originalIntrinsicCurvature_rotationCoordinates

#check @skewMatrix_coordinates
#print axioms skewMatrix_coordinates
#check @leviCivitaCartan_curvature
#print axioms leviCivitaCartan_curvature
end IndexTheory.SpinCIndex.ProLCCartanCurvatureConsumer
