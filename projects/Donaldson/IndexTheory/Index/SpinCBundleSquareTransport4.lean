import IndexTheory.Index.SpinCBundleConnectionLaplacian4
import IndexTheory.Index.SpinManifoldDiracSquare4


namespace IndexTheory.Index.Spin4.BundleSquareTransport4.Helpers
noncomputable section
open scoped Manifold ContDiff Matrix

private theorem matrix_mem_chirality_eigenspace (B : SpinMatrix)
    (hB : chirality * B = B * chirality) (eigenvalue : ℂ) {ψ : SpinorFiber}
    (hψ : ψ ∈ fiberChirality.eigenspace eigenvalue) :
    B.toEuclideanLin ψ ∈ fiberChirality.eigenspace eigenvalue := by
  rw [Module.End.mem_eigenspace_iff] at hψ ⊢
  have h := congrArg (fun D : SpinMatrix => D.toEuclideanLin ψ) hB
  simp only [Matrix.toLpLin_mul_same] at h
  change fiberChirality (B.toEuclideanLin ψ) = B.toEuclideanLin (fiberChirality ψ) at h
  rw [h, hψ, map_smul]

theorem chiralSymbolPlus_coe (v : EuclideanSpace ℝ (Fin 4)) (ψ : positiveSpinors) :
    (chiralSymbolPlus v ψ : SpinorFiber) = fiberSymbol v (ψ : SpinorFiber) := rfl

theorem chiralSymbolMinus_coe (v : EuclideanSpace ℝ (Fin 4)) (ψ : negativeSpinors) :
    (chiralSymbolMinus v ψ : SpinorFiber) = fiberSymbol v (ψ : SpinorFiber) := rfl

theorem fiberSymbol_axis (a : Fin 4) (ψ : SpinorFiber) :
    fiberSymbol (EuclideanSpace.single a 1) ψ = matrixAction (clifford a) ψ := by
  rw [fiberSymbol_eq, ← representation_symbol, representation_basis, matrixAction_apply]

section Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

theorem positiveForm_coe (A : SpinCConnectionForms4 C) (i : ι) (x : M)
    (X : TangentSpace I x) (ψ : positiveSpinors) :
    (A.positiveForm i x X ψ : SpinorFiber) = (A.matrixForm i x X).toEuclideanLin (ψ : SpinorFiber) := by
  have hB : chirality * A.matrixForm i x X = A.matrixForm i x X * chirality :=
    spinCMatrix_chirality _
  let z : positiveSpinors := ⟨(A.matrixForm i x X).toEuclideanLin ψ,
    matrix_mem_chirality_eigenspace _ hB 1 ψ.property⟩
  exact congrArg Subtype.val (positiveSpinorEquiv.apply_symm_apply z)

theorem negativeForm_coe (A : SpinCConnectionForms4 C) (i : ι) (x : M)
    (X : TangentSpace I x) (ψ : negativeSpinors) :
    (A.negativeForm i x X ψ : SpinorFiber) = (A.matrixForm i x X).toEuclideanLin (ψ : SpinorFiber) := by
  have hB : chirality * A.matrixForm i x X = A.matrixForm i x X * chirality :=
    spinCMatrix_chirality _
  let z : negativeSpinors := ⟨(A.matrixForm i x X).toEuclideanLin ψ,
    matrix_mem_chirality_eigenspace _ hB (-1) ψ.property⟩
  exact congrArg Subtype.val (negativeSpinorEquiv.apply_symm_apply z)

theorem mvfderiv_positive_coe {s : M → positiveSpinors} {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ, positiveSpinors) s x) (X : TangentSpace I x) :
    (mvfderiv I s x X : SpinorFiber) =
      mvfderiv I (fun y => (s y : SpinorFiber)) x X :=
  (DeterminantConnection4.Helpers.mvfderiv_clm_comp_apply
    (positiveSpinors.subtypeL.restrictScalars ℝ) hs X).symm

theorem mvfderiv_negative_coe {s : M → negativeSpinors} {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ, negativeSpinors) s x) (X : TangentSpace I x) :
    (mvfderiv I s x X : SpinorFiber) =
      mvfderiv I (fun y => (s y : SpinorFiber)) x X :=
  (DeterminantConnection4.Helpers.mvfderiv_clm_comp_apply
    (negativeSpinors.subtypeL.restrictScalars ℝ) hs X).symm

end Connection

section LocalDirac
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

theorem localDiracPlus_coe (i : ι) {s : M → positiveSpinors} {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ, positiveSpinors) s x) :
    (BundleDiracComposition4.localDiracPlus A g q i s x : SpinorFiber) =
      ∑ a : Fin 4, matrixAction (clifford a)
        (mvfderiv I (fun y => (s y : SpinorFiber)) x
          (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) +
        matrixAction (A.matrixForm i x
          (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (s x)) := by
  simp only [BundleDiracComposition4.localDiracPlus, Submodule.coe_sum,
    chiralSymbolPlus_coe, Submodule.coe_add]
  apply Finset.sum_congr rfl
  intro a _
  rw [fiberSymbol_axis, mvfderiv_positive_coe hs, positiveForm_coe]
  rfl

theorem localDiracMinus_coe (i : ι) {s : M → negativeSpinors} {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ, negativeSpinors) s x) :
    (BundleDiracComposition4.localDiracMinus A g q i s x : SpinorFiber) =
      ∑ a : Fin 4, matrixAction (clifford a)
        (mvfderiv I (fun y => (s y : SpinorFiber)) x
          (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) +
        matrixAction (A.matrixForm i x
          (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) (s x)) := by
  simp only [BundleDiracComposition4.localDiracMinus, Submodule.coe_sum,
    chiralSymbolMinus_coe, Submodule.coe_add]
  apply Finset.sum_congr rfl
  intro a _
  rw [fiberSymbol_axis, mvfderiv_negative_coe hs, negativeForm_coe]
  rfl

end LocalDirac
end
end IndexTheory.Index.Spin4.BundleSquareTransport4.Helpers


namespace IndexTheory.Index.Spin4.BundleSquareTransport4.Helpers
noncomputable section
open Filter
open scoped Manifold ContDiff Topology
open BundleConnectionLaplacian4

section GenericFirstOrder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem localCovariantDerivative_map
    (B : ι → ∀ y : M, TangentSpace I y →L[ℝ] (F →L[ℝ] F))
    (D : ι → ∀ y : M, TangentSpace I y →L[ℝ] (G →L[ℝ] G))
    (T : F →L[ℝ] G)
    (hBD : ∀ i y X v, T (B i y X v) = D i y X (T v))
    (i : ι) {s : M → F} {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ, F) s x)
    (Y : ∀ y : M, TangentSpace I y) :
    T (localCovariantDerivative B i s Y x) =
      localCovariantDerivative D i (fun y => T (s y)) Y x := by
  simp only [localCovariantDerivative, map_add, hBD,
    DeterminantConnection4.Helpers.mvfderiv_clm_comp_apply T hs]

end GenericFirstOrder

section GenericLaplacian
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem localConnectionLaplacian_map
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (B : ι → ∀ y : M, TangentSpace I y →L[ℝ] (F →L[ℝ] F))
    (D : ι → ∀ y : M, TangentSpace I y →L[ℝ] (G →L[ℝ] G))
    (T : F →L[ℝ] G)
    (hBD : ∀ i y X v, T (B i y X v) = D i y X (T v))
    (q : ι → ∀ y : M, MetricTangentCoframe g y) (i : ι) {s : M → F} {x : M}
    (hs : ContMDiffAt I 𝓘(ℝ, F) ∞ s x)
    (hY : ∀ a : Fin 4, ContMDiffAt I I.tangent ∞ (fun y =>
      (⟨y, ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)⟩ :
        TangentBundle I M)) x)
    (hB : ∀ a : Fin 4, ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F) ∞ (fun y =>
      B i y (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) x) :
    T (localConnectionLaplacian g B q i s x) =
      localConnectionLaplacian g D q i (fun y => T (s y)) x := by
  have hsnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, F) s y := by
    have h1 : ContMDiffAt I 𝓘(ℝ, F) 1 s x := hs.of_le (by simp)
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp h1]
      with y hy
    exact hy.mdifferentiableAt (by simp)
  simp only [localConnectionLaplacian, map_neg, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  let Y : ∀ y : M, TangentSpace I y := fun y =>
    ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)
  let Z : ∀ y : M, TangentSpace I y := fun y =>
    DifferentialGeometry.Geometry.Connection.LeviCivita g Y y (Y y)
  have hinner : ContMDiffAt I 𝓘(ℝ, F) ∞ (localCovariantDerivative B i s Y) x :=
    (contMDiffAt_mvfderiv_vector_apply hs (hY a)).add ((hB a).clm_apply hs)
  have heq : (fun y => T (localCovariantDerivative B i s Y y)) =ᶠ[𝓝 x]
      localCovariantDerivative D i (fun y => T (s y)) Y := by
    filter_upwards [hsnear] with y hy
    exact localCovariantDerivative_map B D T hBD i hy Y
  change T (localCovariantDerivative B i (localCovariantDerivative B i s Y) Y x -
      localCovariantDerivative B i s Z x) =
    localCovariantDerivative D i (localCovariantDerivative D i (fun y => T (s y)) Y) Y x -
      localCovariantDerivative D i (fun y => T (s y)) Z x
  rw [map_sub,
    localCovariantDerivative_map B D T hBD i (hinner.mdifferentiableAt (by simp)) Y,
    localCovariantDerivative_map B D T hBD i (hs.mdifferentiableAt (by simp)) Z,
    localCovariantDerivative_congr D i Y heq]

end GenericLaplacian

section ChiralLaplacian
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
include R

theorem localConnectionLaplacian_positive_coe
    (i : ι) {s : M → positiveSpinors} {x : M}
    (hs : ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞ s x) (hx : x ∈ C.baseSet i) :
    (localConnectionLaplacian (F := positiveSpinors) g A.positiveForm q i s x : SpinorFiber) =
      localConnectionLaplacian g (fun i y => matrixActionCLM.comp (A.matrixForm i y))
        q i (fun y => (s y : SpinorFiber)) x := by
  apply localConnectionLaplacian_map g A.positiveForm
    (fun i y => matrixActionCLM.comp (A.matrixForm i y))
    (positiveSpinors.subtypeL.restrictScalars ℝ)
  · intro j y X v
    exact positiveForm_coe A j y X v
  · exact hs
  · intro a
    exact (R.frame_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)
  · intro a
    exact (R.positiveForm_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)

theorem localConnectionLaplacian_negative_coe
    (i : ι) {s : M → negativeSpinors} {x : M}
    (hs : ContMDiffAt I 𝓘(ℝ, negativeSpinors) ∞ s x) (hx : x ∈ C.baseSet i) :
    (localConnectionLaplacian (F := negativeSpinors) g A.negativeForm q i s x : SpinorFiber) =
      localConnectionLaplacian g (fun i y => matrixActionCLM.comp (A.matrixForm i y))
        q i (fun y => (s y : SpinorFiber)) x := by
  apply localConnectionLaplacian_map g A.negativeForm
    (fun i y => matrixActionCLM.comp (A.matrixForm i y))
    (negativeSpinors.subtypeL.restrictScalars ℝ)
  · intro j y X v
    exact negativeForm_coe A j y X v
  · exact hs
  · intro a
    exact (R.frame_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)
  · intro a
    exact (R.negativeForm_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)

end ChiralLaplacian
end
end IndexTheory.Index.Spin4.BundleSquareTransport4.Helpers


namespace IndexTheory.Index.Spin4.BundleSquareTransport4.GermHelpers
noncomputable section
open Filter
open DifferentialGeometry.Geometry.Connection
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The local Dirac expression depends only on the section germ and the
connection coefficient at the evaluation point. -/
theorem localFrameDirac_germ_congr
    {B B' : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber}
    (e : V → Fin 4 → V) {s t : V → SpinorFiber} {x : V}
    (hB : B x = B' x) (hs : s =ᶠ[𝓝 x] t) :
    localFrameDirac B e s x = localFrameDirac B' e t x := by
  simp only [localFrameDirac, connectionFormCovDeriv, hB, hs.fderiv_eq, hs.self_of_nhds]

/-- Equality of the connection germ identifies the genuine iterated local
Dirac expressions. No coefficient, section, or frame regularity is needed. -/
theorem localFrameDirac_sq_germ_congr
    {B B' : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber}
    (e : V → Fin 4 → V) (s : V → SpinorFiber) {x : V}
    (hB : B =ᶠ[𝓝 x] B') :
    localFrameDirac B e (localFrameDirac B e s) x =
      localFrameDirac B' e (localFrameDirac B' e s) x := by
  have hinner : localFrameDirac B e s =ᶠ[𝓝 x] localFrameDirac B' e s := by
    filter_upwards [hB] with y hy
    exact localFrameDirac_germ_congr e hy Filter.EventuallyEq.rfl
  exact localFrameDirac_germ_congr e hB.self_of_nhds hinner

end
end IndexTheory.Index.Spin4.BundleSquareTransport4.GermHelpers


namespace IndexTheory.Index.Spin4.BundleSquareTransport4.GermHelpers
noncomputable section
open Filter
open DifferentialGeometry.Geometry.Connection
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A moving-frame covariant derivative depends only on the section germ
and the connection coefficient at the evaluation point. -/
theorem frameDerivative_germ_congr
    {B B' : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber}
    (e : V → Fin 4 → V) (i : Fin 4) {s t : V → SpinorFiber} {x : V}
    (hB : B x = B' x) (hs : s =ᶠ[𝓝 x] t) :
    frameDerivative B e s i x = frameDerivative B' e t i x := by
  simp only [frameDerivative, connectionFormCovDeriv, hB, hs.fderiv_eq, hs.self_of_nhds]

/-- The Hessian expression is unchanged when the spinor connection germ
is replaced, with the tangent connection and moving frame kept fixed. -/
theorem frameHessian_coefficient_germ_congr
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    {B B' : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber}
    (e : V → Fin 4 → V) (s : V → SpinorFiber) {x : V}
    (hB : B =ᶠ[𝓝 x] B') (i j : Fin 4) :
    frameHessian A B e s x i j = frameHessian A B' e s x i j := by
  have hinner : frameDerivative B e s j =ᶠ[𝓝 x] frameDerivative B' e s j := by
    filter_upwards [hB] with y hy
    exact frameDerivative_germ_congr e j hy Filter.EventuallyEq.rfl
  have houter := frameDerivative_germ_congr e i hB.self_of_nhds hinner
  simp only [frameHessian, houter, connectionFormCovDeriv, hB.self_of_nhds]

/-- Equality of the spinor coefficient germ identifies the negative trace
of the actual moving-frame Hessian, without regularity assumptions. -/
theorem frameConnectionLaplacian_coefficient_germ_congr
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    {B B' : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber}
    (e : V → Fin 4 → V) (s : V → SpinorFiber) {x : V}
    (hB : B =ᶠ[𝓝 x] B') :
    frameConnectionLaplacian A B e s x = frameConnectionLaplacian A B' e s x := by
  simp only [frameConnectionLaplacian, frameHessian_coefficient_germ_congr A e s hB]

end
end IndexTheory.Index.Spin4.BundleSquareTransport4.GermHelpers


namespace IndexTheory.Index.Spin4.BundleSquareTransport4
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection Filter Set
open scoped Manifold ContDiff Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section Transport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pullback of an actual tangent one-form along the inverse manifold chart. -/
def inverseChartPullback (B : ∀ x : M, TangentSpace I x →L[ℝ] F)
    (a : M) (z : E) : E →L[ℝ] F :=
  (B ((extChartAt I a).symm z)).comp
    ((mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm z).comp
      (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm.toContinuousLinearMap)

/-- The ordinary chart derivative is the original manifold derivative on
the actual inverse-chart tangent vector. -/
theorem fderiv_inverseChart_apply (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) {s : M → F}
    (hs : MDifferentiableAt I 𝓘(ℝ, F) s ((extChartAt I a).symm z)) (X : E) :
    fderiv ℝ (s ∘ (extChartAt I a).symm) z X =
      mvfderiv I s ((extChartAt I a).symm z)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm z
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm X)) := by
  have hf := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hz)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hs hf
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) z).symm X)
  rw [mvfderiv_model_apply_eq_fderiv, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

/-- Pullback evaluations in coordinate metric-frame directions equal the
original one-form evaluations on the genuine metric frame. -/
theorem inverseChartPullback_metricFrame
    (g : SmoothRiemannianMetric I M) (q : ∀ x : M, MetricTangentCoframe g x)
    (B : ∀ x : M, TangentSpace I x →L[ℝ] F) (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) (u : E) :
    inverseChartPullback B a z (metricChartFrame g q a z u) =
      B ((extChartAt I a).symm z)
        (((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm u) := by
  simp only [inverseChartPullback, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, mfderiv_inverseChart_metricChartFrame g q a hz]

/-- Exact ordinary/manifold derivative comparison in moving-frame directions. -/
theorem fderiv_inverseChart_metricFrame
    (g : SmoothRiemannianMetric I M) (q : ∀ x : M, MetricTangentCoframe g x)
    (a : M) {z : E} (hz : z ∈ (extChartAt I a).target) {s : M → F}
    (hs : MDifferentiableAt I 𝓘(ℝ, F) s ((extChartAt I a).symm z)) (u : E) :
    fderiv ℝ (s ∘ (extChartAt I a).symm) z (metricChartFrame g q a z u) =
      mvfderiv I s ((extChartAt I a).symm z)
        (((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm u) := by
  rw [fderiv_inverseChart_apply a hz hs, mfderiv_inverseChart_metricChartFrame g q a hz]

/-- The actual pulled-back connection expression has the original `d+B`
value in a genuine metric-frame direction. -/
theorem connectionFormCovDeriv_inverseChart_metricFrame
    (g : SmoothRiemannianMetric I M) (q : ∀ x : M, MetricTangentCoframe g x)
    (B : ∀ x : M, TangentSpace I x →L[ℝ] (F →L[ℝ] F))
    (a : M) {z : E} (hz : z ∈ (extChartAt I a).target) {s : M → F}
    (hs : MDifferentiableAt I 𝓘(ℝ, F) s ((extChartAt I a).symm z)) (u : E) :
    connectionFormCovDeriv (inverseChartPullback B a)
      (s ∘ (extChartAt I a).symm) (metricChartFrame g q a z u) z =
      mvfderiv I s ((extChartAt I a).symm z)
          (((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm u) +
        B ((extChartAt I a).symm z)
          (((q ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm u)
          (s ((extChartAt I a).symm z)) := by
  rw [connectionFormCovDeriv, fderiv_inverseChart_metricFrame g q a hz hs,
    inverseChartPullback_metricFrame g q B a hz]
  rfl

end Transport

section ChiralTransport
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- Actual full-spinor connection coefficient pulled back to the base chart. -/
def matrixConnectionPullback (i : ι) (a : M) : E4 → E4 →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber :=
  inverseChartPullback (fun x => matrixActionCLM.comp (A.matrixForm i x)) a

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The pulled-back full coefficient is exactly the existing tangent-plus-
determinant spin coefficient, preserving the determinant factor one half. -/
theorem matrixConnectionPullback_eq (i : ι) (a : M) :
    matrixConnectionPullback A i a = tangentSpinConnection
      (inverseChartPullback (A.tangentForm i) a)
      (inverseChartPullback (A.determinantForm i) a) := by
  ext z X ψ
  rfl

/-- The genuine fixed-chart positive operator is the ordinary local moving-frame
Dirac operator after including the same chiral fibers into the full spinor space. -/
theorem localDiracPlus_inverseChart (i : ι) (a : M) {z : E4}
    (hz : z ∈ (extChartAt I a).target) {s : M → positiveSpinors}
    (hs : MDifferentiableAt I 𝓘(ℝ, positiveSpinors) s ((extChartAt I a).symm z)) :
    (BundleDiracComposition4.localDiracPlus A g q i s ((extChartAt I a).symm z) : SpinorFiber) =
      localFrameDirac (matrixConnectionPullback A i a)
        (chartMetricDirections4 g (q i) a)
        (fun y => (s ((extChartAt I a).symm y) : SpinorFiber)) z := by
  rw [Helpers.localDiracPlus_coe A g q i hs]
  have hsfull : MDifferentiableAt I 𝓘(ℝ, SpinorFiber)
      (fun y => (s y : SpinorFiber)) ((extChartAt I a).symm z) :=
    ((positiveSpinors.subtypeL.restrictScalars ℝ).contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt
      (by simp) |>.comp _ hs
  unfold localFrameDirac
  apply Finset.sum_congr rfl
  intro k _
  rw [show (fun y => (s ((extChartAt I a).symm y) : SpinorFiber)) =
    (fun y => (s y : SpinorFiber)) ∘ (extChartAt I a).symm from rfl]
  rw [matrixConnectionPullback, chartMetricDirections4,
    connectionFormCovDeriv_inverseChart_metricFrame g (q i) _ a hz hsfull]
  rfl

/-- The genuine fixed-chart negative operator is the ordinary local moving-frame
Dirac operator after including the same chiral fibers into the full spinor space. -/
theorem localDiracMinus_inverseChart (i : ι) (a : M) {z : E4}
    (hz : z ∈ (extChartAt I a).target) {s : M → negativeSpinors}
    (hs : MDifferentiableAt I 𝓘(ℝ, negativeSpinors) s ((extChartAt I a).symm z)) :
    (BundleDiracComposition4.localDiracMinus A g q i s ((extChartAt I a).symm z) : SpinorFiber) =
      localFrameDirac (matrixConnectionPullback A i a)
        (chartMetricDirections4 g (q i) a)
        (fun y => (s ((extChartAt I a).symm y) : SpinorFiber)) z := by
  rw [Helpers.localDiracMinus_coe A g q i hs]
  have hsfull : MDifferentiableAt I 𝓘(ℝ, SpinorFiber)
      (fun y => (s y : SpinorFiber)) ((extChartAt I a).symm z) :=
    ((negativeSpinors.subtypeL.restrictScalars ℝ).contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt
      (by simp) |>.comp _ hs
  unfold localFrameDirac
  apply Finset.sum_congr rfl
  intro k _
  rw [show (fun y => (s ((extChartAt I a).symm y) : SpinorFiber)) =
    (fun y => (s y : SpinorFiber)) ∘ (extChartAt I a).symm from rfl]
  rw [matrixConnectionPullback, chartMetricDirections4,
    connectionFormCovDeriv_inverseChart_metricFrame g (q i) _ a hz hsfull]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of the actual global positive chiral Dirac operator agree
with the ordinary-chart full-spinor operator, on the same local domain. -/
theorem bundleDiracPlus_inverseChart
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ (extChartAt I a).target)
    (hx : (extChartAt I a).symm z ∈ C.baseSet i) :
    ((C.negativeCore.localTriv i
      ⟨(extChartAt I a).symm z, bundleDiracPlus A g q s ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
      localFrameDirac (matrixConnectionPullback A i a) (chartMetricDirections4 g (q i) a)
        (fun y => (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s ((extChartAt I a).symm y) : SpinorFiber)) z := by
  have hscoord := mdifferentiableAt_coreChartCoordinates (F := positiveSpinors) C.positiveRealCore s.mdifferentiableAt i hx
  calc
    _ = (BundleDiracComposition4.localDiracPlus A g q i
        (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s) ((extChartAt I a).symm z) : SpinorFiber) :=
      congrArg (fun v : negativeSpinors => (v : SpinorFiber))
        (bundleDiracPlus_localFormula A g q hmatch s.mdifferentiableAt i hx)
    _ = _ := localDiracPlus_inverseChart A g q i a hz hscoord

set_option backward.isDefEq.respectTransparency false in
/-- The first-order ordinary-chart comparison holds on a neighborhood, so
it is available for the outer derivative of a Dirac composition. -/
theorem bundleDiracPlus_eventually_inverseChart
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    (fun y => (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i
      (bundleDiracPlus A g q s) ((extChartAt I a).symm y) : SpinorFiber)) =ᶠ[𝓝 z]
      localFrameDirac (matrixConnectionPullback A i a) (chartMetricDirections4 g (q i) a)
        (fun y => (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s ((extChartAt I a).symm y) : SpinorFiber)) := by
  filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hz] with y hy
  exact bundleDiracPlus_inverseChart A g q hmatch s i a hy.1 hy.2

set_option backward.isDefEq.respectTransparency false in
/-- Coordinates of the actual global negative chiral Dirac operator agree
with the ordinary-chart full-spinor operator, on the same local domain. -/
theorem bundleDiracMinus_inverseChart
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ (extChartAt I a).target)
    (hx : (extChartAt I a).symm z ∈ C.baseSet i) :
    ((C.positiveCore.localTriv i
      ⟨(extChartAt I a).symm z, bundleDiracMinus A g q s ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
      localFrameDirac (matrixConnectionPullback A i a) (chartMetricDirections4 g (q i) a)
        (fun y => (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s ((extChartAt I a).symm y) : SpinorFiber)) z := by
  have hscoord := mdifferentiableAt_coreChartCoordinates (F := negativeSpinors) C.negativeRealCore s.mdifferentiableAt i hx
  calc
    _ = (BundleDiracComposition4.localDiracMinus A g q i
        (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s) ((extChartAt I a).symm z) : SpinorFiber) :=
      congrArg (fun v : positiveSpinors => (v : SpinorFiber))
        (bundleDiracMinus_localFormula A g q hmatch s.mdifferentiableAt i hx)
    _ = _ := localDiracMinus_inverseChart A g q i a hz hscoord

set_option backward.isDefEq.respectTransparency false in
/-- The first-order ordinary-chart comparison holds on a neighborhood, so
it is available for the outer derivative of a Dirac composition. -/
theorem bundleDiracMinus_eventually_inverseChart
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    (fun y => (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i
      (bundleDiracMinus A g q s) ((extChartAt I a).symm y) : SpinorFiber)) =ᶠ[𝓝 z]
      localFrameDirac (matrixConnectionPullback A i a) (chartMetricDirections4 g (q i) a)
        (fun y => (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s ((extChartAt I a).symm y) : SpinorFiber)) := by
  filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hz] with y hy
  exact bundleDiracMinus_inverseChart A g q hmatch s i a hy.1 hy.2

set_option backward.isDefEq.respectTransparency false in
/-- The actual global Minus-Plus composition becomes the genuine iterated
ordinary-chart operator. Inner-output smoothness is derived by the existing
smooth chiral Dirac map, and neighborhood equality handles the outer derivative. -/
theorem bundleDiracMinusPlus_inverseChart
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    ((C.positiveCore.localTriv i ⟨(extChartAt I a).symm z,
      bundleDiracMinus A g q (bundleDiracPlus A g q s) ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
      localFrameDirac (matrixConnectionPullback A i a) (chartMetricDirections4 g (q i) a)
        (localFrameDirac (matrixConnectionPullback A i a) (chartMetricDirections4 g (q i) a)
          (fun y => (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s
            ((extChartAt I a).symm y) : SpinorFiber))) z := by
  let t := smoothBundleDiracPlus A g q hmatch R s
  have hout := bundleDiracMinus_inverseChart A g q hmatch t i a hz.1 hz.2
  have hin := bundleDiracPlus_eventually_inverseChart A g q hmatch s i a hz
  exact hout.trans (GermHelpers.localFrameDirac_germ_congr
    (chartMetricDirections4 g (q i) a) rfl hin)

set_option backward.isDefEq.respectTransparency false in
/-- The actual global Plus-Minus composition becomes the genuine iterated
ordinary-chart operator. Inner-output smoothness is derived by the existing
smooth chiral Dirac map, and neighborhood equality handles the outer derivative. -/
theorem bundleDiracPlusMinus_inverseChart
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    ((C.negativeCore.localTriv i ⟨(extChartAt I a).symm z,
      bundleDiracPlus A g q (bundleDiracMinus A g q s) ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
      localFrameDirac (matrixConnectionPullback A i a) (chartMetricDirections4 g (q i) a)
        (localFrameDirac (matrixConnectionPullback A i a) (chartMetricDirections4 g (q i) a)
          (fun y => (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s
            ((extChartAt I a).symm y) : SpinorFiber))) z := by
  let t := smoothBundleDiracMinus A g q hmatch R s
  have hout := bundleDiracPlus_inverseChart A g q hmatch t i a hz.1 hz.2
  have hin := bundleDiracMinus_eventually_inverseChart A g q hmatch s i a hz
  exact hout.trans (GermHelpers.localFrameDirac_germ_congr
    (chartMetricDirections4 g (q i) a) rfl hin)

/-- Pulling back the actual Levi-Civita Cartan form gives the existing
metric chart connection, on the original inverse-chart domain. -/
theorem inverseChartPullback_leviCivitaCartanForm
    (r : ∀ y : M, MetricTangentCoframe g y) (a : M) {z : E4}
    (hz : z ∈ (extChartAt I a).target)
    (hr : ∀ u : E4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((r y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
        ((extChartAt I a).symm z)) :
    inverseChartPullback (leviCivitaCartanForm g r) a z =
      chartMetricTangentConnection4 g r a z := by
  ext X u : 2
  change leviCivitaCartanForm g r ((extChartAt I a).symm z)
    (mfderiv 𝓘(ℝ, E4) I (extChartAt I a).symm z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E4)) z).symm X)) u = _
  rw [leviCivitaCartanForm_apply g r hr]
  exact (metricParametrizedCartanFrameConnection_of_baseFrame g r hr
    ((contMDiffOn_extChartAt_symm (I := I) (n := 1) (x := a)).contMDiffAt
      ((isOpen_extChartAt_target (I := I) a).mem_nhds hz)) X u).symm

/-- The ordinary frame's tangent correction transports to the genuine
Levi-Civita derivative of the original manifold frame. -/
theorem mfderiv_inverseChart_frameTangentDerivative
    (r : ∀ y : M, MetricTangentCoframe g y) (a : M) {z : E4}
    (hz : z ∈ (extChartAt I a).target)
    (hr : ∀ u : E4, ContMDiffAt I I.tangent 1
      (fun y => (⟨y, ((r y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
        ((extChartAt I a).symm z)) (j k : Fin 4) :
    mfderiv 𝓘(ℝ, E4) I (extChartAt I a).symm z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E4)) z).symm
        (frameTangentDerivative (chartMetricTangentConnection4 g r a)
          (chartMetricDirections4 g r a) z j k)) =
      LeviCivita g
        (fun y => ((r y).toContinuousLinearEquiv g).symm (EuclideanSpace.single k 1))
        ((extChartAt I a).symm z)
        (((r ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) := by
  have heq : frameTangentDerivative (chartMetricTangentConnection4 g r a)
      (chartMetricDirections4 g r a) z j k =
      metricChartFrame g r a z
        (chartMetricTangentConnection4 g r a z
          (metricChartFrame g r a z (EuclideanSpace.single j 1)) (EuclideanSpace.single k 1)) := by
    have h := congrArg (metricChartFrame g r a z)
      ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr
        (chartMetricTangentConnection4 g r a z
          (metricChartFrame g r a z (EuclideanSpace.single j 1)) (EuclideanSpace.single k 1)))
    simpa only [map_sum, map_smul, frameTangentDerivative, chartMetricDirections4,
      realEndMatrix, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h
  rw [heq, mfderiv_inverseChart_metricChartFrame g r a hz]
  change ((r ((extChartAt I a).symm z)).toContinuousLinearEquiv g).symm
    (metricParametrizedCartanFrameConnection g (fun y => r ((extChartAt I a).symm y)) z
      (metricChartFrame g r a z (EuclideanSpace.single j 1)) (EuclideanSpace.single k 1)) = _
  rw [metricChartFrame_connection_apply g r a hz hr, ContinuousLinearEquiv.symm_apply_apply]

/-- The full-spinor fixed-manifold-chart Laplacian equals the actual ordinary
moving-frame Hessian trace. Every derivative transport is along the same
inverse chart, including its genuine Levi-Civita tangent correction. -/
theorem localConnectionLaplacian_inverseChart
    (B : ι → ∀ y : M, TangentSpace I y →L[ℝ] (SpinorFiber →L[ℝ] SpinorFiber))
    (i : ι) (a : M) {z : E4} (hz : z ∈ (extChartAt I a).target)
    {s : M → SpinorFiber}
    (hs : ContMDiffAt I 𝓘(ℝ, SpinorFiber) ∞ s ((extChartAt I a).symm z))
    (hq : ∀ u : E4, ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
        ((extChartAt I a).symm z))
    (hB : ∀ k : Fin 4, ContMDiffAt I 𝓘(ℝ, SpinorFiber →L[ℝ] SpinorFiber) ∞
      (fun y => B i y (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single k 1)))
        ((extChartAt I a).symm z)) :
    BundleConnectionLaplacian4.localConnectionLaplacian g B q i s ((extChartAt I a).symm z) =
      frameConnectionLaplacian (chartMetricTangentConnection4 g (q i) a)
        (inverseChartPullback (B i) a) (chartMetricDirections4 g (q i) a)
        (s ∘ (extChartAt I a).symm) z := by
  have hsymm := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hz))
  have hsnear : ∀ᶠ y in 𝓝 ((extChartAt I a).symm z), MDifferentiableAt I 𝓘(ℝ, SpinorFiber) s y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).mono
      (fun _ hy => hy.mdifferentiableAt (by simp))
  unfold BundleConnectionLaplacian4.localConnectionLaplacian frameConnectionLaplacian
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  let Y := fun y => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single k 1)
  let ds := BundleConnectionLaplacian4.localCovariantDerivative B i s Y
  have hds : MDifferentiableAt I 𝓘(ℝ, SpinorFiber) ds ((extChartAt I a).symm z) :=
    ((contMDiffAt_mvfderiv_vector_apply hs (hq (EuclideanSpace.single k 1))).add
      ((hB k).clm_apply hs)).mdifferentiableAt (by simp)
  have heq : frameDerivative (inverseChartPullback (B i) a)
      (chartMetricDirections4 g (q i) a) (s ∘ (extChartAt I a).symm) k =ᶠ[𝓝 z]
        ds ∘ (extChartAt I a).symm := by
    filter_upwards [(isOpen_extChartAt_target (I := I) a).mem_nhds hz,
      hsymm.continuousAt.preimage_mem_nhds hsnear] with w hw hsww
    exact connectionFormCovDeriv_inverseChart_metricFrame g (q i) (B i) a hw hsww
      (EuclideanSpace.single k 1)
  have hfirst : frameDerivative (inverseChartPullback (B i) a) (chartMetricDirections4 g (q i) a)
      (frameDerivative (inverseChartPullback (B i) a) (chartMetricDirections4 g (q i) a)
        (s ∘ (extChartAt I a).symm) k) k z =
      BundleConnectionLaplacian4.localCovariantDerivative B i ds Y ((extChartAt I a).symm z) := by
    change connectionFormCovDeriv (inverseChartPullback (B i) a)
      (frameDerivative (inverseChartPullback (B i) a) (chartMetricDirections4 g (q i) a)
        (s ∘ (extChartAt I a).symm) k) (chartMetricDirections4 g (q i) a z k) z = _
    rw [connectionFormCovDeriv, heq.fderiv_eq, heq.self_of_nhds]
    exact connectionFormCovDeriv_inverseChart_metricFrame g (q i) (B i) a hz hds
      (EuclideanSpace.single k 1)
  have hsecond : connectionFormCovDeriv (inverseChartPullback (B i) a)
      (s ∘ (extChartAt I a).symm)
      (frameTangentDerivative (chartMetricTangentConnection4 g (q i) a)
        (chartMetricDirections4 g (q i) a) z k k) z =
      mvfderiv I s ((extChartAt I a).symm z) (LeviCivita g Y ((extChartAt I a).symm z) (Y ((extChartAt I a).symm z))) +
        B i ((extChartAt I a).symm z) (LeviCivita g Y ((extChartAt I a).symm z) (Y ((extChartAt I a).symm z)))
          (s ((extChartAt I a).symm z)) := by
    rw [connectionFormCovDeriv, fderiv_inverseChart_apply a hz (hs.mdifferentiableAt (by simp))]
    simp only [inverseChartPullback, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [mfderiv_inverseChart_frameTangentDerivative g (q i) a hz
      (fun u => (hq u).of_le (by simp))]
    rfl
  rw [frameHessian, hfirst, hsecond]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original positive connection Laplacian becomes the ordinary full-spinor
moving-frame Laplacian, after the actual chiral inclusion. -/
theorem positiveConnectionLaplacian_inverseChart [T2Space M]
    (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i))
    (hqr : ∀ u : E4, ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
        ((extChartAt I a).symm z)) :
    ((C.positiveCore.localTriv i ⟨(extChartAt I a).symm z,
      BundleConnectionLaplacian4.positiveConnectionLaplacian A g s ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
      frameConnectionLaplacian (chartMetricTangentConnection4 g (q i) a)
        (matrixConnectionPullback A i a) (chartMetricDirections4 g (q i) a)
        (fun y => (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s
          ((extChartAt I a).symm y) : SpinorFiber)) z := by
  let : MemTrivializationAtlas (C.positiveRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hscoord : ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞
      (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s) ((extChartAt I a).symm z) :=
    ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hz.2).mp s.contMDiff.contMDiffAt
  have hsfull : ContMDiffAt I 𝓘(ℝ, SpinorFiber) ∞
      (fun y => (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s y : SpinorFiber))
        ((extChartAt I a).symm z) :=
    ((positiveSpinors.subtypeL.restrictScalars ℝ).contDiff (n := ∞)).contMDiff.contMDiffAt.comp _ hscoord
  have hB : ∀ k : Fin 4, ContMDiffAt I 𝓘(ℝ, SpinorFiber →L[ℝ] SpinorFiber) ∞
      (fun y => matrixActionCLM (A.matrixForm i y
        (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single k 1))))
        ((extChartAt I a).symm z) := by
    intro k
    exact (matrixActionCLM.contDiff (n := ∞)).contMDiff.contMDiffAt.comp _
      ((R.matrixForm_smooth i k).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hz.2))
  calc
    _ = (BundleConnectionLaplacian4.localConnectionLaplacian (F := positiveSpinors)
        g A.positiveForm q i (coreChartCoordinates C.positiveRealCore i s)
        ((extChartAt I a).symm z) : SpinorFiber) :=
      congrArg (fun v : positiveSpinors => (v : SpinorFiber))
        (BundleConnectionLaplacian4.positiveConnectionLaplacian_localFormula A g q R s i hz.2)
    _ = _ := (Helpers.localConnectionLaplacian_positive_coe A g q R i hscoord hz.2).trans
      (localConnectionLaplacian_inverseChart g q
        (fun i y => matrixActionCLM.comp (A.matrixForm i y)) i a hz.1 hsfull hqr hB)

set_option backward.isDefEq.respectTransparency false in
/-- The original negative connection Laplacian becomes the ordinary full-spinor
moving-frame Laplacian, after the actual chiral inclusion. -/
theorem negativeConnectionLaplacian_inverseChart [T2Space M]
    (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i))
    (hqr : ∀ u : E4, ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
        ((extChartAt I a).symm z)) :
    ((C.negativeCore.localTriv i ⟨(extChartAt I a).symm z,
      BundleConnectionLaplacian4.negativeConnectionLaplacian A g s ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
      frameConnectionLaplacian (chartMetricTangentConnection4 g (q i) a)
        (matrixConnectionPullback A i a) (chartMetricDirections4 g (q i) a)
        (fun y => (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s
          ((extChartAt I a).symm y) : SpinorFiber)) z := by
  let : MemTrivializationAtlas (C.negativeRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hscoord : ContMDiffAt I 𝓘(ℝ, negativeSpinors) ∞
      (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s) ((extChartAt I a).symm z) :=
    ((C.negativeRealCore.localTriv i).contMDiffAt_section_iff hz.2).mp s.contMDiff.contMDiffAt
  have hsfull : ContMDiffAt I 𝓘(ℝ, SpinorFiber) ∞
      (fun y => (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s y : SpinorFiber))
        ((extChartAt I a).symm z) :=
    ((negativeSpinors.subtypeL.restrictScalars ℝ).contDiff (n := ∞)).contMDiff.contMDiffAt.comp _ hscoord
  have hB : ∀ k : Fin 4, ContMDiffAt I 𝓘(ℝ, SpinorFiber →L[ℝ] SpinorFiber) ∞
      (fun y => matrixActionCLM (A.matrixForm i y
        (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single k 1))))
        ((extChartAt I a).symm z) := by
    intro k
    exact (matrixActionCLM.contDiff (n := ∞)).contMDiff.contMDiffAt.comp _
      ((R.matrixForm_smooth i k).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hz.2))
  calc
    _ = (BundleConnectionLaplacian4.localConnectionLaplacian (F := negativeSpinors)
        g A.negativeForm q i (coreChartCoordinates C.negativeRealCore i s)
        ((extChartAt I a).symm z) : SpinorFiber) :=
      congrArg (fun v : negativeSpinors => (v : SpinorFiber))
        (BundleConnectionLaplacian4.negativeConnectionLaplacian_localFormula A g q R s i hz.2)
    _ = _ := (Helpers.localConnectionLaplacian_negative_coe A g q R i hscoord hz.2).trans
      (localConnectionLaplacian_inverseChart g q
        (fun i y => matrixActionCLM.comp (A.matrixForm i y)) i a hz.1 hsfull hqr hB)

end ChiralTransport

section GeometricTransport
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The pulled-back constructed spin connection is the precise actual
metric-chart spin connection, with the same determinant one-form. -/
theorem matrixConnectionPullback_geometric_eq (i : ι) (a : M) {z : E4}
    (hz : z ∈ (extChartAt I a).target) (hx : (extChartAt I a).symm z ∈ C.baseSet i) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    matrixConnectionPullback A i a z =
      chartMetricSpinConnection4 g (q i) a
        (inverseChartPullback (A.determinantForm i) a) z := by
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  have hT : inverseChartPullback (A.tangentForm i) a z =
      chartMetricTangentConnection4 g (q i) a z :=
    inverseChartPullback_leviCivitaCartanForm g (q i) a hz
      (fun u => ((hq i u).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).of_le (by simp))
  change matrixConnectionPullback A i a z = _
  rw [matrixConnectionPullback_eq]
  change tangentSpinConnection (inverseChartPullback (A.tangentForm i) a)
      (inverseChartPullback (A.determinantForm i) a) z = _
  unfold chartMetricSpinConnection4 tangentSpinConnection spinConnection spinCoefficientForm rotationConnection
  rw [hT]

set_option backward.isDefEq.respectTransparency false in
/-- The genuine constructed global Minus-Plus composition is the existing
metric-chart Dirac square on the included original chiral coordinates. -/
theorem geometricDiracMinusPlus_inverseChart
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let α := inverseChartPullback (A.determinantForm i) a
    ((C.positiveCore.localTriv i ⟨(extChartAt I a).symm z,
      bundleDiracMinus A g q (bundleDiracPlus A g q s) ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
      chartMetricDirac4 g (q i) a α
        (chartMetricDirac4 g (q i) a α
          (fun y => (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s
            ((extChartAt I a).symm y) : SpinorFiber))) z := by
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  have hB : matrixConnectionPullback A i a =ᶠ[𝓝 z]
      chartMetricSpinConnection4 g (q i) a (inverseChartPullback (A.determinantForm i) a) := by
    filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hz] with y hy
    exact matrixConnectionPullback_geometric_eq g q hmatch hq i a hy.1 hy.2
  exact (bundleDiracMinusPlus_inverseChart A g q hmatch
    (BundleDiracComposition4.geometricForms_regularity g q hmatch hq) s i a hz).trans
      (GermHelpers.localFrameDirac_sq_germ_congr _ _ hB)

set_option backward.isDefEq.respectTransparency false in
/-- The genuine constructed global Plus-Minus composition is the existing
metric-chart Dirac square on the included original chiral coordinates. -/
theorem geometricDiracPlusMinus_inverseChart
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let α := inverseChartPullback (A.determinantForm i) a
    ((C.negativeCore.localTriv i ⟨(extChartAt I a).symm z,
      bundleDiracPlus A g q (bundleDiracMinus A g q s) ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
      chartMetricDirac4 g (q i) a α
        (chartMetricDirac4 g (q i) a α
          (fun y => (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s
            ((extChartAt I a).symm y) : SpinorFiber))) z := by
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  have hB : matrixConnectionPullback A i a =ᶠ[𝓝 z]
      chartMetricSpinConnection4 g (q i) a (inverseChartPullback (A.determinantForm i) a) := by
    filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hz] with y hy
    exact matrixConnectionPullback_geometric_eq g q hmatch hq i a hy.1 hy.2
  exact (bundleDiracPlusMinus_inverseChart A g q hmatch
    (BundleDiracComposition4.geometricForms_regularity g q hmatch hq) s i a hz).trans
      (GermHelpers.localFrameDirac_sq_germ_congr _ _ hB)

set_option backward.isDefEq.respectTransparency false in
/-- The genuine constructed positive connection Laplacian is the existing
metric-chart spin Laplacian on the same included original chiral coordinates. -/
theorem geometricPositiveLaplacian_inverseChart
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let α := inverseChartPullback (A.determinantForm i) a
    ((C.positiveCore.localTriv i ⟨(extChartAt I a).symm z,
      BundleConnectionLaplacian4.positiveConnectionLaplacian A g s ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
      chartMetricSpinLaplacian4 g (q i) a α
        (fun y => (coreChartCoordinates (F := positiveSpinors) C.positiveRealCore i s
          ((extChartAt I a).symm y) : SpinorFiber)) z := by
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  have hB : matrixConnectionPullback A i a =ᶠ[𝓝 z]
      chartMetricSpinConnection4 g (q i) a (inverseChartPullback (A.determinantForm i) a) := by
    filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hz] with y hy
    exact matrixConnectionPullback_geometric_eq g q hmatch hq i a hy.1 hy.2
  exact (positiveConnectionLaplacian_inverseChart A g q
    (BundleDiracComposition4.geometricForms_regularity g q hmatch hq) s i a hz
    (fun u => (hq i u).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hz.2))).trans
      (GermHelpers.frameConnectionLaplacian_coefficient_germ_congr _ _ _ hB)

set_option backward.isDefEq.respectTransparency false in
/-- The genuine constructed negative connection Laplacian is the existing
metric-chart spin Laplacian on the same included original chiral coordinates. -/
theorem geometricNegativeLaplacian_inverseChart
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber)
    (i : ι) (a : M) {z : E4} (hz : z ∈ metricChartFrameDomain (I := I) a (C.baseSet i)) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    let α := inverseChartPullback (A.determinantForm i) a
    ((C.negativeCore.localTriv i ⟨(extChartAt I a).symm z,
      BundleConnectionLaplacian4.negativeConnectionLaplacian A g s ((extChartAt I a).symm z)⟩).2 : SpinorFiber) =
      chartMetricSpinLaplacian4 g (q i) a α
        (fun y => (coreChartCoordinates (F := negativeSpinors) C.negativeRealCore i s
          ((extChartAt I a).symm y) : SpinorFiber)) z := by
  let A := BundleDiracComposition4.geometricForms g q hmatch hq
  have hB : matrixConnectionPullback A i a =ᶠ[𝓝 z]
      chartMetricSpinConnection4 g (q i) a (inverseChartPullback (A.determinantForm i) a) := by
    filter_upwards [(isOpen_metricChartFrameDomain (I := I) a (C.isOpen_baseSet i)).mem_nhds hz] with y hy
    exact matrixConnectionPullback_geometric_eq g q hmatch hq i a hy.1 hy.2
  exact (negativeConnectionLaplacian_inverseChart A g q
    (BundleDiracComposition4.geometricForms_regularity g q hmatch hq) s i a hz
    (fun u => (hq i u).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hz.2))).trans
      (GermHelpers.frameConnectionLaplacian_coefficient_germ_congr _ _ _ hB)

end GeometricTransport
end
end IndexTheory.Index.Spin4.BundleSquareTransport4
