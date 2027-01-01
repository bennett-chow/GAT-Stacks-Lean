import IndexTheory.Index.SpinCDeterminantCurvatureDescent4
import IndexTheory.Index.SpinCBundleCliffordCompatibility4
import IndexTheory.Index.TwoFormCoordinates4

/-!
# Intrinsic complex two-form action and reference Weitzenbock identities

Actual SpinC covariance descends the increasing-pair Clifford action to the
original chiral bundles. Varying actual complex tangent two-forms act smoothly
on original smooth sections. Specialization to the intrinsic curvature of the
constructed determinant connection gives both reference Weitzenbock identities
on the original dependent fibers, with scalar factor 1/4 and determinant
factor 1/2. Intrinsic perturbed-curvature packaging and elliptic estimates are
separate; no index theorem is asserted.
-/

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Bundle DifferentialGeometry Filter Set
open scoped Manifold ContDiff Matrix Topology
namespace IndexTheory.Index.Spin4.IntrinsicCurvatureAction4
open TwoFormRepresentation4
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Increasing-pair coefficients of an actual complex-valued real two-form. -/
def complexFormCoordinates (α : V [⋀^Fin 2]→L[ℝ] ℂ) (e : Fin 4 → V) : Fin 6 → ℂ :=
  fun p => α ![e (pairFirst p), e (pairSecond p)]

/-- Actual frame change for complex two-forms follows componentwise from
our existing real-form producer, with the same exterior-square convention. -/
theorem complexFormCoordinates_changeFrame (α : V [⋀^Fin 2]→L[ℝ] ℂ)
    (e : Fin 4 → V) (g : Matrix (Fin 4) (Fin 4) ℝ) :
    complexFormCoordinates α (TwoFormCoordinates4.changeFrame e g) =
      ((exteriorSquare g)ᵀ.map Complex.ofRealHom).mulVec (complexFormCoordinates α e) := by
  funext p
  apply Complex.ext
  · have h := congrFun (TwoFormCoordinates4.coordinates_changeFrame
      (Complex.reCLM.compContinuousAlternatingMap α) e g) p
    simpa [complexFormCoordinates, TwoFormWedge4.coordinates, Matrix.mulVec, dotProduct]
      using h
  · have h := congrFun (TwoFormCoordinates4.coordinates_changeFrame
      (Complex.imCLM.compContinuousAlternatingMap α) e g) p
    simpa [complexFormCoordinates, TwoFormWedge4.coordinates, Matrix.mulVec, dotProduct]
      using h

local notation "E4" => EuclideanSpace ℝ (Fin 4)

theorem tangentMatrix_inverse (g : CliffordSpinC4) :
    realEndMatrix (spinCTangentCLM g⁻¹) = (realEndMatrix (spinCTangentCLM g))ᵀ := by
  ext i j
  have h := (spinCTangentIsometry g).inner_map_map
    ((spinCTangentIsometry g).symm (EuclideanSpace.single j 1))
    (EuclideanSpace.single i 1)
  change (spinCTangentIsometry g⁻¹ (EuclideanSpace.single j 1)) i =
    (spinCTangentIsometry g (EuclideanSpace.single i 1)) j
  rw [map_inv]
  change ((spinCTangentIsometry g).symm (EuclideanSpace.single j 1)) i = _
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h.symm

section Coframe
variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

theorem coframe_inverse_changeFrame (q r : T ≃ₗᵢ[ℝ] E4) (g : CliffordSpinC4)
    (hg : spinCTangentIsometry g = q.symm.trans r) :
    (fun i => r.symm (EuclideanSpace.single i 1)) =
      TwoFormCoordinates4.changeFrame (fun i => q.symm (EuclideanSpace.single i 1))
        (realEndMatrix (spinCTangentCLM g⁻¹)) := by
  funext i
  apply q.injective
  simp only [TwoFormCoordinates4.changeFrame, map_sum, map_smul,
    LinearIsometryEquiv.apply_symm_apply]
  have h (v : E4) : spinCTangentIsometry g⁻¹ v = q (r.symm v) := by
    rw [map_inv, hg]
    rfl
  rw [← h]
  change _ = ∑ j : Fin 4, (spinCTangentIsometry g⁻¹ (EuclideanSpace.single i 1)) j •
    EuclideanSpace.single j 1
  ext k
  simp [Pi.single_apply]

theorem complexFormCoordinates_coframe (α : T [⋀^Fin 2]→L[ℝ] ℂ)
    (q r : T ≃ₗᵢ[ℝ] E4) (g : CliffordSpinC4)
    (hg : spinCTangentIsometry g = q.symm.trans r) :
    complexFormCoordinates α (fun i => r.symm (EuclideanSpace.single i 1)) =
      spinCTwoFormAction g
        (complexFormCoordinates α (fun i => q.symm (EuclideanSpace.single i 1))) := by
  rw [coframe_inverse_changeFrame q r g hg, complexFormCoordinates_changeFrame,
    tangentMatrix_inverse, exteriorSquare_transpose, Matrix.transpose_transpose]
  rfl

end Coframe

/-- Clifford action of an actual two-form preserves the actual chirality. -/
theorem fiberTwoForm_chirality (F : Fin 6 → ℂ) (ψ : SpinorFiber) :
    fiberChirality ((twoFormClifford F).toEuclideanLin ψ) =
      (twoFormClifford F).toEuclideanLin (fiberChirality ψ) := by
  have h := congrArg (fun A : SpinMatrix => A.toEuclideanLin ψ)
    (chirality_commutes_twoFormClifford F)
  simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, fiberChirality] using h

private theorem fiberTwoForm_mem_positive (F : Fin 6 → ℂ)
    {ψ : SpinorFiber} (hψ : ψ ∈ positiveSpinors) :
    (twoFormClifford F).toEuclideanLin ψ ∈ positiveSpinors := by
  have h := Module.End.mem_eigenspace_iff.mp hψ
  simp only [one_smul] at h
  rw [positiveSpinors, Module.End.mem_eigenspace_iff, one_smul, fiberTwoForm_chirality, h]

private theorem fiberTwoForm_mem_negative (F : Fin 6 → ℂ)
    {ψ : SpinorFiber} (hψ : ψ ∈ negativeSpinors) :
    (twoFormClifford F).toEuclideanLin ψ ∈ negativeSpinors := by
  have h := Module.End.mem_eigenspace_iff.mp hψ
  simp only [neg_one_smul] at h
  rw [negativeSpinors, Module.End.mem_eigenspace_iff, neg_one_smul,
    fiberTwoForm_chirality, h, map_neg]

def positiveTwoFormAction (F : Fin 6 → ℂ) : positiveSpinors →ₗ[ℂ] positiveSpinors where
  toFun ψ := ⟨(twoFormClifford F).toEuclideanLin ψ, fiberTwoForm_mem_positive F ψ.property⟩
  map_add' ψ φ := Subtype.ext ((twoFormClifford F).toEuclideanLin.map_add ψ φ)
  map_smul' z ψ := Subtype.ext ((twoFormClifford F).toEuclideanLin.map_smul z ψ)

def negativeTwoFormAction (F : Fin 6 → ℂ) : negativeSpinors →ₗ[ℂ] negativeSpinors where
  toFun ψ := ⟨(twoFormClifford F).toEuclideanLin ψ, fiberTwoForm_mem_negative F ψ.property⟩
  map_add' ψ φ := Subtype.ext ((twoFormClifford F).toEuclideanLin.map_add ψ φ)
  map_smul' z ψ := Subtype.ext ((twoFormClifford F).toEuclideanLin.map_smul z ψ)

theorem fiberTwoForm_covariance (g : CliffordSpinC4) (F : Fin 6 → ℂ) (ψ : SpinorFiber) :
    spinCFiberRepresentation g ((twoFormClifford F).toEuclideanLin ψ) =
      (twoFormClifford (spinCTwoFormAction g F)).toEuclideanLin (spinCFiberRepresentation g ψ) := by
  have h := congrArg (fun A : SpinMatrix => A.toEuclideanLin ψ)
    (spinC_twoFormClifford_covariance g F)
  simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    spinCFiberRepresentation_apply] using h

theorem positiveTwoFormAction_covariance (g : CliffordSpinC4) (F : Fin 6 → ℂ)
    (ψ : positiveSpinors) :
    spinCPositiveEquiv g (positiveTwoFormAction F ψ) =
      positiveTwoFormAction (spinCTwoFormAction g F) (spinCPositiveEquiv g ψ) :=
  Subtype.ext (fiberTwoForm_covariance g F ψ)

theorem negativeTwoFormAction_covariance (g : CliffordSpinC4) (F : Fin 6 → ℂ)
    (ψ : negativeSpinors) :
    spinCNegativeEquiv g (negativeTwoFormAction F ψ) =
      negativeTwoFormAction (spinCTwoFormAction g F) (spinCNegativeEquiv g ψ) :=
  Subtype.ext (fiberTwoForm_covariance g F ψ)

section BundleAction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  (q : ι → ∀ x : M, T x ≃ₗᵢ[ℝ] E4)
  (hq : C.MatchesCoframes q)

include hq in
theorem positiveTwoFormAction_overlap (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    (α : T x [⋀^Fin 2]→L[ℝ] ℂ) (ψ : positiveSpinors) :
    C.positiveCore.coordChange i j x
      (positiveTwoFormAction (complexFormCoordinates α
        (fun a => (q i x).symm (EuclideanSpace.single a 1))) ψ) =
      positiveTwoFormAction (complexFormCoordinates α
        (fun a => (q j x).symm (EuclideanSpace.single a 1)))
        (C.positiveCore.coordChange i j x ψ) := by
  change spinCPositiveEquiv (C.transition i j x) _ = _
  rw [positiveTwoFormAction_covariance,
    ← complexFormCoordinates_coframe α (q i x) (q j x) (C.transition i j x) (hq i j x hx)]
  rfl

include hq in
theorem negativeTwoFormAction_overlap (i j : ι) (x : M)
    (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    (α : T x [⋀^Fin 2]→L[ℝ] ℂ) (ψ : negativeSpinors) :
    C.negativeCore.coordChange i j x
      (negativeTwoFormAction (complexFormCoordinates α
        (fun a => (q i x).symm (EuclideanSpace.single a 1))) ψ) =
      negativeTwoFormAction (complexFormCoordinates α
        (fun a => (q j x).symm (EuclideanSpace.single a 1)))
        (C.negativeCore.coordChange i j x ψ) := by
  change spinCNegativeEquiv (C.transition i j x) _ = _
  rw [negativeTwoFormAction_covariance,
    ← complexFormCoordinates_coframe α (q i x) (q j x) (C.transition i j x) (hq i j x hx)]
  rfl

def bundleTwoFormPlus (x : M) (α : T x [⋀^Fin 2]→L[ℝ] ℂ) :
    C.positiveCore.Fiber x →ₗ[ℂ] C.positiveCore.Fiber x :=
  positiveTwoFormAction (complexFormCoordinates α
    (fun a => (q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))

def bundleTwoFormMinus (x : M) (α : T x [⋀^Fin 2]→L[ℝ] ℂ) :
    C.negativeCore.Fiber x →ₗ[ℂ] C.negativeCore.Fiber x :=
  negativeTwoFormAction (complexFormCoordinates α
    (fun a => (q (C.indexAt x) x).symm (EuclideanSpace.single a 1)))

include hq in
theorem bundleTwoFormPlus_localTriv (i : ι) (x : M) (hx : x ∈ C.baseSet i)
    (α : T x [⋀^Fin 2]→L[ℝ] ℂ) (ψ : C.positiveCore.Fiber x) :
    (C.positiveCore.localTriv i ⟨x, bundleTwoFormPlus C q x α ψ⟩).2 =
      positiveTwoFormAction (complexFormCoordinates α
        (fun a => (q i x).symm (EuclideanSpace.single a 1)))
        (C.positiveCore.localTriv i ⟨x, ψ⟩).2 :=
  positiveTwoFormAction_overlap C q hq (C.indexAt x) i x ⟨C.mem_baseSet_at x,hx⟩ α ψ

include hq in
theorem bundleTwoFormMinus_localTriv (i : ι) (x : M) (hx : x ∈ C.baseSet i)
    (α : T x [⋀^Fin 2]→L[ℝ] ℂ) (ψ : C.negativeCore.Fiber x) :
    (C.negativeCore.localTriv i ⟨x, bundleTwoFormMinus C q x α ψ⟩).2 =
      negativeTwoFormAction (complexFormCoordinates α
        (fun a => (q i x).symm (EuclideanSpace.single a 1)))
        (C.negativeCore.localTriv i ⟨x, ψ⟩).2 :=
  negativeTwoFormAction_overlap C q hq (C.indexAt x) i x ⟨C.mem_baseSet_at x,hx⟩ α ψ

end BundleAction

/-- The actual positive two-form action is continuous and real-linear in
its complex coefficients, so its evaluation varies smoothly. -/
def positiveTwoFormActionCLM : (Fin 6 → ℂ) →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F => (positiveTwoFormAction F).toContinuousLinearMap.restrictScalars ℝ
      map_add' := by
        intro F G
        apply ContinuousLinearMap.ext
        intro ψ
        apply Subtype.ext
        change matrixAction (twoFormClifford (F + G)) ψ =
          matrixAction (twoFormClifford F) ψ + matrixAction (twoFormClifford G) ψ
        simp [twoFormClifford, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r F
        apply ContinuousLinearMap.ext
        intro ψ
        apply Subtype.ext
        change matrixAction (twoFormClifford (r • F)) ψ =
          r • matrixAction (twoFormClifford F) ψ
        have h : twoFormClifford (r • F) = r • twoFormClifford F := by
          simp only [twoFormClifford, Pi.smul_apply, Finset.smul_sum, smul_assoc]
        rw [h, matrixAction_smul]
        rfl }

def negativeTwoFormActionCLM : (Fin 6 → ℂ) →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F => (negativeTwoFormAction F).toContinuousLinearMap.restrictScalars ℝ
      map_add' := by
        intro F G
        apply ContinuousLinearMap.ext
        intro ψ
        apply Subtype.ext
        change matrixAction (twoFormClifford (F + G)) ψ =
          matrixAction (twoFormClifford F) ψ + matrixAction (twoFormClifford G) ψ
        simp [twoFormClifford, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r F
        apply ContinuousLinearMap.ext
        intro ψ
        apply Subtype.ext
        change matrixAction (twoFormClifford (r • F)) ψ =
          r • matrixAction (twoFormClifford F) ψ
        have h : twoFormClifford (r • F) = r • twoFormClifford F := by
          simp only [twoFormClifford, Pi.smul_apply, Finset.smul_sum, smul_assoc]
        rw [h, matrixAction_smul]
        rfl }

section SmoothEvaluation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Evaluation of a genuinely varying complex two-form on two varying vectors. -/
theorem contMDiffAt_twoForm_apply
    {α : M → V [⋀^Fin 2]→L[ℝ] ℂ} {X Y : M → V} {x : M}
    (hα : ContMDiffAt I 𝓘(ℝ, V [⋀^Fin 2]→L[ℝ] ℂ) ∞ α x)
    (hX : ContMDiffAt I 𝓘(ℝ, V) ∞ X x)
    (hY : ContMDiffAt I 𝓘(ℝ, V) ∞ Y x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => α y ![X y, Y y]) x := by
  let L := (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ :
    (V [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ℂ)
  let K := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => V) ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  let J := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => V) ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have hL := (L.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x hα
  have hK := ((K.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x hL).clm_apply hX
  have hJ := ((J.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x hK).clm_apply hY
  exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ℂ ![]).contDiff
    (n := ∞)).contMDiff.contMDiffAt.comp x hJ)

variable [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on genuine smooth tangent sections uses the ordinary actual
bundle trivializations, including a complex-valued target. -/
theorem contMDiffAt_tangentTwoForm_apply
    (α : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℂ)
    (X Y : ∀ y : M, TangentSpace I y) (x : M)
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℂ)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℂ)
        (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace I)
          ℂ (Bundle.Trivial M ℂ)))) x)
    (hX : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)) x)
    (hY : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => α y ![X y, Y y]) x := by
  have hαc := (contMDiffAt_totalSpace.mp hα).2
  have hXc := (contMDiffAt_totalSpace.mp hX).2
  have hYc := (contMDiffAt_totalSpace.mp hY).2
  have hh := contMDiffAt_twoForm_apply hαc hXc hYc
  apply hh.congr_of_eventuallyEq
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  have hid : (trivializationAt ℂ (Bundle.Trivial M ℂ) x).continuousLinearMapAt ℝ y =
      ContinuousLinearMap.id ℝ ℂ := Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℂ y
  simp only [ContinuousAlternatingMap.inCoordinates, hid,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change α y ![X y, Y y] = α y _
  congr 1
  funext k
  fin_cases k
  · change X y = (trivializationAt E (TangentSpace I) x).symmL ℝ y
      (trivializationAt E (TangentSpace I) x ⟨y, X y⟩).2
    rw [← (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem (R := ℝ) hy]
    exact ((trivializationAt E (TangentSpace I) x).symmL_continuousLinearMapAt hy (X y)).symm
  · change Y y = (trivializationAt E (TangentSpace I) x).symmL ℝ y
      (trivializationAt E (TangentSpace I) x ⟨y, Y y⟩).2
    rw [← (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem (R := ℝ) hy]
    exact ((trivializationAt E (TangentSpace I) x).symmL_continuousLinearMapAt hy (Y y)).symm


end SmoothEvaluation

section Metric
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M)
  {ι : Type*} {C : SpinCCocycle4 I M ι}

/-- Intrinsic action on the original positive bundle, using the actual metric. -/
def metricTwoFormPlus (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (x : M) (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (s : C.positiveCore.Fiber x) : C.positiveCore.Fiber x :=
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  bundleTwoFormPlus C q x α s

def metricTwoFormMinus (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (x : M) (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (s : C.negativeCore.Fiber x) : C.negativeCore.Fiber x :=
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  bundleTwoFormMinus C q x α s

theorem metricTwoFormPlus_localTriv
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q) (i : ι) {x : M}
    (hx : x ∈ C.baseSet i) (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (s : C.positiveCore.Fiber x) :
    (C.positiveCore.localTriv i ⟨x, metricTwoFormPlus g q x α s⟩).2 =
      positiveTwoFormAction (complexFormCoordinates α
        (fun a => ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
        (C.positiveCore.localTriv i ⟨x, s⟩).2 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact bundleTwoFormPlus_localTriv C q hmatch i x hx α s

theorem metricTwoFormMinus_localTriv
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q) (i : ι) {x : M}
    (hx : x ∈ C.baseSet i) (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ)
    (s : C.negativeCore.Fiber x) :
    (C.negativeCore.localTriv i ⟨x, metricTwoFormMinus g q x α s⟩).2 =
      negativeTwoFormAction (complexFormCoordinates α
        (fun a => ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
        (C.negativeCore.localTriv i ⟨x, s⟩).2 := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  exact bundleTwoFormMinus_localTriv C q hmatch i x hx α s

theorem contMDiffAt_metricTwoFormCoordinates
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (α : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℂ)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i)
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E4 [⋀^Fin 2]→L[ℝ] ℂ)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (E4 [⋀^Fin 2]→L[ℝ] ℂ)
        (Bundle.continuousAlternatingMap ℝ (Fin 2) E4 (TangentSpace I)
          ℂ (Bundle.Trivial M ℂ)))) x) :
    ContMDiffAt I 𝓘(ℝ, Fin 6 → ℂ) ∞
      (fun y => complexFormCoordinates (α y)
        (fun a => ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))) x := by
  apply contMDiffAt_pi_space.mpr
  intro p
  exact contMDiffAt_tangentTwoForm_apply α _ _ x hα
    ((hq i _).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx))
    ((hq i _).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx))

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffAt_metricTwoFormPlus
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (α : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℂ)
    (s : ∀ y : M, C.positiveCore.Fiber y) (x : M)
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E4 [⋀^Fin 2]→L[ℝ] ℂ)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (E4 [⋀^Fin 2]→L[ℝ] ℂ)
        (Bundle.continuousAlternatingMap ℝ (Fin 2) E4 (TangentSpace I)
          ℂ (Bundle.Trivial M ℂ)))) x)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, metricTwoFormPlus g q y (α y) (s y)⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) x := by
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  let : MemTrivializationAtlas (C.positiveRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  apply ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hx).mpr
  have hs : ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞
      (coreChartCoordinates C.positiveRealCore i s) x :=
    ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hx).mp hs
  have hF := contMDiffAt_metricTwoFormCoordinates g q hq α i x hx hα
  have hp := ((positiveTwoFormActionCLM.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x hF).clm_apply hs
  apply hp.congr_of_eventuallyEq
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  exact metricTwoFormPlus_localTriv g q hmatch i hy (α y) (s y)

set_option backward.isDefEq.respectTransparency false in
theorem contMDiffAt_metricTwoFormMinus
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (α : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℂ)
    (s : ∀ y : M, C.negativeCore.Fiber y) (x : M)
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E4 [⋀^Fin 2]→L[ℝ] ℂ)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (E4 [⋀^Fin 2]→L[ℝ] ℂ)
        (Bundle.continuousAlternatingMap ℝ (Fin 2) E4 (TangentSpace I)
          ℂ (Bundle.Trivial M ℂ)))) x)
    (hs : ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, s y⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, metricTwoFormMinus g q y (α y) (s y)⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) x := by
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  let : MemTrivializationAtlas (C.negativeRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  apply ((C.negativeRealCore.localTriv i).contMDiffAt_section_iff hx).mpr
  have hs : ContMDiffAt I 𝓘(ℝ, negativeSpinors) ∞
      (coreChartCoordinates C.negativeRealCore i s) x :=
    ((C.negativeRealCore.localTriv i).contMDiffAt_section_iff hx).mp hs
  have hF := contMDiffAt_metricTwoFormCoordinates g q hq α i x hx hα
  have hp := ((negativeTwoFormActionCLM.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x hF).clm_apply hs
  apply hp.congr_of_eventuallyEq
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  exact metricTwoFormMinus_localTriv g q hmatch i hy (α y) (s y)

/-- Action of any genuine smooth complex two-form preserves smoothness
on the original positive spinor section carrier. -/
def smoothTwoFormPlus
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (α : ContMDiffSection I (E4 [⋀^Fin 2]→L[ℝ] ℂ) ∞
      (Bundle.continuousAlternatingMap ℝ (Fin 2) E4 (TangentSpace I)
        ℂ (Bundle.Trivial M ℂ)))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber :=
  ⟨fun y => metricTwoFormPlus g q y (α y) (s y),
    fun x => contMDiffAt_metricTwoFormPlus g q hmatch hq α s x (α.contMDiff x) (s.contMDiff x)⟩

/-- Action of any genuine smooth complex two-form preserves smoothness
on the original negative spinor section carrier. -/
def smoothTwoFormMinus
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (α : ContMDiffSection I (E4 [⋀^Fin 2]→L[ℝ] ℂ) ∞
      (Bundle.continuousAlternatingMap ℝ (Fin 2) E4 (TangentSpace I)
        ℂ (Bundle.Trivial M ℂ)))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber :=
  ⟨fun y => metricTwoFormMinus g q y (α y) (s y),
    fun x => contMDiffAt_metricTwoFormMinus g q hmatch hq α s x (α.contMDiff x) (s.contMDiff x)⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
open DeterminantCurvatureDescent4 BundleConnectionLaplacian4 DifferentialGeometry.Geometry.Curvature

/-- The curvature coordinates at the selected center are those of the actual
intrinsic two-form, with the same increasing-pair order. -/
theorem determinantCurvatureCoordinates_center
    (q : ι → ∀ y : M, MetricTangentCoframe g y) (x : M) :
    BundleWeitzenbock4.determinantCurvatureInFrame (C := C) g (q (C.indexAt x))
      (C.indexAt x) x (extChartAt I x x) =
      complexFormCoordinates (determinantCurvatureTwoForm C x)
        (fun a => ((q (C.indexAt x) x).toContinuousLinearEquiv g).symm
          (EuclideanSpace.single a 1)) := by
  funext p
  have h := determinantCurvatureInFrame_eq_intrinsic C g (q (C.indexAt x)) (C.indexAt x) x
    (center_mem_metricChartFrameDomain (I := I) x (C.mem_baseSet_at x)) p
  have hc : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  rw [hc] at h
  exact h

variable [BoundarylessManifold I M]

set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic positive Weitzenbock identity on the ORIGINAL dependent fiber.
The last term is action of the ACTUAL curvature of the constructed determinant
connection, not a supplied list of six coefficients. -/
theorem geometricDiracMinusPlus_intrinsic
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    bundleDiracMinus A g q (bundleDiracPlus A g q s) x =
      positiveConnectionLaplacian A g s x + ((metricScalarAt g x : ℂ) / 4) • s x +
        (1 / 2 : ℂ) • metricTwoFormPlus g q x (determinantCurvatureTwoForm C x) (s x) := by
  have h := BundleWeitzenbock4.geometricDiracMinusPlus_weitzenbock g q hmatch hq s x
  have ht (v : C.positiveCore.Fiber x) :
      (C.positiveCore.localTriv (C.indexAt x) ⟨x, v⟩).2 = v :=
    C.positiveCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) v
  have hs : coreChartCoordinates C.positiveRealCore (C.indexAt x) s x = s x := ht (s x)
  dsimp only at h ⊢
  simp only [ht, hs, determinantCurvatureCoordinates_center] at h
  apply Subtype.ext
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic negative Weitzenbock identity on the ORIGINAL dependent fiber.
The last term is action of the ACTUAL curvature of the constructed determinant
connection, not a supplied list of six coefficients. -/
theorem geometricDiracPlusMinus_intrinsic
    (q : ι → ∀ y : M, MetricTangentCoframe g y)
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    let A := BundleDiracComposition4.geometricForms g q hmatch hq
    bundleDiracPlus A g q (bundleDiracMinus A g q s) x =
      negativeConnectionLaplacian A g s x + ((metricScalarAt g x : ℂ) / 4) • s x +
        (1 / 2 : ℂ) • metricTwoFormMinus g q x (determinantCurvatureTwoForm C x) (s x) := by
  have h := BundleWeitzenbock4.geometricDiracPlusMinus_weitzenbock g q hmatch hq s x
  have ht (v : C.negativeCore.Fiber x) :
      (C.negativeCore.localTriv (C.indexAt x) ⟨x, v⟩).2 = v :=
    C.negativeCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) v
  have hs : coreChartCoordinates C.negativeRealCore (C.indexAt x) s x = s x := ht (s x)
  dsimp only at h ⊢
  simp only [ht, hs, determinantCurvatureCoordinates_center] at h
  apply Subtype.ext
  exact h

end Metric

end IndexTheory.Index.Spin4.IntrinsicCurvatureAction4
