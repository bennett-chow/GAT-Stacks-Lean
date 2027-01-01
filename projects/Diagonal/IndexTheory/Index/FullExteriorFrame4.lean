import IndexTheory.Index.CoulombCutoffCommutator4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.FullExteriorFrame4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent
  SmoothRealCodifferential4 SmoothDPlus4 SmoothCoulombSymbol4 CoulombPrincipalSymbol4
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open scoped Manifold ContDiff Topology BigOperators
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

/-- Full physical imaginary exterior symbol in all six unchanged coordinates. -/
theorem imaginaryWedge_norm_sq (ξ a : R4) :
    ‖imaginaryWedge ξ a‖ ^ 2 = ‖ξ‖ ^ 2 * ‖a‖ ^ 2 - (inner ℝ ξ a)^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp [PiLp.inner_apply, imaginaryWedge, TwoFormRepresentation4.wedgeCoordinates,
    TwoFormRepresentation4.pairFirst, TwoFormRepresentation4.pairSecond, Fin.sum_univ_succ]
  simp_rw [Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring

theorem imaginaryWedge_norm_le (ξ a : R4) :
    ‖imaginaryWedge ξ a‖ ≤ ‖ξ‖ * ‖a‖ := by
  have h := imaginaryWedge_norm_sq ξ a
  nlinarith [sq_nonneg (inner ℝ ξ a),norm_nonneg (imaginaryWedge ξ a),
    mul_nonneg (norm_nonneg ξ) (norm_nonneg a)]

theorem imaginaryWedge_zero (a : R4) : imaginaryWedge 0 a=0 := by
  ext p
  simp [imaginaryWedge,TwoFormRepresentation4.wedgeCoordinates]

/-- The genuine full exterior derivative with physical i exactly once. -/
def fullExterior (α : SmoothRealOneForm (I := I) (M := M)) :
    ContMDiffSection I C6 ∞ (complexCore C).Fiber :=
  fromComplexForm C g q hm hq (imaginaryExterior α)

omit [I.Boundaryless] in
theorem fullExterior_add (α β : SmoothRealOneForm (I := I) (M := M)) :
    fullExterior C g q hm hq (α+β) =
      fullExterior C g q hm hq α + fullExterior C g q hm hq β := by
  ext x
  change fiberEquiv C g q x (imaginaryExterior (α+β) x) =
    fiberEquiv C g q x (imaginaryExterior α x) + fiberEquiv C g q x (imaginaryExterior β x)
  rw [imaginaryExterior_add]
  exact map_add _ _ _

omit [I.Boundaryless] in
theorem fullExterior_smul (r : ℝ) (α : SmoothRealOneForm (I := I) (M := M)) :
    fullExterior C g q hm hq (r • α) = r • fullExterior C g q hm hq α := by
  ext x
  change fiberEquiv C g q x (imaginaryExterior (r • α) x) =
    r • fiberEquiv C g q x (imaginaryExterior α x)
  rw [imaginaryExterior_smul]
  change fiberEquiv C g q x (r • imaginaryExterior α x) = _
  rw [LinearMapClass.map_smul_of_tower]

def fullExteriorLinear : SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    ContMDiffSection I C6 ∞ (complexCore C).Fiber where
  toFun := fullExterior C g q hm hq
  map_add' := fullExterior_add C g q hm hq
  map_smul' := fullExterior_smul C g q hm hq

def fullExteriorValue (α : SmoothRealOneForm (I := I) (M := M)) (x : M) : C6 :=
  show C6 from fullExterior C g q hm hq α x

def fullExteriorValueLinear (x : M) :
    SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ] C6 where
  toFun α := fullExteriorValue C g q hm hq α x
  map_add' α β := congrArg (fun s => (show C6 from s x)) (fullExterior_add C g q hm hq α β)
  map_smul' r α := congrArg (fun s => (show C6 from s x)) (fullExterior_smul C g q hm hq r α)

theorem fullExteriorValue_scalar_product (φ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    fullExteriorValue C g q hm hq (φ • α) x =
      φ x • fullExteriorValue C g q hm hq α x +
        imaginaryWedge (covectorCoordinates g x (q (C.indexAt x) x) (cutoffDifferential φ.contMDiff x))
          (covectorCoordinates g x (q (C.indexAt x) x) (α x)) := by
  change fiberEquiv C g q x (imaginaryExterior (φ • α) x) =
    φ x • fiberEquiv C g q x (imaginaryExterior α x) + _
  rw [imaginaryExterior_scalar_product,map_add,LinearMapClass.map_smul_of_tower]
  congr 1
  exact tangentCoordinates_imaginaryWedge g x (q (C.indexAt x) x) _ _

theorem fullExteriorValue_finite_frame {J : Type*} [Fintype J]
    (φ : J → C^∞⟮I,M;ℝ⟯) (θ : J → SmoothRealOneForm (I := I) (M := M)) (x : M) :
    fullExteriorValue C g q hm hq (∑ j, φ j • θ j) x =
      ∑ j, ((φ j) x • fullExteriorValue C g q hm hq (θ j) x +
        imaginaryWedge (covectorCoordinates g x (q (C.indexAt x) x) (cutoffDifferential (φ j).contMDiff x))
          (covectorCoordinates g x (q (C.indexAt x) x) (θ j x))) := by
  change fullExteriorValueLinear C g q hm hq x (∑ j, φ j • θ j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact fullExteriorValue_scalar_product C g q hm hq (φ j) (θ j) x

theorem fullExterior_cutoff_eq_zero (ρ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M)
    (hx : x ∉ tsupport (ρ : M → ℝ)) :
    fullExteriorValue C g q hm hq (ρ • α) x=0 := by
  have hd : cutoffDifferential ρ.contMDiff x=0 := by
    change mvfderiv I (fun y => ρ y) x=0
    exact Spin4.WeakChartSummands4.mvfderiv_eq_zero_of_notMem_tsupport hx
  rw [fullExteriorValue_scalar_product,image_eq_zero_of_notMem_tsupport hx,zero_smul,
    hd,covectorCoordinates_zero,imaginaryWedge_zero,add_zero]

end IndexTheory.Index.FullExteriorFrame4
#print axioms IndexTheory.Index.FullExteriorFrame4.fullExteriorValue_finite_frame
#lint- only unusedArguments simpNF synTaut
