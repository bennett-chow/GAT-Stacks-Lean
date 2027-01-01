import IndexTheory.Index.SmoothCoulombSymbol4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualCoulombFrameFormula4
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

/-- The literal smooth codifferential and d-plus, with their unchanged real
scalar and physical C6 output carriers. -/
def coulombValue (α : SmoothRealOneForm (I := I) (M := M)) (x : M) : ℝ × C6 :=
  (delta0 Q α x,show C6 from dPlus C g q hm hq α x)

/-- Point evaluation of the actual operator is real linear in the covector. -/
def coulombValueLinear (x : M) : SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ] (ℝ × C6) where
  toFun α := coulombValue C g q hm hq Q α x
  map_add' α β := by
    apply Prod.ext
    · exact congrFun (delta0_add Q α β) x
    · exact congrArg (fun s => (show C6 from s x)) (dPlus_add C g q hm hq α β)
  map_smul' r α := by
    apply Prod.ext
    · exact congrFun (delta0_smul Q r α) x
    · exact congrArg (fun s => (show C6 from s x)) (dPlus_smul C g q hm hq r α)

/-- The genuine smooth operator has the accepted finite Coulomb symbol in its
variable-scalar Leibniz rule, with the actual metric covector coordinates. -/
theorem coulombValue_scalar_product (φ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) :
    coulombValue C g q hm hq Q (φ • α) x =
      φ x • coulombValue C g q hm hq Q α x +
        coulombSymbol (covectorCoordinates g x (q (C.indexAt x) x) (cutoffDifferential φ.contMDiff x))
          (covectorCoordinates g x (q (C.indexAt x) x) (α x)) := by
  have h := actual_coulomb_symbol C g q hm hq Q φ α x
  change coulombValue C g q hm hq Q (φ • α) x -
    φ x • coulombValue C g q hm hq Q α x = _ at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- Exact first-order expression on every finite smooth scalar/frame expansion.
All zeroth-order frame derivatives remain explicit; no coordinate PDE or
elliptic estimate is assumed. -/
theorem coulombValue_finite_frame {J : Type*} [Fintype J]
    (φ : J → C^∞⟮I,M;ℝ⟯) (θ : J → SmoothRealOneForm (I := I) (M := M)) (x : M) :
    coulombValue C g q hm hq Q (∑ j, φ j • θ j) x =
      ∑ j, ((φ j) x • coulombValue C g q hm hq Q (θ j) x +
        coulombSymbol (covectorCoordinates g x (q (C.indexAt x) x) (cutoffDifferential (φ j).contMDiff x))
          (covectorCoordinates g x (q (C.indexAt x) x) (θ j x))) := by
  change coulombValueLinear C g q hm hq Q x (∑ j, φ j • θ j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact coulombValue_scalar_product C g q hm hq Q (φ j) (θ j) x

end IndexTheory.Index.ActualCoulombFrameFormula4
#lint- only unusedArguments simpNF synTaut
