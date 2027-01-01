import IndexTheory.Index.ActualCoulombFrameFormula4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.FixedFrameCoulomb4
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

/-- Coordinates of the actual Coulomb value in one fixed containing spin frame. -/
def fixedValue (i : ι) (α : SmoothRealOneForm (I := I) (M := M)) (x : M) : ℝ × C6 :=
  (delta0 Q α x, ((complexCore C).localTriv i).linearMapAt ℂ x (dPlus C g q hm hq α x))

omit [I.Boundaryless] in
/-- Passing to a containing orthonormal spin frame preserves the original max
product norm, including the original physical C6 normalization. -/
theorem fixedValue_norm (i : ι) (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (hx : x ∈ C.baseSet i) :
    ‖fixedValue C g q hm hq Q i α x‖ =
      ‖ActualCoulombFrameFormula4.coulombValue C g q hm hq Q α x‖ := by
  unfold fixedValue ActualCoulombFrameFormula4.coulombValue
  simp only [Prod.norm_def]
  rw [((complexCore C).localTriv i).coe_linearMapAt_of_mem (R := ℂ) hx]
  change max ‖delta0 Q α x‖ ‖action (C.transition (C.indexAt x) i x)
    (dPlus C g q hm hq α x)‖ = _
  rw [action_norm]

/-- The actual variable-scalar formula holds in every fixed containing frame. -/
theorem fixedValue_scalar_product (i : ι) (φ : C^∞⟮I,M;ℝ⟯)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M) (hx : x ∈ C.baseSet i) :
    fixedValue C g q hm hq Q i (φ • α) x =
      φ x • fixedValue C g q hm hq Q i α x +
        coulombSymbol (covectorCoordinates g x (q i x) (cutoffDifferential φ.contMDiff x))
          (covectorCoordinates g x (q i x) (α x)) := by
  unfold fixedValue
  rw [coulombSymbol_apply, covectorCoordinates_inner, delta0_scalar_product]
  apply Prod.ext
  · change φ x * delta0 Q α x - _ = φ x * delta0 Q α x + -_
    rfl
  · change ((complexCore C).localTriv i).linearMapAt ℂ x (dPlus C g q hm hq (φ • α) x) =
      φ x • ((complexCore C).localTriv i).linearMapAt ℂ x (dPlus C g q hm hq α x) + _
    rw [dPlus_coordinates C g q hm hq _ i x hx,dPlus_coordinates C g q hm hq _ i x hx,
      imaginaryExterior_scalar_product,map_add,LinearMapClass.map_smul_of_tower,
      map_add,map_smul,tangentCoordinates_imaginaryWedge]
    rfl

/-- Real linearity in the original smooth covector is preserved by the fixed
output trivialization. -/
def fixedValueLinear (i : ι) (x : M) :
    SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ] (ℝ × C6) where
  toFun α := fixedValue C g q hm hq Q i α x
  map_add' α β := by
    apply Prod.ext
    · exact congrFun (delta0_add Q α β) x
    · dsimp only [fixedValue]
      rw [dPlus_add]
      exact map_add _ _ _
  map_smul' r α := by
    apply Prod.ext
    · exact congrFun (delta0_smul Q r α) x
    · dsimp only [fixedValue]
      rw [dPlus_smul]
      exact (((complexCore C).localTriv i).linearMapAt ℂ x).restrictScalars ℝ |>.map_smul r (dPlus C g q hm hq α x)

/-- Actual finite scalar/frame formula in a fixed containing output frame. -/
theorem fixedValue_finite_frame {J : Type*} [Fintype J]
    (i : ι) (φ : J → C^∞⟮I,M;ℝ⟯)
    (θ : J → SmoothRealOneForm (I := I) (M := M)) (x : M) (hx : x ∈ C.baseSet i) :
    fixedValue C g q hm hq Q i (∑ j, φ j • θ j) x =
      ∑ j, ((φ j) x • fixedValue C g q hm hq Q i (θ j) x +
        coulombSymbol (covectorCoordinates g x (q i x) (cutoffDifferential (φ j).contMDiff x))
          (covectorCoordinates g x (q i x) (θ j x))) := by
  change fixedValueLinear C g q hm hq Q i x (∑ j, φ j • θ j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact fixedValue_scalar_product C g q hm hq Q i (φ j) (θ j) x hx

/-- Smooth fixed-section outputs have smooth coordinates in this actual local
trivialization. -/
theorem fixedValue_contMDiffOn [T2Space M] (i : ι)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    ContMDiffOn I 𝓘(ℝ,ℝ × C6) ∞ (fixedValue C g q hm hq Q i α) (C.baseSet i) := by
  intro x hx
  have hd := (delta0_contMDiff Q α).contMDiffAt (x := x)
  let : MemTrivializationAtlas ((realCore C).localTriv i) := ⟨⟨i,rfl⟩⟩
  have hs := (((realCore C).localTriv i).contMDiffAt_section_iff hx).mp
    (dPlus C g q hm hq α).contMDiff.contMDiffAt
  have ht : ContMDiffAt I 𝓘(ℝ,C6) ∞
      (fun y => ((complexCore C).localTriv i).linearMapAt ℂ y
        (dPlus C g q hm hq α y)) x := by
    apply hs.congr_of_eventuallyEq
    filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
    exact congrFun (((complexCore C).localTriv i).coe_linearMapAt_of_mem (R := ℂ) hy) _
  exact (hd.prodMk_space ht).contMDiffWithinAt

/-- In particular, the actual fixed-frame outputs have the continuity required
for the coefficient absorption estimate. -/
theorem fixedValue_continuousOn [T2Space M] (i : ι)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    ContinuousOn (fixedValue C g q hm hq Q i α) (C.baseSet i) :=
  (fixedValue_contMDiffOn C g q hm hq Q i α).continuousOn

end IndexTheory.Index.FixedFrameCoulomb4
#print axioms IndexTheory.Index.FixedFrameCoulomb4.fixedValue_continuousOn
#lint- only unusedArguments simpNF synTaut
