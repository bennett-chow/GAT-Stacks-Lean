import SpinCIndex.evidence.ProCoordinateJetConsumer
import SpinCIndex.evidence.ProGradedConnectionConsumer
import IndexTheory.SpinCIndex.ComplexConnectionField
import IndexTheory.SpinCIndex.ComplexBlockOneForm

/-! The SAME original two chiral connections give a smooth complex one-form
on the actual chart source, assembled in the original full-spinor model.
The actual original grading and operator norm are retained. The original
smooth-connection witnesses remain explicit; no curvature representation,
potential comparison, global square or off-chart smoothness is assumed. -/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open IndexTheory.SpinCIndex.ProCoordinateJetConsumer
open IndexTheory.SpinCIndex.ProGradedFrameConsumer
open IndexTheory.SpinCIndex.ProGradedConnectionConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProComplexConnectionFieldConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

private local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
private local instance : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
private local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℂ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℂ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors
private local instance : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
private local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℂ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℂ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (SpinorFiber →L[ℂ] SpinorFiber)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := SpinorFiber →L[ℂ] SpinorFiber) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (SpinorFiber →L[ℂ] SpinorFiber)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := SpinorFiber →L[ℂ] SpinorFiber) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : AddCommMonoid (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) :=
  (inferInstance : NormedAddCommGroup (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors))).toAddCommGroup.toAddCommMonoid
private local instance : AddCommMonoid (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors)) :=
  (inferInstance : NormedAddCommGroup (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors))).toAddCommGroup.toAddCommMonoid
private local instance : AddCommMonoid (Model4 →L[ℝ] (SpinorFiber →L[ℂ] SpinorFiber)) :=
  (inferInstance : NormedAddCommGroup (Model4 →L[ℝ] (SpinorFiber →L[ℂ] SpinorFiber))).toAddCommGroup.toAddCommMonoid
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric

section Positive
variable (q : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
  (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
  (hq : ∀ ξ : positiveSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
    (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) Φ.target)

/-- The original positive pulled connection, complex-linear in the spinor
input and zero-totalized only outside the actual chart source. -/
def originalPositiveComplexColumnField (z : Model4) :
    Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors) :=
  complexPulledColumnConnectionFormOn A.positiveCovariantDerivative
    (by intro c σ y hσ; with_reducible exact originalPositiveConnection_complex_smul A c σ hσ)
    q Φ Φ.source (fun z hz ξ =>
      ((hq ξ).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).of_le (by simp)) z

/-- On the source, every value is exactly the original real column form. -/
theorem originalPositiveComplexColumnField_apply {z : Model4} (hz : z ∈ Φ.source)
    (v : Model4) (ξ : positiveSpinors) :
    originalPositiveComplexColumnField A q Φ hq z v ξ =
      pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) Φ z v ξ := by
  exact complexPulledColumnConnectionFormOn_apply _ _ _ _ _ _ hz v ξ

/-- Real smoothness is derived from the SAME original smooth connection and
locally smooth frame, on the actual chart; it is not an extra coefficient input. -/
theorem originalPositiveComplexColumnField_contDiffAt
    [IsManifold I ∞ M] [T2Space M]
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    {z : Model4} (hz : z ∈ Φ.source) :
    ContDiffAt ℝ ∞ (originalPositiveComplexColumnField A q Φ hq) z := by
  apply contDiffAt_complexPulledColumnConnectionFormOn _ _ _ _ _ _ Φ.open_source hz
  exact original_pulledColumn_contDiffAt A.positiveCovariantDerivative hc
    (realUnitaryCoframe q) Φ hq hz

/-- The actual complex one-form vanishes at its radial center. Its
regularity is derived from the same original connection and local frame. -/
theorem originalPositiveComplexColumnField_zero
    [IsManifold I ∞ M] [T2Space M]
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    (h₀ : (0 : Model4) ∈ Φ.source)
    (hrad : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) Φ z z = 0) :
    originalPositiveComplexColumnField A q Φ hq 0 = 0 := by
  have hz := originalPositiveCoordinateRadial_zero A q Φ h₀ hq hrad
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro ξ
  rw [originalPositiveComplexColumnField_apply A q Φ hq h₀]
  change columnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) (Φ 0) _ ξ = 0
  rw [hz]
  rfl

/-- The packaged complex first jet is the SAME original covariant-curvature
commutator with its factor one half, not a separately specified matrix jet. -/
theorem originalPositiveComplexColumnField_first_jet
    [IsManifold I ∞ M] [T2Space M]
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    (h₀ : (0 : Model4) ∈ Φ.source)
    (hrad : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) Φ z z = 0)
    (v w : Model4) (ξ : positiveSpinors) :
    let X := coordinateVectorField Φ v
    let Y := coordinateVectorField Φ w
    fderiv ℝ (originalPositiveComplexColumnField A q Φ hq) 0 v w ξ =
      (1 / 2 : ℝ) • q (Φ 0)
        (A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative (fun z => (q z).symm ξ) y (Y y))
          (Φ 0) (X (Φ 0)) -
         A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative (fun z => (q z).symm ξ) y (X y))
          (Φ 0) (Y (Φ 0))) := by
  dsimp only
  have ha := original_pulledColumn_contDiffAt A.positiveCovariantDerivative hc
    (realUnitaryCoframe q) Φ hq h₀
  unfold originalPositiveComplexColumnField
  rw [fderiv_complexPulledColumnConnectionFormOn_apply _ _ _ _ _ _ Φ.open_source h₀
    (ha.of_le (by simp))]
  exact originalPositiveCoordinateRadial_first_jet A q Φ h₀ hq hrad v w ξ

end Positive

section Negative
variable (q : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors)
  (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
  (hq : ∀ ξ : negativeSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
    (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) Φ.target)

/-- The original negative pulled connection, complex-linear in the spinor
input and zero-totalized only outside the actual chart source. -/
def originalNegativeComplexColumnField (z : Model4) :
    Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors) :=
  complexPulledColumnConnectionFormOn A.negativeCovariantDerivative
    (by intro c σ y hσ; with_reducible exact originalNegativeConnection_complex_smul A c σ hσ)
    q Φ Φ.source (fun z hz ξ =>
      ((hq ξ).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).of_le (by simp)) z

/-- On the source, every value is exactly the original real column form. -/
theorem originalNegativeComplexColumnField_apply {z : Model4} (hz : z ∈ Φ.source)
    (v : Model4) (ξ : negativeSpinors) :
    originalNegativeComplexColumnField A q Φ hq z v ξ =
      pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) Φ z v ξ := by
  exact complexPulledColumnConnectionFormOn_apply _ _ _ _ _ _ hz v ξ

/-- Real smoothness is derived from the SAME original smooth connection and
locally smooth frame, on the actual chart; it is not an extra coefficient input. -/
theorem originalNegativeComplexColumnField_contDiffAt
    [IsManifold I ∞ M] [T2Space M]
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    {z : Model4} (hz : z ∈ Φ.source) :
    ContDiffAt ℝ ∞ (originalNegativeComplexColumnField A q Φ hq) z := by
  apply contDiffAt_complexPulledColumnConnectionFormOn _ _ _ _ _ _ Φ.open_source hz
  exact original_pulledColumn_contDiffAt A.negativeCovariantDerivative hc
    (realUnitaryCoframe q) Φ hq hz

/-- The actual complex one-form vanishes at its radial center. Its
regularity is derived from the same original connection and local frame. -/
theorem originalNegativeComplexColumnField_zero
    [IsManifold I ∞ M] [T2Space M]
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    (h₀ : (0 : Model4) ∈ Φ.source)
    (hrad : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) Φ z z = 0) :
    originalNegativeComplexColumnField A q Φ hq 0 = 0 := by
  have hz := originalNegativeCoordinateRadial_zero A q Φ h₀ hq hrad
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro ξ
  rw [originalNegativeComplexColumnField_apply A q Φ hq h₀]
  change columnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) (Φ 0) _ ξ = 0
  rw [hz]
  rfl

/-- The packaged complex first jet is the SAME original covariant-curvature
commutator with its factor one half, not a separately specified matrix jet. -/
theorem originalNegativeComplexColumnField_first_jet
    [IsManifold I ∞ M] [T2Space M]
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    (h₀ : (0 : Model4) ∈ Φ.source)
    (hrad : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) Φ z z = 0)
    (v w : Model4) (ξ : negativeSpinors) :
    let X := coordinateVectorField Φ v
    let Y := coordinateVectorField Φ w
    fderiv ℝ (originalNegativeComplexColumnField A q Φ hq) 0 v w ξ =
      (1 / 2 : ℝ) • q (Φ 0)
        (A.negativeCovariantDerivative (fun y => A.negativeCovariantDerivative (fun z => (q z).symm ξ) y (Y y))
          (Φ 0) (X (Φ 0)) -
         A.negativeCovariantDerivative (fun y => A.negativeCovariantDerivative (fun z => (q z).symm ξ) y (X y))
          (Φ 0) (Y (Φ 0))) := by
  dsimp only
  have ha := original_pulledColumn_contDiffAt A.negativeCovariantDerivative hc
    (realUnitaryCoframe q) Φ hq h₀
  unfold originalNegativeComplexColumnField
  rw [fderiv_complexPulledColumnConnectionFormOn_apply _ _ _ _ _ _ Φ.open_source h₀
    (ha.of_le (by simp))]
  exact originalNegativeCoordinateRadial_first_jet A q Φ h₀ hq hrad v w ξ

end Negative

section Full
variable (qp : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
  (qm : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors)
  (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
  (hp : ∀ ξ : positiveSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
    (fun y => (⟨y, (qp y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) Φ.target)
  (hm : ∀ ξ : negativeSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
    (fun y => (⟨y, (qm y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) Φ.target)

/-- The same actual two chiral forms, assembled through the original chiral
splitting into the original full complex operator norm. -/
def originalFullComplexColumnField (z : Model4) :
    Model4 →L[ℝ] (SpinorFiber →L[ℂ] SpinorFiber) :=
  complexBlockOneForm originalChiralSplit.toContinuousLinearEquiv
    (originalPositiveComplexColumnField A qp Φ hp z,
     originalNegativeComplexColumnField A qm Φ hm z)

/-- The full coefficient has exactly the already checked original block
constructor's values at the actual differential of this same chart. -/
theorem originalFullComplexColumnField_eq_original {z : Model4} (hz : z ∈ Φ.source)
    (v : Model4) :
    (originalFullComplexColumnField A qp qm Φ hp hm z v).toLinearMap =
      originalColumnBlockEnd A qp qm
        (fun ξ => ((hp ξ).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).of_le (by simp))
        (fun ξ => ((hm ξ).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).of_le (by simp))
        (mfderiv 𝓘(ℝ, Model4) I Φ z
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, Model4)) z).symm v)) := by
  ext ξ
  simp only [originalFullComplexColumnField,
    originalPositiveComplexColumnField, originalNegativeComplexColumnField,
    complexPulledColumnConnectionFormOn, dite_eq_left hz]
  rfl

/-- The same full complex coefficient is real-smooth on the original chart. -/
theorem originalFullComplexColumnField_contDiffAt
    [IsManifold I ∞ M] [T2Space M]
    [hcp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    [hcm : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    {z : Model4} (hz : z ∈ Φ.source) :
    ContDiffAt ℝ ∞ (originalFullComplexColumnField A qp qm Φ hp hm) z := by
  exact (complexBlockOneForm originalChiralSplit.toContinuousLinearEquiv).contDiff.comp_contDiffAt z
    ((originalPositiveComplexColumnField_contDiffAt A qp Φ hp hz).prodMk
      (originalNegativeComplexColumnField_contDiffAt A qm Φ hm hz))

/-- The actual full coefficient preserves exactly the original chirality. -/
theorem originalFullComplexColumnField_chirality {z : Model4} (hz : z ∈ Φ.source)
    (v : Model4) :
    Commute fiberChirality (originalFullComplexColumnField A qp qm Φ hp hm z v).toLinearMap := by
  rw [originalFullComplexColumnField_eq_original A qp qm Φ hp hm hz]
  exact originalColumnBlockEnd_chirality _ _ _ _ _ _

/-- The smooth full field retains the actual block derivatives. This is
real differentiation through the SAME fixed original chiral splitting. -/
theorem originalFullComplexColumnField_fderiv
    [IsManifold I ∞ M] [T2Space M]
    [hcp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    [hcm : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    {z : Model4} (hz : z ∈ Φ.source) (v : Model4) :
    fderiv ℝ (originalFullComplexColumnField A qp qm Φ hp hm) z v =
      complexBlockOneForm originalChiralSplit.toContinuousLinearEquiv
        (fderiv ℝ (originalPositiveComplexColumnField A qp Φ hp) z v,
         fderiv ℝ (originalNegativeComplexColumnField A qm Φ hm) z v) := by
  let B : ((Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) ×
      (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors))) →L[ℝ]
      (Model4 →L[ℝ] (SpinorFiber →L[ℂ] SpinorFiber)) :=
    complexBlockOneForm originalChiralSplit.toContinuousLinearEquiv
  have hpos := (originalPositiveComplexColumnField_contDiffAt A qp Φ hp hz).differentiableAt (by simp)
  have hneg := (originalNegativeComplexColumnField_contDiffAt A qm Φ hm hz).differentiableAt (by simp)
  have hB : HasFDerivAt B B
      (originalPositiveComplexColumnField A qp Φ hp z,
       originalNegativeComplexColumnField A qm Φ hm z) := B.hasFDerivAt
  have hd := (hB.comp z (hpos.hasFDerivAt.prodMk hneg.hasFDerivAt)).fderiv
  exact congrArg (fun T : Model4 →L[ℝ] (Model4 →L[ℝ] (SpinorFiber →L[ℂ] SpinorFiber)) => T v) hd

/-- Both original radial gauges give zero full connection at their SAME
chart center, through the unchanged original chiral splitting. -/
theorem originalFullComplexColumnField_zero
    [IsManifold I ∞ M] [T2Space M]
    [hcp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    [hcm : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    (h₀ : (0 : Model4) ∈ Φ.source)
    (hrp : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe qp) Φ z z = 0)
    (hrm : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe qm) Φ z z = 0) :
    originalFullComplexColumnField A qp qm Φ hp hm 0 = 0 := by
  unfold originalFullComplexColumnField
  rw [originalPositiveComplexColumnField_zero A qp Φ hp h₀ hrp,
    originalNegativeComplexColumnField_zero A qm Φ hm h₀ hrm]
  exact (complexBlockOneForm (D := Model4) originalChiralSplit.toContinuousLinearEquiv).map_zero

/-- The original complex supertrace kills the full connection commutator
on the actual chart, using the original grading already proved above. -/
theorem originalFullComplexColumnField_commutator_supertrace
    {z : Model4} (hz : z ∈ Φ.source) (v w : Model4) :
    fiberSupertrace
      ((originalFullComplexColumnField A qp qm Φ hp hm z v).toLinearMap *
          (originalFullComplexColumnField A qp qm Φ hp hm z w).toLinearMap -
        (originalFullComplexColumnField A qp qm Φ hp hm z w).toLinearMap *
          (originalFullComplexColumnField A qp qm Φ hp hm z v).toLinearMap) = 0 :=
  trace_chirality_commutator_of_commute fiberChirality _ _
    (originalFullComplexColumnField_chirality A qp qm Φ hp hm hz v)

end Full

#check @originalPositiveComplexColumnField
#print axioms originalPositiveComplexColumnField
#check @originalPositiveComplexColumnField_apply
#print axioms originalPositiveComplexColumnField_apply
#check @originalPositiveComplexColumnField_contDiffAt
#print axioms originalPositiveComplexColumnField_contDiffAt
#check @originalPositiveComplexColumnField_zero
#print axioms originalPositiveComplexColumnField_zero
#check @originalPositiveComplexColumnField_first_jet
#print axioms originalPositiveComplexColumnField_first_jet
#check @originalNegativeComplexColumnField
#print axioms originalNegativeComplexColumnField
#check @originalNegativeComplexColumnField_apply
#print axioms originalNegativeComplexColumnField_apply
#check @originalNegativeComplexColumnField_contDiffAt
#print axioms originalNegativeComplexColumnField_contDiffAt
#check @originalNegativeComplexColumnField_zero
#print axioms originalNegativeComplexColumnField_zero
#check @originalNegativeComplexColumnField_first_jet
#print axioms originalNegativeComplexColumnField_first_jet
#check @originalFullComplexColumnField
#print axioms originalFullComplexColumnField
#check @originalFullComplexColumnField_eq_original
#print axioms originalFullComplexColumnField_eq_original
#check @originalFullComplexColumnField_contDiffAt
#print axioms originalFullComplexColumnField_contDiffAt
#check @originalFullComplexColumnField_chirality
#print axioms originalFullComplexColumnField_chirality
#check @originalFullComplexColumnField_fderiv
#print axioms originalFullComplexColumnField_fderiv
#check @originalFullComplexColumnField_zero
#print axioms originalFullComplexColumnField_zero
#check @originalFullComplexColumnField_commutator_supertrace
#print axioms originalFullComplexColumnField_commutator_supertrace

end IndexTheory.SpinCIndex.ProComplexConnectionFieldConsumer
