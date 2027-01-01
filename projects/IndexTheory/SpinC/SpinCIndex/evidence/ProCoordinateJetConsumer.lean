import IndexTheory.Index.LocalMetricFrame
import SpinCIndex.evidence.ProHermitianMetricConsumer
import IndexTheory.SpinCIndex.CoordinateConnectionJet
import IndexTheory.SpinCIndex.ConnectionColumnCurvature

/-! The actual pulled column coefficient agrees with the existing Pro
parametrized Cartan form. Its smoothness is derived from the original smooth
connection and locally smooth inverse-frame sections on the actual target.
No independent coefficient or desired curvature jet is an input. -/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProCoordinateJetConsumer
section Generic
variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The Air and original Pro coefficients are the same actual column form,
with the negative coframe sign and original differential preserved. -/
theorem pulledColumn_eq_original_parametrized
    (cov : CovariantDerivative I F V) (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    {Φ : D → M} {x : D}
    (hq : ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) (Φ x))
    (hΦ : ContMDiffAt 𝓘(ℝ, D) I 1 Φ x) :
    pulledColumnConnectionForm cov q Φ x =
      Index.parametrizedCartanFrameConnection cov (fun z => q (Φ z)) x := by
  ext v ξ
  simp only [pulledColumnConnectionForm, columnConnectionForm,
    Index.parametrizedCartanFrameConnection, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, neg_apply]
  rw [cov.coframeConnectionForm_comp_apply q hq hΦ]

/-- Smoothness of the actual pulled column coefficient on the chart follows
from Pro's local Cartan regularity theorem and the proved same-form identity. -/
theorem original_pulledColumn_contDiffAt
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞)
    (hq : ∀ ξ : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) Φ.target)
    {x : D} (hx : x ∈ Φ.source) :
    ContDiffAt ℝ ∞ (pulledColumnConnectionForm cov q Φ) x := by
  have hp : ContDiffAt ℝ ∞
      (Index.parametrizedCartanFrameConnection cov (fun z => q (Φ z))) x :=
    Index.contDiffAt_parametrizedCartanFrameConnection cov hcov (fun z => q (Φ z))
      Φ.open_source (fun ξ => (hq ξ).comp Φ.contMDiffOn (fun z hz => Φ.map_source hz)) hx
  apply hp.congr_of_eventuallyEq
  filter_upwards [Φ.open_source.mem_nhds hx] with z hz
  exact pulledColumn_eq_original_parametrized cov q
    (fun ξ => ((hq ξ).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).of_le (by simp))
    ((Φ.contMDiffOn z hz).contMDiffAt (Φ.open_source.mem_nhds hz) |>.of_le (by simp))

end Generic

section Chiral
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric

private local instance : NormedAddCommGroup (Model4 →L[ℝ] positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] positiveSpinors →L[ℝ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

private local instance : NormedAddCommGroup (Model4 →L[ℝ] negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] negativeSpinors →L[ℝ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

/-- The actual original chiral column form vanishes at the radial center;
coefficient regularity is derived from the locally smooth original frame. -/
theorem originalPositiveCoordinateRadial_zero
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    (q : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
    (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞) (h₀ : (0 : Model4) ∈ Φ.source)
    (hq : ∀ ξ : positiveSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) Φ.target)
    (hrad : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) Φ z z = 0)
    : columnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) (Φ 0) = 0 := by
  have ha := original_pulledColumn_contDiffAt A.positiveCovariantDerivative hc
    (realUnitaryCoframe q) Φ hq h₀
  exact coordinate_radial_columnConnection_zero A.positiveCovariantDerivative
    (realUnitaryCoframe q) Φ h₀ (ha.differentiableAt (by simp)) hrad

/-- The actual original chiral curvature jet uses constructed coordinate
fields. No independent coefficient regularity, pushforward or jet is assumed. -/
theorem originalPositiveCoordinateRadial_first_jet
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    (q : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
    (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞) (h₀ : (0 : Model4) ∈ Φ.source)
    (hq : ∀ ξ : positiveSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) Φ.target)
    (hrad : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) Φ z z = 0)
    (v w : Model4) (ξ : positiveSpinors) :
    let X := coordinateVectorField Φ v
    let Y := coordinateVectorField Φ w
    fderiv ℝ (pulledColumnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) Φ) 0 v w ξ =
      (1 / 2 : ℝ) • q (Φ 0)
        (A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative (fun z => (q z).symm ξ) y (Y y))
          (Φ 0) (X (Φ 0)) -
         A.positiveCovariantDerivative (fun y => A.positiveCovariantDerivative (fun z => (q z).symm ξ) y (X y))
          (Φ 0) (Y (Φ 0))) := by
  have ha := original_pulledColumn_contDiffAt A.positiveCovariantDerivative hc
    (realUnitaryCoframe q) Φ hq h₀
  exact coordinate_radial_columnConnection_first_jet A.positiveCovariantDerivative
    (realUnitaryCoframe q) Φ h₀ hq (ha.of_le (by norm_num)) hrad v w ξ

/-- The actual original chiral column form vanishes at the radial center;
coefficient regularity is derived from the locally smooth original frame. -/
theorem originalNegativeCoordinateRadial_zero
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    (q : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors)
    (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞) (h₀ : (0 : Model4) ∈ Φ.source)
    (hq : ∀ ξ : negativeSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) Φ.target)
    (hrad : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) Φ z z = 0)
    : columnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) (Φ 0) = 0 := by
  have ha := original_pulledColumn_contDiffAt A.negativeCovariantDerivative hc
    (realUnitaryCoframe q) Φ hq h₀
  exact coordinate_radial_columnConnection_zero A.negativeCovariantDerivative
    (realUnitaryCoframe q) Φ h₀ (ha.differentiableAt (by simp)) hrad

/-- The actual original chiral curvature jet uses constructed coordinate
fields. No independent coefficient regularity, pushforward or jet is assumed. -/
theorem originalNegativeCoordinateRadial_first_jet
    [hc : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    (q : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors)
    (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞) (h₀ : (0 : Model4) ∈ Φ.source)
    (hq : ∀ ξ : negativeSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) Φ.target)
    (hrad : ∀ z ∈ Φ.source,
      pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) Φ z z = 0)
    (v w : Model4) (ξ : negativeSpinors) :
    let X := coordinateVectorField Φ v
    let Y := coordinateVectorField Φ w
    fderiv ℝ (pulledColumnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) Φ) 0 v w ξ =
      (1 / 2 : ℝ) • q (Φ 0)
        (A.negativeCovariantDerivative (fun y => A.negativeCovariantDerivative (fun z => (q z).symm ξ) y (Y y))
          (Φ 0) (X (Φ 0)) -
         A.negativeCovariantDerivative (fun y => A.negativeCovariantDerivative (fun z => (q z).symm ξ) y (X y))
          (Φ 0) (Y (Φ 0))) := by
  have ha := original_pulledColumn_contDiffAt A.negativeCovariantDerivative hc
    (realUnitaryCoframe q) Φ hq h₀
  exact coordinate_radial_columnConnection_first_jet A.negativeCovariantDerivative
    (realUnitaryCoframe q) Φ h₀ hq (ha.of_le (by norm_num)) hrad v w ξ

end Chiral

#check @pulledColumn_eq_original_parametrized
#print axioms pulledColumn_eq_original_parametrized

#check @original_pulledColumn_contDiffAt
#print axioms original_pulledColumn_contDiffAt

#check @originalPositiveCoordinateRadial_zero
#print axioms originalPositiveCoordinateRadial_zero

#check @originalPositiveCoordinateRadial_first_jet
#print axioms originalPositiveCoordinateRadial_first_jet

#check @originalNegativeCoordinateRadial_zero
#print axioms originalNegativeCoordinateRadial_zero

#check @originalNegativeCoordinateRadial_first_jet
#print axioms originalNegativeCoordinateRadial_first_jet

end IndexTheory.SpinCIndex.ProCoordinateJetConsumer
