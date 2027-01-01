import IndexTheory.SpinCIndex.CoordinateVectorField
import IndexTheory.SpinCIndex.ConnectionColumnCurvature

/-!
# Actual coordinate fields in the original radial connection jet

The chart is a genuine smooth partial diffeomorphism. Its constructed tangent
fields supply all differential, regularity and bracket inputs to the original
Cartan/half-jet theorem. Radial gauge gives zero original column form at the
center and the half-curvature first jet. The original coframe and connection
are unchanged. Smoothness of the defined pulled coefficient remains an explicit
input here; original Pro consumers derive it from the original local Cartan
regularity theorem. No curvature polynomial or desired first jet is an input.
-/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex

variable {E H M F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I 1 F V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem coordinate_differential_surjective
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) {z : D} (hz : z ∈ Φ.source) :
    Function.Surjective (mfderiv 𝓘(ℝ, D) I Φ z) := by
  have hd : Φ.toOpenPartialHomeomorph.MDifferentiable 𝓘(ℝ, D) I :=
    ⟨Φ.mdifferentiableOn (by simp), Φ.symm.mdifferentiableOn (by simp)⟩
  exact hd.mfderiv_surjective hz

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 F V] in
/-- Radial gauge kills the actual original column form at the chart center. -/
theorem coordinate_radial_columnConnection_zero
    (cov : CovariantDerivative I F V) (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) (h₀ : (0 : D) ∈ Φ.source)
    (ha : DifferentiableAt ℝ (pulledColumnConnectionForm cov q Φ) 0)
    (hrad : ∀ z ∈ Φ.source, pulledColumnConnectionForm cov q Φ z z = 0) :
    columnConnectionForm cov q (Φ 0) = 0 := by
  have hg : (fun z => pulledColumnConnectionForm cov q Φ z z) =ᶠ[𝓝 (0 : D)] fun _ => 0 := by
    filter_upwards [Φ.open_source.mem_nhds h₀] with z hz
    exact hrad z hz
  exact columnConnectionForm_zero_of_pullback cov q
    (coordinate_differential_surjective Φ h₀) (radial_oneForm_zero_center ha hg)

/-- The constructed coordinate fields give the actual half-curvature jet;
all tangent-field and chart differential hypotheses are discharged. -/
theorem coordinate_radial_columnConnection_first_jet
    (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    (Φ : PartialDiffeomorph 𝓘(ℝ, D) I D M ∞) (h₀ : (0 : D) ∈ Φ.source)
    (hq : ∀ ξ : F, ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace F V)) Φ.target)
    (ha : ContDiffAt ℝ 2 (pulledColumnConnectionForm cov q Φ) 0)
    (hrad : ∀ z ∈ Φ.source, pulledColumnConnectionForm cov q Φ z z = 0)
    (v w : D) (ξ : F) :
    let X := coordinateVectorField Φ v
    let Y := coordinateVectorField Φ w
    fderiv ℝ (pulledColumnConnectionForm cov q Φ) 0 v w ξ = (1 / 2 : ℝ) •
      q (Φ 0) (cov (fun y => cov (fun z => (q z).symm ξ) y (Y y)) (Φ 0) (X (Φ 0)) -
        cov (fun y => cov (fun z => (q z).symm ξ) y (X y)) (Φ 0) (Y (Φ 0))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hqg : ∀ᶠ y in 𝓝 (Φ 0), ∀ ξ : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
      (fun z => (⟨z, (q z).symm ξ⟩ : TotalSpace F V)) y := by
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source h₀)] with y hy
    intro ξ
    exact ((hq ξ).contMDiffAt (Φ.open_target.mem_nhds hy)).of_le (by norm_num)
  have hfield (v : D) : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (T% (coordinateVectorField Φ v)) (Φ 0) :=
    ((coordinateVectorField_contMDiffOn Φ v).contMDiffAt
      (Φ.open_target.mem_nhds (Φ.map_source h₀))).of_le (by simp)
  have hpush (v : D) : ∀ᶠ z in 𝓝 (0 : D), mfderiv 𝓘(ℝ, D) I Φ z
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, D)) z).symm v) =
        coordinateVectorField Φ v (Φ z) := by
    filter_upwards [Φ.open_source.mem_nhds h₀] with z hz
    exact (coordinateVectorField_apply Φ v hz).symm
  have hg : (fun z => pulledColumnConnectionForm cov q Φ z z) =ᶠ[𝓝 (0 : D)] fun _ => 0 := by
    filter_upwards [Φ.open_source.mem_nhds h₀] with z hz
    exact hrad z hz
  have h := radial_columnConnection_first_jet cov q hqg v w
    (coordinateVectorField Φ v) (coordinateVectorField Φ w) (hfield v) (hfield w)
    (Φ.mdifferentiableAt (by simp) h₀) ha (hpush v) (hpush w)
    (coordinate_differential_surjective Φ h₀) hg ξ
  dsimp only
  rw [coordinateVectorField_lieBracket_eq_zero Φ v w (Φ.map_source h₀), map_zero, sub_zero] at h
  exact h

end IndexTheory.SpinCIndex
