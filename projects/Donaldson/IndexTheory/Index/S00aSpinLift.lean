import IndexTheory.Index.SpinCLocalLift4
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic.Linter

/-!
# S00a: spin lifts of positive frame fields on a manifold, from a base value

The three-rotor lift `spinLocalLift` (`SpinCLocalLift4`) is stated for frame fields on a normed
space. Here it is transferred to a manifold `M` modelled on `ℝ⁴` through the charts.

For a frame field `T : M → SO(4)` and a spin element `s₀`, put
`liftFrom s₀ T z = s₀ · spinLocalLift ((τ s₀)⁻¹ · T z)` (`τ` the tangent representation). On
`liftDomain s₀ T`, where the three bisectors of `(τ s₀)⁻¹ · T z` are nonzero:
* `liftFrom_tangent`: `liftFrom s₀ T` lifts `T` (where `det T = 1`);
* `contMDiffAt_liftFrom`: its spinor matrix is smooth wherever `T` is;
* `liftDomain_mem_nhds`: `liftDomain s₀ T` is a neighbourhood of each of its points where `T` is
  smooth; `mem_liftDomain_of_tangent`: it contains every `z` with `τ s₀ = T z`.
So a single formula lifts `T` on the whole region where `T` stays close to `τ s₀`.
-/

noncomputable section

namespace IndexTheory.Index.S00aSpinLift

open Set Filter
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff Topology

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option backward.isDefEq.respectTransparency false

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "O4" => E4 ≃ₗᵢ[ℝ] E4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]

section Transfer

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smoothness at a point, read in the chart at that point. -/
theorem contDiffAt_comp_extChartAt_symm {f : M → W} {y : M}
    (hf : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, W) ∞ f y) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E4) y).symm) (extChartAt 𝓘(ℝ, E4) y y) := by
  have hsymm : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (extChartAt 𝓘(ℝ, E4) y).symm
      (extChartAt 𝓘(ℝ, E4) y y) :=
    (contMDiffOn_extChartAt_symm y).contMDiffAt
      (extChartAt_target_mem_nhds (I := 𝓘(ℝ, E4)) y)
  have hf' : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, W) ∞ f
      ((extChartAt 𝓘(ℝ, E4) y).symm (extChartAt 𝓘(ℝ, E4) y y)) := by
    rwa [extChartAt_to_inv]
  exact (hf'.comp _ hsymm).contDiffAt

omit [IsManifold 𝓘(ℝ, E4) ∞ M] in
/-- A function smooth in the chart at `y` is smooth at `y` after composing with the chart. -/
theorem contMDiffAt_comp_extChartAt {G : E4 → W} {y : M}
    (hG : ContDiffAt ℝ ∞ G (extChartAt 𝓘(ℝ, E4) y y)) :
    ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, W) ∞ (G ∘ extChartAt 𝓘(ℝ, E4) y) y :=
  hG.contMDiffAt.comp y contMDiffAt_extChartAt

omit [IsManifold 𝓘(ℝ, E4) ∞ M] in
/-- Near `y`, the chart followed by its inverse is the identity. -/
theorem eventually_extChartAt_symm_apply (y : M) :
    ∀ᶠ z in 𝓝 y, (extChartAt 𝓘(ℝ, E4) y).symm (extChartAt 𝓘(ℝ, E4) y z) = z := by
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E4)) y] with z hz
  exact (extChartAt 𝓘(ℝ, E4) y).left_inv hz

end Transfer

/-- The three-rotor lift on a manifold: smooth matrices and an open bisector domain. -/
theorem spinLocalLift_manifold {R : M → O4} {y : M}
    (hR : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4) ∞ (fun z => orthogonalCLM (R z)) y)
    (hD : spinLocalLiftDomain (R y)) :
    ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, SpinMatrix) ∞
        (fun z => (spinMatrixRepresentation (spinLocalLift (R z)) : SpinMatrix)) y ∧
      ∀ᶠ z in 𝓝 y, spinLocalLiftDomain (R z) := by
  let F : E4 → O4 := fun v => R ((extChartAt 𝓘(ℝ, E4) y).symm v)
  have hF : ContDiffAt ℝ ∞ (fun v => orthogonalCLM (F v)) (extChartAt 𝓘(ℝ, E4) y y) :=
    contDiffAt_comp_extChartAt_symm hR
  have hFy : F (extChartAt 𝓘(ℝ, E4) y y) = R y := by
    simp only [F, extChartAt_to_inv]
  have hDF : spinLocalLiftDomain (F (extChartAt 𝓘(ℝ, E4) y y)) := by rw [hFy]; exact hD
  have hev := eventually_extChartAt_symm_apply (M := M) y
  constructor
  · have hm := contMDiffAt_comp_extChartAt (W := SpinMatrix)
      (contDiffAt_spinLocalLift_matrix hF hDF)
    apply hm.congr_of_eventuallyEq
    filter_upwards [hev] with z hz
    simp only [Function.comp_apply, F, hz]
  · have hdom := (continuousAt_extChartAt (I := 𝓘(ℝ, E4)) y).eventually
      (eventually_spinLocalLiftDomain hF hDF)
    filter_upwards [hdom, hev] with z hz hz'
    have h : F (extChartAt 𝓘(ℝ, E4) y z) = R z := by simp only [F, hz']
    rw [← h]
    exact hz

/-- The lift of `T` normalized by a base spin element `s₀`. -/
def liftFrom (s₀ : CliffordSpin4) (T : M → O4) (z : M) : CliffordSpin4 :=
  s₀ * spinLocalLift ((spinTangentIsometry s₀)⁻¹ * T z)

/-- Where the normalized frame `(τ s₀)⁻¹ · T` has nonzero bisectors. -/
def liftDomain (s₀ : CliffordSpin4) (T : M → O4) : Set M :=
  {z | spinLocalLiftDomain ((spinTangentIsometry s₀)⁻¹ * T z)}

/-- The continuous linear map of a product of isometries. -/
theorem orthogonalCLM_mul (A B : O4) :
    orthogonalCLM (A * B) = (orthogonalCLM A).comp (orthogonalCLM B) :=
  ContinuousLinearMap.ext fun _ => rfl

theorem orthogonal_det_mul (A B : O4) :
    LinearMap.det (A * B).toLinearMap =
      LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap :=
  LinearMap.det_comp A.toLinearMap B.toLinearMap

theorem det_inv_mul_eq_one (s₀ : CliffordSpin4) (A : O4)
    (hA : LinearMap.det A.toLinearMap = 1) :
    LinearMap.det ((spinTangentIsometry s₀)⁻¹ * A).toLinearMap = 1 := by
  have h := orthogonal_det_mul (spinTangentIsometry s₀) ((spinTangentIsometry s₀)⁻¹ * A)
  rw [mul_inv_cancel_left, hA, spinTangentIsometry_linearDet, one_mul] at h
  exact h.symm

omit [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M] in
theorem liftFrom_tangent (s₀ : CliffordSpin4) (T : M → O4) {z : M}
    (hdet : LinearMap.det (T z).toLinearMap = 1) (hz : z ∈ liftDomain s₀ T) :
    spinTangentIsometry (liftFrom s₀ T z) = T z := by
  rw [liftFrom, map_mul, spinLocalLift_tangent _ (det_inv_mul_eq_one s₀ (T z) hdet) hz,
    mul_inv_cancel_left]

omit [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M] in
theorem mem_liftDomain_of_tangent (s₀ : CliffordSpin4) (T : M → O4) {z : M}
    (h : spinTangentIsometry s₀ = T z) : z ∈ liftDomain s₀ T := by
  change spinLocalLiftDomain ((spinTangentIsometry s₀)⁻¹ * T z)
  rw [h, inv_mul_cancel]
  exact spinLocalLiftDomain_one

omit [IsManifold 𝓘(ℝ, E4) ∞ M] in
theorem contMDiffAt_normalized (s₀ : CliffordSpin4) {T : M → O4} {z : M}
    (hT : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4) ∞ (fun y => orthogonalCLM (T y)) z) :
    ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4) ∞
      (fun y => orthogonalCLM ((spinTangentIsometry s₀)⁻¹ * T y)) z := by
  simp only [orthogonalCLM_mul]
  exact (contMDiffAt_const (c := orthogonalCLM (spinTangentIsometry s₀)⁻¹)).clm_comp hT

theorem liftDomain_mem_nhds (s₀ : CliffordSpin4) {T : M → O4} {z : M}
    (hT : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4) ∞ (fun y => orthogonalCLM (T y)) z)
    (hz : z ∈ liftDomain s₀ T) : liftDomain s₀ T ∈ 𝓝 z :=
  (spinLocalLift_manifold (contMDiffAt_normalized s₀ hT) hz).2

theorem contMDiffAt_liftFrom (s₀ : CliffordSpin4) {T : M → O4} {z : M}
    (hT : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4) ∞ (fun y => orthogonalCLM (T y)) z)
    (hz : z ∈ liftDomain s₀ T) :
    ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, SpinMatrix) ∞
      (fun y => (spinMatrixRepresentation (liftFrom s₀ T y) : SpinMatrix)) z := by
  have hL := (spinLocalLift_manifold (contMDiffAt_normalized s₀ hT) hz).1
  have hmul : ContDiff ℝ ∞ (fun A : SpinMatrix => (spinMatrixRepresentation s₀ : SpinMatrix) * A) :=
    ((complexMatrixMulCLM 4) (spinMatrixRepresentation s₀ : SpinMatrix)).contDiff
  simpa only [liftFrom, map_mul, Submonoid.coe_mul, Function.comp_def] using
    hmul.contMDiff.contMDiffAt.comp z hL

/-- The lift domain inside an open region of smoothness is open. -/
theorem isOpen_inter_liftDomain (s₀ : CliffordSpin4) {T : M → O4} {S : Set M} (hS : IsOpen S)
    (hT : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E4 →L[ℝ] E4) ∞ (fun y => orthogonalCLM (T y)) S) :
    IsOpen (S ∩ liftDomain s₀ T) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  exact Filter.inter_mem (hS.mem_nhds hz.1)
    (liftDomain_mem_nhds s₀ ((hT z hz.1).contMDiffAt (hS.mem_nhds hz.1)) hz.2)

end IndexTheory.Index.S00aSpinLift

#lint- only unusedArguments simpNF checkType synTaut
