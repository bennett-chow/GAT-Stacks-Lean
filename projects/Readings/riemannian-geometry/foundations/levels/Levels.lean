import DifferentialGeometry.Topology.Manifold.SubmersionFiber
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Regular fibers and their tangent spaces

This file uses the actual charted space of the regular fiber constructed by
Ziyang Qin, DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342,
and Mathlib c55e6e786f49471c72fbddbec5415808896aec1e. It proves that the
inclusion is a smooth embedding, identifies the image of its differential
with the kernel, and applies the test to the squared norm.
-/

noncomputable section
open Function Set Manifold Module
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry.Topology.Manifold

namespace LevelSets

section Algebra

variable {U V W : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [FiniteDimensional ℝ V]

theorem kernel_dimension {B : V →ₗ[ℝ] W} (hb : Surjective B) :
    finrank ℝ (LinearMap.ker B) = finrank ℝ V - finrank ℝ W := by
  have h := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hb, finrank_top] at h
  omega

theorem range_ker (A : U →ₗ[ℝ] V) (B : V →ₗ[ℝ] W)
    (ha : Injective A) (hb : Surjective B) (hz : ∀ u, B (A u) = 0)
    (hd : finrank ℝ U = finrank ℝ V - finrank ℝ W) :
    LinearMap.range A = LinearMap.ker B := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨u, rfl⟩
    exact hz u
  · rw [LinearMap.finrank_range_of_inj ha, kernel_dimension hb, hd]

end Algebra

section Regular

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  [I.Boundaryless] [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (f : M → N) (y : N) (hf : ContMDiff I J ∞ f)
  (hreg : ∀ x, f x = y → Surjective (mfderiv I J f x))

local notation "Fiber" => {x : M // f x = y}
local notation "Model" => (Fin (finrank ℝ E - finrank ℝ F) → ℝ)

theorem manifold :
    let _ := regularFiberChartedSpace f y hf hreg
    IsManifold 𝓘(ℝ, Model) ∞ Fiber :=
  regularFiberIsManifold f y hf hreg

theorem smooth_inclusion :
    let _ := regularFiberChartedSpace f y hf hreg
    ContMDiff 𝓘(ℝ, Model) I ∞ (Subtype.val : Fiber → M) :=
  contMDiff_regularFiberInclusion f y hf hreg

theorem smooth_into {G K P : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace K] [TopologicalSpace P] [ChartedSpace K P]
    {L : ModelWithCorners ℝ G K} (g : P → Fiber) :
    let _ := regularFiberChartedSpace f y hf hreg
    ContMDiff L 𝓘(ℝ, Model) ∞ g ↔ ContMDiff L I ∞ (Subtype.val ∘ g) :=
  contMDiff_regularFiber_iff f y hf hreg g

theorem tangent_injective (p : Fiber) :
    let _ := regularFiberChartedSpace f y hf hreg
    Injective (mfderiv 𝓘(ℝ, Model) I (Subtype.val : Fiber → M) p) :=
  mfderiv_regularFiberInclusion_injective f y hf hreg p

theorem embedded :
    let _ := regularFiberChartedSpace f y hf hreg
    IsSmoothEmbedding 𝓘(ℝ, Model) I ∞ (Subtype.val : Fiber → M) := by
  intro charts
  let _ : IsManifold 𝓘(ℝ, Model) ∞ Fiber := manifold f y hf hreg
  exact ⟨isImmersion_of_injective_mfderiv (by simp) (smooth_inclusion f y hf hreg)
    (tangent_injective f y hf hreg), Topology.IsEmbedding.subtypeVal⟩

theorem dimension (p : Fiber) :
    let _ := regularFiberChartedSpace f y hf hreg
    finrank ℝ (TangentSpace 𝓘(ℝ, Model) p) = finrank ℝ E - finrank ℝ F := by
  change finrank ℝ Model = _
  simp

theorem killed (p : Fiber) :
    let _ := regularFiberChartedSpace f y hf hreg
    ∀ u : TangentSpace 𝓘(ℝ, Model) p, mfderiv I J f p.val
      (mfderiv 𝓘(ℝ, Model) I (Subtype.val : Fiber → M) p u) = 0 := by
  intro charts
  let i : Fiber → M := Subtype.val
  have hi : ContMDiff 𝓘(ℝ, Model) I ∞ i := smooth_inclusion f y hf hreg
  have h := mfderiv_comp p ((hf (i p)).mdifferentiableAt (by simp))
    ((hi p).mdifferentiableAt (by simp))
  have he : f ∘ i = fun _ => y := funext fun x => x.property
  rw [he, mfderiv_const] at h
  intro u
  exact DFunLike.congr_fun h.symm u

theorem tangent_kernel (p : Fiber) :
    let _ := regularFiberChartedSpace f y hf hreg
    LinearMap.range (mfderiv 𝓘(ℝ, Model) I (Subtype.val : Fiber → M) p).toLinearMap =
      LinearMap.ker (mfderiv I J f p.val).toLinearMap := by
  intro charts
  exact range_ker _ _ (tangent_injective f y hf hreg p) (hreg p.val p.property)
    (killed f y hf hreg p) (dimension f y hf hreg p)

theorem lift_velocity (p : Fiber) (v : TangentSpace I p.val) :
    let _ := regularFiberChartedSpace f y hf hreg
    mfderiv I J f p.val v = 0 ↔
      ∃! u : TangentSpace 𝓘(ℝ, Model) p,
        mfderiv 𝓘(ℝ, Model) I (Subtype.val : Fiber → M) p u = v := by
  intro charts
  constructor
  · intro hv
    have hm : v ∈ LinearMap.ker (mfderiv I J f p.val).toLinearMap := hv
    rw [← tangent_kernel f y hf hreg p] at hm
    obtain ⟨u, hu⟩ := hm
    exact ⟨u, hu, fun _ hw => tangent_injective f y hf hreg p (hw.trans hu.symm)⟩
  · rintro ⟨u, rfl, _⟩
    exact killed f y hf hreg p u

end Regular

section Sphere

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem smooth_square : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun x : V => ‖x‖ ^ 2) :=
  (contDiff_norm_sq ℝ).contMDiff

theorem differential_square (x v : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ) (fun x : V => ‖x‖ ^ 2) x v = (2 : ℝ) * ⟪x, v⟫ := by
  rw [mfderiv_eq_fderiv, fderiv_norm_sq_apply]
  change (2 : ℕ) • ⟪x, v⟫ = _
  simp [two_smul, two_mul]

theorem unit_regular (x : V) (hx : ‖x‖ ^ 2 = 1) :
    Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ) (fun z : V => ‖z‖ ^ 2) x) := by
  intro b
  let c : ℝ := b
  refine ⟨(c / 2) • x, ?_⟩
  change mfderiv 𝓘(ℝ, V) 𝓘(ℝ) (fun z : V => ‖z‖ ^ 2) x ((c / 2) • x) = c
  rw [differential_square, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
  change (2 : ℝ) * (c / 2 * 1) = c
  ring

theorem unit_tangent [FiniteDimensional ℝ V] (p : {x : V // ‖x‖ ^ 2 = 1}) (v : V) :
    let _ := regularFiberChartedSpace (fun x : V => ‖x‖ ^ 2) 1 smooth_square unit_regular
    ⟪p.val, v⟫ = 0 ↔ ∃! u : TangentSpace 𝓘(ℝ, Fin (finrank ℝ V - finrank ℝ ℝ) → ℝ) p,
      mfderiv 𝓘(ℝ, Fin (finrank ℝ V - finrank ℝ ℝ) → ℝ) 𝓘(ℝ, V)
        (Subtype.val : {x : V // ‖x‖ ^ 2 = 1} → V) p u = v := by
  have h := lift_velocity (fun x : V => ‖x‖ ^ 2) 1 smooth_square unit_regular p v
  intro charts
  dsimp only at h
  rw [differential_square] at h
  refine Iff.trans ?_ h
  change ⟪p.val, v⟫ = 0 ↔ (2 : ℝ) * ⟪p.val, v⟫ = (0 : ℝ)
  simp

end Sphere

end LevelSets
