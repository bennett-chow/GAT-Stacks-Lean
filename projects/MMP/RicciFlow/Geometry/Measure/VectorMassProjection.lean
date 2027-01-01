/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.VectorGalerkinMass
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Physical mass projection onto a finite smooth tangent core

The normal solution is constructed from the injective physical mass map to the algebraic dual.
The coefficient norm need not arise from an inner product. All identities use the actual
Riemannian metric and volume, with compact smooth integrability proved before splitting integrals.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem integrable_pair (g : SmoothRiemannianMetric I M)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) :
    Integrable (fun x => g.inner x (U x) (W x)) (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  apply (contMDiff_metric_inner g U W).continuous.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro hU fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact (g.inner x).map_zero₂ (W x)

private def pairingDual (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) : Module.Dual ℝ V where
  toFun v := ∫ x, g.inner x (U x) (J v x) ∂riemannianVolumeMeasure I M g
  map_add' u v := by
    simp only [J.map_add, ContMDiffSection.coe_add, Pi.add_apply, map_add]
    exact integral_add (integrable_pair g U (J u) hU) (integrable_pair g U (J v) hU)
  map_smul' a v := by
    simp only [J.map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, map_smul,
      smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul _ _

private theorem mass_injective (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) :
    Function.Injective (vectorGalerkinMass g J hJ).toBilinForm := by
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  by_contra hv0
  have hz : vectorGalerkinMass g J hJ v v = 0 :=
    congrArg (fun f : Module.Dual ℝ V => f v) hv
  exact (ne_of_gt (vectorGalerkinMass_pos g J hJ hJi hv0)) hz

/-- There is a unique coefficient solving the actual physical normal equations. -/
theorem existsUnique_vectorMassProjection (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) :
    ∃! p : V, ∀ v : V, vectorGalerkinMass g J hJ p v =
      ∫ x, g.inner x (U x) (J v x) ∂riemannianVolumeMeasure I M g := by
  have hi := mass_injective g J hJ hJi
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm).mp hi
  obtain ⟨p, hp⟩ := hs (pairingDual g J U hU)
  refine ⟨p, ?_, ?_⟩
  · intro v
    exact congrArg (fun f : Module.Dual ℝ V => f v) hp
  · intro q hq
    apply hi
    apply LinearMap.ext
    intro v
    exact (hq v).trans (congrArg (fun f : Module.Dual ℝ V => f v) hp).symm

/-- Coefficients of the physical mass projection onto an injective finite smooth core. -/
def vectorMassProjection (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) : V :=
  (existsUnique_vectorMassProjection g J hJ hJi U hU).exists.choose

/-- The constructed coefficients satisfy the physical normal equations. -/
theorem vectorMassProjection_normal (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) (v : V) :
    vectorGalerkinMass g J hJ (vectorMassProjection g J hJ hJi U hU) v =
      ∫ x, g.inner x (U x) (J v x) ∂riemannianVolumeMeasure I M g :=
  (existsUnique_vectorMassProjection g J hJ hJi U hU).exists.choose_spec v

/-- Any solution of the normal equations equals the constructed coefficients. -/
theorem vectorMassProjection_eq_of_normal (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) {q : V}
    (hq : ∀ v, vectorGalerkinMass g J hJ q v =
      ∫ x, g.inner x (U x) (J v x) ∂riemannianVolumeMeasure I M g) :
    q = vectorMassProjection g J hJ hJi U hU :=
  (existsUnique_vectorMassProjection g J hJ hJi U hU).unique hq
    (vectorMassProjection_normal g J hJ hJi U hU)

/-- Projection fixes every coefficient represented by the original core. -/
@[simp] theorem vectorMassProjection_on_range (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) (v : V) :
    vectorMassProjection g J hJ hJi (J v) (hJ v) = v :=
  (vectorMassProjection_eq_of_normal g J hJ hJi (J v) (hJ v) fun _ => rfl).symm

private theorem integral_residual_sq (g : SmoothRiemannianMetric I M)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x))
    (hW : HasCompactSupport (W : ∀ x, TangentSpace I x)) :
    (∫ x, g.inner x (U x - W x) (U x - W x) ∂riemannianVolumeMeasure I M g) =
      (∫ x, g.inner x (U x) (U x) ∂riemannianVolumeMeasure I M g) -
      2 * (∫ x, g.inner x (U x) (W x) ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (W x) (W x) ∂riemannianVolumeMeasure I M g := by
  have hUU := integrable_pair g U U hU
  have hUW := integrable_pair g U W hU
  have hWU := integrable_pair g W U hW
  have hWW := integrable_pair g W W hW
  have hs : (∫ x, g.inner x (W x) (U x) ∂riemannianVolumeMeasure I M g) =
      ∫ x, g.inner x (U x) (W x) ∂riemannianVolumeMeasure I M g :=
    integral_congr_ae (Eventually.of_forall fun x => g.symm x _ _)
  calc
    _ = ∫ x, (g.inner x (U x) (U x) - g.inner x (U x) (W x)) -
        (g.inner x (W x) (U x) - g.inner x (W x) (W x))
        ∂riemannianVolumeMeasure I M g := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [map_sub, sub_apply]
        ring
    _ = _ := by
      have hsplit := integral_sub (hUU.sub hUW) (hWU.sub hWW)
      simp only [Pi.sub_apply] at hsplit
      rw [hsplit, integral_sub hUU hUW, integral_sub hWU hWW, hs]
      ring

/-- The actual smooth residual is orthogonal to every finite core field. -/
theorem vectorMassProjection_orthogonal (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) (v : V) :
    (∫ x, g.inner x (U x - J (vectorMassProjection g J hJ hJi U hU) x) (J v x)
      ∂riemannianVolumeMeasure I M g) = 0 := by
  let p := vectorMassProjection g J hJ hJi U hU
  have hUj := integrable_pair g U (J v) hU
  have hPj := integrable_pair g (J p) (J v) (hJ p)
  simp only [map_sub, sub_apply]
  rw [integral_sub hUj hPj,
    ← vectorGalerkinMass_apply g J hJ p v, vectorMassProjection_normal]
  exact sub_self _

/-- Physical Pythagoras has coefficient one, independent of the arbitrary coefficient norm. -/
theorem vectorMassProjection_pythagoras (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) :
    (∫ x, g.inner x (U x) (U x) ∂riemannianVolumeMeasure I M g) =
      vectorGalerkinMass g J hJ (vectorMassProjection g J hJ hJi U hU)
        (vectorMassProjection g J hJ hJi U hU) +
      ∫ x, g.inner x (U x - J (vectorMassProjection g J hJ hJi U hU) x)
        (U x - J (vectorMassProjection g J hJ hJi U hU) x)
        ∂riemannianVolumeMeasure I M g := by
  rw [integral_residual_sq g U _ hU (hJ _),
    ← vectorMassProjection_normal g J hJ hJi U hU,
    ← vectorGalerkinMass_apply g J hJ]
  ring

/-- The projected core field minimizes actual physical squared residual mass. -/
theorem vectorMassProjection_best_approximation (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) (q : V) :
    (∫ x, g.inner x (U x - J (vectorMassProjection g J hJ hJi U hU) x)
      (U x - J (vectorMassProjection g J hJ hJi U hU) x)
      ∂riemannianVolumeMeasure I M g) ≤
    ∫ x, g.inner x (U x - J q x) (U x - J q x)
      ∂riemannianVolumeMeasure I M g := by
  let p := vectorMassProjection g J hJ hJi U hU
  let m := vectorGalerkinMass g J hJ
  have hs : m q p = m p q :=
    integral_congr_ae (Eventually.of_forall fun x => g.symm x _ _)
  have hn : 0 ≤ m (q - p) (q - p) :=
    integral_nonneg fun x => metric_inner_self_nonneg g x _
  have he : m (q - p) (q - p) = m q q - 2 * m p q + m p p := by
    simp only [map_sub, sub_apply]
    rw [hs]
    ring
  rw [he] at hn
  rw [integral_residual_sq g U _ hU (hJ _), integral_residual_sq g U _ hU (hJ _),
    ← vectorMassProjection_normal g J hJ hJi U hU,
    ← vectorMassProjection_normal g J hJ hJi U hU,
    ← vectorGalerkinMass_apply g J hJ, ← vectorGalerkinMass_apply g J hJ]
  dsimp only [m, p] at hn
  linarith

/-- The physical mass of the projected field is bounded by the physical mass of the input. -/
theorem vectorMassProjection_mass_le (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) :
    vectorGalerkinMass g J hJ (vectorMassProjection g J hJ hJi U hU)
      (vectorMassProjection g J hJ hJi U hU) ≤
      ∫ x, g.inner x (U x) (U x) ∂riemannianVolumeMeasure I M g := by
  rw [vectorMassProjection_pythagoras g J hJ hJi U hU]
  exact le_add_of_nonneg_right (integral_nonneg fun x => metric_inner_self_nonneg g x _)

end DifferentialGeometry.Integral.Measure
end
