/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.DirichletEnergy

/-! # Compactly supported test fields and the weighted Dirichlet form

Both slots of the form use actual smooth tangent sections supported in the
given domain. Integration is over the ambient soliton with density `exp(f)`.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Test sections whose support is contained in a compact subset of the domain. -/
def dirichletTestFields (Ω : Set M) : Submodule ℝ Vec where
  carrier := {V | ∃ K : Set M, IsCompact K ∧ K ⊆ Ω ∧ ∀ x ∉ K, V x = 0}
  zero_mem' := ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩
  add_mem' := by
    rintro U V ⟨K, hK, hKO, hU⟩ ⟨J, hJ, hJO, hV⟩
    exact ⟨K ∪ J, hK.union hJ, union_subset hKO hJO, fun x hx => by
      change U x + V x = 0
      rw [hU x (fun h => hx (Or.inl h)), hV x (fun h => hx (Or.inr h)), add_zero]⟩
  smul_mem' := by
    rintro a V ⟨K, hK, hKO, hV⟩
    exact ⟨K, hK, hKO, fun x hx => by change a • V x = 0; rw [hV x hx, smul_zero]⟩

omit [SigmaCompactSpace M] in
theorem dirichletTestFields_hasCompactSupport {Ω : Set M} (V : dirichletTestFields Ω) :
    HasCompactSupport (V.val : (x : M) → TangentSpace I₄ x) := by
  obtain ⟨K, hK, _, hz⟩ := V.property
  exact HasCompactSupport.of_support_subset_isCompact hK fun x hx =>
    Classical.byContradiction fun hn => hx (hz x hn)

variable (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)

theorem integrable_mul_vectorDerivativePairing {a : M → ℝ} (ha : Continuous a)
    (U V : Vec) (hU : HasCompactSupport U) :
    Integrable (fun x => a x * vectorDerivativePairing g U V x)
      (riemannianVolumeMeasure I₄ M g) := by
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (ha.mul (vectorDerivativePairing_contMDiff g U V).continuous)
  apply HasCompactSupport.of_support_subset_isCompact hU
  intro x hx
  by_contra hn
  have he : ∀ᶠ y in 𝓝 x, U y = (0 : TangentSpace I₄ y) :=
    Filter.eventually_of_mem ((isClosed_tsupport U).isOpen_compl.mem_nhds hn)
      fun _ hy => image_eq_zero_of_notMem_tsupport hy
  have hz : (LeviCivita g) U x = 0 :=
    ((LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq U.mdifferentiableAt
      ((0 : Vec).mdifferentiableAt (x := x)) Filter.univ_mem he).trans
      (congrFun (LeviCivita g).zero x)
  exact hx (by simp [vectorDerivativePairing, hz])

theorem weighted_energy_integrable (U V : Vec) (hU : HasCompactSupport U) :
    Integrable (fun x => Real.exp (f x) * vectorDerivativePairing g U V x)
      (riemannianVolumeMeasure I₄ M g) :=
  integrable_mul_vectorDerivativePairing g (Real.continuous_exp.comp f.contMDiff.continuous) U V hU

theorem integrable_mul_vectorPairing {a : M → ℝ} (ha : Continuous a)
    (U V : Vec) (hV : HasCompactSupport V) :
    Integrable (fun x => a x * g.inner x (U x) (V x))
      (riemannianVolumeMeasure I₄ M g) := by
  apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (ha.mul (vectorPairing g U V).contMDiff.continuous)
  apply HasCompactSupport.of_support_subset_isCompact hV
  intro x hx
  by_contra hn
  apply hx
  change a x * g.inner x (U x) (V x) = 0
  have hxV : V x = (0 : TangentSpace I₄ x) := image_eq_zero_of_notMem_tsupport hn
  rw [hxV, map_zero, mul_zero]

theorem weighted_pairing_integrable (U V : Vec) (hV : HasCompactSupport V) :
    Integrable (fun x => Real.exp (f x) * g.inner x (U x) (V x))
      (riemannianVolumeMeasure I₄ M g) :=
  integrable_mul_vectorPairing g (Real.continuous_exp.comp f.contMDiff.continuous) U V hV

/-- The integral of the weighted covariant derivative pairing on test fields. -/
def vectorDirichletForm (Ω : Set M) :
    dirichletTestFields Ω →ₗ[ℝ] dirichletTestFields Ω →ₗ[ℝ] ℝ := by
  let b := fun U V : dirichletTestFields Ω =>
    ∫ x, Real.exp (f x) * vectorDerivativePairing g U.val V.val x ∂(riemannianVolumeMeasure I₄ M g)
  have hs (U V : dirichletTestFields Ω) : b U V = b V U := by
    apply integral_congr_ae
    exact .of_forall fun x => congrArg (Real.exp (f x) * ·)
      (Finset.sum_congr rfl fun i _ => g.symm x _ _)
  have hadd (U V W : dirichletTestFields Ω) : b (U + V) W = b U W + b V W := by
    rw [show b U W + b V W = _ from (integral_add
      (weighted_energy_integrable g f U.val W.val (dirichletTestFields_hasCompactSupport U))
      (weighted_energy_integrable g f V.val W.val (dirichletTestFields_hasCompactSupport V))).symm]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    have hc := (LeviCivita g).isCovariantDerivativeOnUniv.add
      (U.val.mdifferentiableAt (x := x)) (V.val.mdifferentiableAt (x := x))
    change Real.exp (f x) * vectorDerivativePairing g (U.val + V.val) W.val x = _
    simp only [vectorDerivativePairing, show (LeviCivita g) (U.val + V.val : Vec) x = _ from hc,
      add_apply, map_add, Finset.sum_add_distrib, mul_add]
  have hsmul (a : ℝ) (U W : dirichletTestFields Ω) : b (a • U) W = a • b U W := by
    calc
      b (a • U) W = ∫ x, a * (Real.exp (f x) * vectorDerivativePairing g U.val W.val x)
          ∂(riemannianVolumeMeasure I₄ M g) := by
        apply integral_congr_ae
        refine .of_forall fun x => ?_
        have hc := (LeviCivita g).isCovariantDerivativeOnUniv.smul_const a
          (U.val.mdifferentiableAt (x := x))
        change Real.exp (f x) * vectorDerivativePairing g (a • U.val) W.val x = _
        simp only [vectorDerivativePairing,
          show (LeviCivita g) (a • U.val : Vec) x = _ from hc, smul_apply, map_smul, smul_eq_mul,
          ← Finset.mul_sum]
        ring
      _ = _ := integral_const_mul _ _
  exact LinearMap.mk₂ ℝ b hadd hsmul
    (fun u v w => by rw [hs, hadd, hs v, hs w])
    (fun a u v => by rw [hs, hsmul, hs v])

@[simp] theorem vectorDirichletForm_apply (Ω : Set M) (U V : dirichletTestFields Ω) :
    vectorDirichletForm g f Ω U V =
      ∫ x, Real.exp (f x) * vectorDerivativePairing g U.val V.val x
        ∂(riemannianVolumeMeasure I₄ M g) := rfl

end BryantBlueprint
