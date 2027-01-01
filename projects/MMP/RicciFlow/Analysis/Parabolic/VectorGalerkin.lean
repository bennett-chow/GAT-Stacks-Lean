/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.VectorAdjointForm
import RicciFlow.Geometry.Measure.VectorGalerkinMass
import DifferentialGeometry.Analysis.ODE.Existence.StateCoerciveMass

/-!
# Finite Galerkin evolution for the physical adjoint operator

The actual metric-volume mass and the actual connection/Ricci/scalar form
supply the finite system. Coercivity and coefficient bounds are derived
on compact regular time intervals, then the existing mass-ODE engine is
applied. The result is a weak equation against the finite trial space;
it does not assert a pointwise parabolic equation or a Galerkin-uniform bound.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
  {g : ℝ → SmoothRiemannianMetric I M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- The actual physical mass and adjoint form produce a finite Galerkin evolution. -/
theorem exists_vectorGalerkin_evolution
    (hg : MetricFamilySmoothOn D g) {T : ℝ} (hT : 0 < T)
    (hreg : Icc (0 : ℝ) T ⊆ D.regular)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) (v₀ : V) :
    ∃ γ : ℝ → V, γ 0 = v₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      ∀ t ∈ Ico (0 : ℝ) T, ∃ w : V,
        HasDerivWithinAt γ w (Ici (0 : ℝ)) t ∧
        ∀ v : V, vectorGalerkinMass (g t) J hJ w v +
          vectorAdjointForm (g t) J hJ (γ t) v = 0 := by
  let : CompleteSpace V := FiniteDimensional.complete ℝ V
  let G : MetricConnectionFamilyOn (I := I) (M := M) D :=
    ⟨g, fun t => LeviCivita (g t), fun t => LeviCivita_isMetricCompatible (g t)⟩
  let m : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun t => vectorGalerkinMass (g t) J hJ
  let a : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun t => vectorAdjointForm (g t) J hJ
  have hm : ContinuousOn m (Icc (0 : ℝ) T) :=
    vectorGalerkinMass_continuousOn (G := G) hg hreg J hJ
  have ha : ContinuousOn a (Icc (0 : ℝ) T) :=
    vectorAdjointForm_continuousOn hg hreg J hJ
  obtain ⟨c, hc, hcb⟩ := exists_pos_mul_norm_sq_le_vectorGalerkinMass
    (G := G) hg isCompact_Icc hreg J hJ hJi
  have hcoer : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V, c * ‖v‖ * ‖v‖ ≤ m t v v := by
    intro t ht v
    simpa only [pow_two, mul_assoc] using hcb t ht v
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  let L : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hL : ∀ t ∈ Icc (0 : ℝ) T, ‖-a t‖ ≤ (L : ℝ) := by
    intro t ht
    change ‖-a t‖ ≤ max C 0
    rw [norm_neg]
    exact (hC t ht).trans (le_max_left C 0)
  have hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (-a t) := by
    intro t ht
    exact (-a t).lipschitzWith.weaken (by exact_mod_cast hL t ht)
  have hcont : ∀ v : V, ContinuousOn (fun t => (-a t) v) (Icc (0 : ℝ) T) :=
    fun v => ha.neg.clm_apply continuousOn_const
  have hbound : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖(-a t) v‖ ≤ 0 + (L : ℝ) * ‖v‖ := by
    intro t ht v
    simpa only [zero_add] using
      ((-a t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hL t ht) (norm_nonneg v))
  obtain ⟨γ, hγ0, hγcont, hγderiv⟩ :=
    DifferentialGeometry.Analysis.ODE.coerciveMassODE_exists
      (mass := m) (resid := fun t => -a t) hT hc (le_refl 0)
      hm hcoer hlip hcont hbound v₀
  refine ⟨γ, hγ0, hγcont, ?_⟩
  intro t ht
  let hco : IsCoercive (m t) := ⟨c, hc, hcoer t ⟨ht.1, ht.2.le⟩⟩
  refine ⟨hco.sharpCLM ((-a t) (γ t)), hγderiv t ht, ?_⟩
  intro v
  have he := congrArg (fun f : V →L[ℝ] ℝ => f v)
    (hco.apply_sharp ((-a t) (γ t)))
  change m t (hco.sharpCLM ((-a t) (γ t))) v + a t (γ t) v = 0
  simpa only [IsCoercive.sharpCLM_apply, neg_apply, neg_add_cancel]
    using congrArg (fun x : ℝ => x + a t (γ t) v) he
end DifferentialGeometry.Analysis.Parabolic
end
