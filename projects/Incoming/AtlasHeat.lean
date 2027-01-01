/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted transport of terminal heat values through an atlas identification.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove

/-! # Terminal heat on the prescribed regular atlas

Use the same fixed diffeomorphism before and after evolving heat.
Pulling the equation back requires the metric identity only at proper times.
-/

noncomputable section

open Set Filter MeasureTheory Manifold Bundle
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology BoundedContinuousFunction
open private heat_restrict from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove

namespace MMPCheck

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V U : Type*} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace F V] [ChartedSpace F U]
    [IsManifold 𝓘(ℝ, F) ∞ V] [IsManifold 𝓘(ℝ, F) ∞ U]
    [T2Space V] [T2Space U] [SigmaCompactSpace V] [SigmaCompactSpace U]

local notation "II" => 𝓘(ℝ, F)

/-- The pullback solves the equation and takes the prescribed initial values. -/
theorem atlas_heat_pull {D : RealTimeInterval} {T : ℝ} (b : V ≃ₘ⟮II, II⟯ U)
    (S : SolutionOn (I := II) (M := V) D) (A : SolutionOn (I := II) (M := U) D)
    (h : ∀ t ∈ Ioo 0 T, S.family.metric t =
      Diffeomorph.pullbackMetricCross (A.family.metric t) b)
    {Q : ℝ → ℝ → (U →ᵇ ℝ) → U →ᵇ ℝ} (hQ : nativeDiscHeatEvolution A T Q) :
    nativeDiscHeatEvolution S T (fun s t f =>
      (Q s t (f.compContinuous ⟨b.symm, b.symm.continuous⟩)).compContinuous
        ⟨b, b.continuous⟩) := by
  intro s hs f
  let v := f.compContinuous (⟨b.symm, b.symm.continuous⟩ : C(U, V))
  obtain ⟨hu, he⟩ := hQ s hs v
  constructor
  · refine heat_restrict S A b b.isLocalDiffeomorph ?_ hu
    intro t ht x w z
    rw [h t ⟨hs.1.trans ht.1, ht.2⟩, Diffeomorph.pullbackMetricCross_inner]
  · ext x
    change Q s s v (b x) = f x
    rw [he]
    exact congrArg f (b.symm_apply_apply x)

/-- Existence and the terminal values of every bounded heat evolution on the
given atlas follow from those on the pullback. The rows are pushed forward
by the point map, keeping the same target labels. -/
theorem atlas_heat {D : RealTimeInterval} {T : ℝ} (b : V ≃ₘ⟮II, II⟯ U)
    (S : SolutionOn (I := II) (M := V) D) (A : SolutionOn (I := II) (M := U) D)
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace U] [BorelSpace U]
    (h : ∀ t ∈ Ioo 0 T, S.family.metric t =
      Diffeomorph.pullbackMetricCross (A.family.metric t) b)
    {N : Type*} (p : V → N) (ν : ℝ → N → Measure V)
    (hex : ∃ P, nativeDiscHeatEvolution S T P)
    (htr : ∀ P, nativeDiscHeatEvolution S T P → ∀ s ∈ Ioo 0 T, ∀ f : V →ᵇ ℝ,
      TendstoUniformly (fun t y => P s t f y)
        (fun y => ∫ x, f x ∂ν s (p y)) (𝓝[<] T)) :
    (∃ Q, nativeDiscHeatEvolution A T Q) ∧
    ∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T, ∀ f : U →ᵇ ℝ,
      TendstoUniformly (fun t y => Q s t f y)
        (fun y => ∫ x, f x ∂(ν s (p (b.symm y))).map b) (𝓝[<] T) := by
  constructor
  · obtain ⟨P, hP⟩ := hex
    refine ⟨_, atlas_heat_pull b.symm A S ?_ hP⟩
    intro t ht
    rw [h t ht, Diffeomorph.pullbackMetricCross_trans, b.symm_trans_self,
      Diffeomorph.pullbackMetricCross_refl]
  intro Q hQ s hs f
  let v := f.compContinuous (⟨b, b.continuous⟩ : C(V, U))
  have hv : v.compContinuous (⟨b.symm, b.symm.continuous⟩ : C(U, V)) = f := by
    ext x
    exact congrArg f (b.apply_symm_apply x)
  have hu := (htr _ (atlas_heat_pull b S A h hQ) s hs v).comp (b.symm : U → V)
  have he (y : U) : (∫ x, f x ∂(ν s (p (b.symm y))).map b) =
      ∫ x, v x ∂ν s (p (b.symm y)) :=
    integral_map b.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
  simp only [Function.comp_def, BoundedContinuousFunction.compContinuous_apply,
    ContinuousMap.coe_mk, hv, b.apply_symm_apply, he] at hu ⊢
  exact hu

end MMPCheck

end
