/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.VectorProjection

/-!
# Canonical finite vector evolution and stability

The equation uses the actual reversed Ricci metric, physical mass and adjoint forms. Uniqueness
is restricted to the closed time slab. Derivatives are required only before its final endpoint.
Compact-slab coercivity controls each fixed trial's coefficient norm; physical difference estimates
have constants independent of trial dimension. No infinite-dimensional PDE limit is asserted.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
variable (S : SolutionOn (I := I) (M := M) D)
  (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))

/-- A real-time coefficient path satisfying the actual reversed finite equation on the slab.
    Continuity includes both endpoints; the final endpoint has no derivative obligation. -/
def IsReversedVectorGalerkinOn (c T : ℝ) (γ : ℝ → V) : Prop :=
  ContinuousOn γ (Icc (0 : ℝ) T) ∧
  ∀ t ∈ Ico (0 : ℝ) T, ∃ w : V,
    HasDerivWithinAt γ w (Ici (0 : ℝ)) t ∧
    ∀ z : V, vectorGalerkinMass (S.family.metric (c - t)) J hJ w z +
      vectorAdjointForm (S.family.metric (c - t)) J hJ (γ t) z = 0

variable {S J hJ} {c T B : ℝ} {γ δ : ℝ → V}

/-- Sums of actual finite solutions are actual finite solutions. -/
theorem IsReversedVectorGalerkinOn.add
    (hγ : IsReversedVectorGalerkinOn S J hJ c T γ)
    (hδ : IsReversedVectorGalerkinOn S J hJ c T δ) :
    IsReversedVectorGalerkinOn S J hJ c T (fun t => γ t + δ t) := by
  refine ⟨hγ.1.add hδ.1, ?_⟩
  intro t ht
  obtain ⟨w, hw, hmw⟩ := hγ.2 t ht
  obtain ⟨z, hz, hmz⟩ := hδ.2 t ht
  refine ⟨w + z, hw.add hz, ?_⟩
  intro v
  simp only [map_add, add_apply]
  linarith [hmw v, hmz v]

/-- Differences of actual finite solutions satisfy the same homogeneous physical equation. -/
theorem IsReversedVectorGalerkinOn.sub
    (hγ : IsReversedVectorGalerkinOn S J hJ c T γ)
    (hδ : IsReversedVectorGalerkinOn S J hJ c T δ) :
    IsReversedVectorGalerkinOn S J hJ c T (fun t => γ t - δ t) := by
  refine ⟨hγ.1.sub hδ.1, ?_⟩
  intro t ht
  obtain ⟨w, hw, hmw⟩ := hγ.2 t ht
  obtain ⟨z, hz, hmz⟩ := hδ.2 t ht
  refine ⟨w - z, hw.sub hz, ?_⟩
  intro v
  simp only [map_sub, sub_apply]
  linarith [hmw v, hmz v]

/-- Real scalar multiples preserve the actual finite solution equation. -/
theorem IsReversedVectorGalerkinOn.smul (a : ℝ)
    (hγ : IsReversedVectorGalerkinOn S J hJ c T γ) :
    IsReversedVectorGalerkinOn S J hJ c T (fun t => a • γ t) := by
  refine ⟨continuousOn_const.smul hγ.1, ?_⟩
  intro t ht
  obtain ⟨w, hw, hmw⟩ := hγ.2 t ht
  refine ⟨a • w, HasDerivWithinAt.const_smul a hw, ?_⟩
  intro v
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_add, hmw v, mul_zero]

/-- Actual continuous finite solutions with the same initial coefficient agree on the closed slab.
    Their arbitrary extensions outside that slab are not compared. -/
theorem reversed_vectorGalerkin_eqOn_of_initial_eq (hS : IsSolutionOn S)
    (hJi : Function.Injective J)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (hγ : IsReversedVectorGalerkinOn S J hJ c T γ)
    (hδ : IsReversedVectorGalerkinOn S J hJ c T δ) (h0 : γ 0 = δ 0) :
    EqOn γ δ (Icc (0 : ℝ) T) := by
  have hdiff := hγ.sub hδ
  have hb := reversed_vectorGalerkin_mass_bound S hS J hJ hreg
    (fun t => γ t - δ t) hdiff.1 hdiff.2 hscalar
  intro t ht
  by_contra hn
  have hp := vectorGalerkinMass_pos (S.family.metric (c - t)) J hJ hJi (sub_ne_zero.mpr hn)
  have hz : vectorGalerkinMass (S.family.metric (c - t)) J hJ
      (γ t - δ t) (γ t - δ t) ≤ 0 := by
    simpa only [h0, sub_self, map_zero, zero_apply, zero_mul] using hb t ht
  exact (not_lt_of_ge hz) hp

/-- Difference estimates for any two actual solutions initialized by the canonical projections.
    The physical constants depend only on the common scalar bound and elapsed time. -/
theorem IsReversedVectorGalerkinOn.difference_bounds (hS : IsSolutionOn S)
    (hJi : Function.Injective J) (hT : 0 ≤ T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (hγ : IsReversedVectorGalerkinOn S J hJ c T γ)
    (hδ : IsReversedVectorGalerkinOn S J hJ c T δ)
    (u v : TensorL2 1 0 (S.family.metric c))
    (hγ0 : γ 0 = vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi u)
    (hδ0 : δ 0 = vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi v) :
    (∀ t ∈ Icc (0 : ℝ) T,
      vectorGalerkinMass (S.family.metric (c - t)) J hJ
        (γ t - δ t) (γ t - δ t) ≤ ‖u - v‖ ^ 2 * Real.exp (B * t)) ∧
    IntervalIntegrable (fun t => vectorDirichletForm (S.family.metric (c - t)) J hJ
      (γ t - δ t) (γ t - δ t)) volume 0 T ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      2 * (∫ s in (0 : ℝ)..t, vectorDirichletForm (S.family.metric (c - s)) J hJ
        (γ s - δ s) (γ s - δ s)) ≤
      ‖u - v‖ ^ 2 * (1 + max B 0 * t * Real.exp (max B 0 * t)) := by
  have hd := hγ.sub hδ
  have hm := reversed_vectorGalerkin_mass_bound S hS J hJ hreg
    (fun t => γ t - δ t) hd.1 hd.2 hscalar
  obtain ⟨hi, he⟩ := reversed_vectorGalerkin_integrated_energy_bound S hS J hJ hT hreg
    (fun t => γ t - δ t) hd.1 hd.2 hscalar
  have hp : vectorGalerkinMass (S.family.metric c) J hJ
      (γ 0 - δ 0) (γ 0 - δ 0) ≤ ‖u - v‖ ^ 2 := by
    rw [hγ0, hδ0, ← map_sub]
    exact vectorL2ProjectionCoeff_mass_le (S.family.metric c) J hJ hJi (u - v)
  refine ⟨?_, hi, ?_⟩
  · intro t ht
    exact (hm t ht).trans (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
  · intro t ht
    exact (he t ht).trans (mul_le_mul_of_nonneg_right hp (by
      have ht0 : 0 ≤ t := ht.1
      positivity))

variable (S J hJ) (hS : IsSolutionOn S) (hJi : Function.Injective J)
  (hT : 0 < T) (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
  (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
    -B ≤ metricScalarAt (S.family.metric (c - t)) x)

/-- A real-time lift of the canonical finite evolution, initialized by native completed projection.
    Its values on the closed slab are unique; its extension outside the slab is immaterial. -/
def vectorGalerkinPath (u : TensorL2 1 0 (S.family.metric c)) : ℝ → V :=
  (exists_reversed_vectorGalerkin_from_completed_initial_norm
    S hS J hJ hJi hT hreg hscalar u).choose

/-- The canonical real-time lift has exactly the native projected initial coefficient. -/
theorem vectorGalerkinPath_initial (u : TensorL2 1 0 (S.family.metric c)) :
    vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u 0 =
      vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi u :=
  (exists_reversed_vectorGalerkin_from_completed_initial_norm
    S hS J hJ hJi hT hreg hscalar u).choose_spec.1

/-- The canonical real-time lift solves the actual physical finite equation. -/
theorem vectorGalerkinPath_isSolution (u : TensorL2 1 0 (S.family.metric c)) :
    IsReversedVectorGalerkinOn S J hJ c T
      (vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u) := by
  have h := (exists_reversed_vectorGalerkin_from_completed_initial_norm
    S hS J hJ hJi hT hreg hscalar u).choose_spec
  exact ⟨h.2.1, h.2.2.1⟩

/-- Compact-slab native coercivity gives a time-uniform coefficient bound for each fixed trial. -/
theorem vectorGalerkinPath_exists_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TensorL2 1 0 (S.family.metric c),
      ∀ t ∈ Icc (0 : ℝ) T,
        ‖vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u t‖ ≤ C * ‖u‖ := by
  have hcompact : IsCompact ((fun t : ℝ => c - t) '' Icc (0 : ℝ) T) :=
    isCompact_Icc.image (continuous_const.sub continuous_id)
  obtain ⟨α, hα, hcoercive⟩ := exists_pos_mul_norm_sq_le_vectorGalerkinMass
    (G := S.family) hS.smoothMetric hcompact (by
      rintro _ ⟨t, ht, rfl⟩
      exact hreg t ht) J hJ hJi
  let C := Real.sqrt (Real.exp (max B 0 * T) / α)
  have hC : 0 < C := Real.sqrt_pos.2 (div_pos (Real.exp_pos _) hα)
  have hCsq : C ^ 2 = Real.exp (max B 0 * T) / α :=
    Real.sq_sqrt (div_pos (Real.exp_pos _) hα).le
  refine ⟨C, hC, ?_⟩
  intro u t ht
  have hc := hcoercive (c - t) ⟨t, ht, rfl⟩
    (vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u t)
  have hm := (exists_reversed_vectorGalerkin_from_completed_initial_norm
    S hS J hJ hJi hT hreg hscalar u).choose_spec.2.2.2.1 t ht
  have he : Real.exp (B * t) ≤ Real.exp (max B 0 * T) := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_max_left B 0) ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 (le_max_right B 0))
  have hb := hc.trans (hm.trans (mul_le_mul_of_nonneg_left he (sq_nonneg ‖u‖)))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mp
  rw [mul_pow, hCsq, div_mul_eq_mul_div]
  apply (le_div_iff₀ hα).2
  nlinarith [hb]

/-- Any actual solution with the canonical initial coefficient agrees with the canonical lift. -/
theorem vectorGalerkinPath_eqOn (u : TensorL2 1 0 (S.family.metric c))
    (hγ : IsReversedVectorGalerkinOn S J hJ c T γ)
    (hγ0 : γ 0 = vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi u) :
    EqOn γ (vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u) (Icc (0 : ℝ) T) :=
  reversed_vectorGalerkin_eqOn_of_initial_eq hS hJi hreg hscalar hγ
    (vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar u)
    (hγ0.trans (vectorGalerkinPath_initial S J hJ hS hJi hT hreg hscalar u).symm)

/-- Completed inputs with the same native projection have identical finite evolution on the slab. -/
theorem vectorGalerkinPath_eqOn_of_projection_eq (u v : TensorL2 1 0 (S.family.metric c))
    (hp : vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi u =
      vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi v) :
    EqOn (vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u)
      (vectorGalerkinPath S J hJ hS hJi hT hreg hscalar v) (Icc (0 : ℝ) T) := by
  apply vectorGalerkinPath_eqOn S J hJ hS hJi hT hreg hscalar v
    (vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar u)
  exact (vectorGalerkinPath_initial S J hJ hS hJi hT hreg hscalar u).trans hp

private def vectorGalerkinEvolutionLinear (t : Icc (0 : ℝ) T) :
    TensorL2 1 0 (S.family.metric c) →ₗ[ℝ] V where
  toFun u := vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u t
  map_add' u v := by
    have hsol := (vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar u).add
      (vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar v)
    have h0 : vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u 0 +
        vectorGalerkinPath S J hJ hS hJi hT hreg hscalar v 0 =
        vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi (u + v) := by
      rw [vectorGalerkinPath_initial, vectorGalerkinPath_initial, map_add]
    exact (vectorGalerkinPath_eqOn S J hJ hS hJi hT hreg hscalar (u + v)
      hsol h0 t.property).symm
  map_smul' a u := by
    have hsol := (vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar u).smul a
    have h0 : a • vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u 0 =
        vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi (a • u) := by
      rw [vectorGalerkinPath_initial, map_smul]
    exact (vectorGalerkinPath_eqOn S J hJ hS hJi hT hreg hscalar (a • u)
      hsol h0 t.property).symm

/-- The canonical continuous linear finite evolution at a time in the closed reversed slab. -/
def vectorGalerkinEvolution (t : Icc (0 : ℝ) T) :
    TensorL2 1 0 (S.family.metric c) →L[ℝ] V :=
  (vectorGalerkinEvolutionLinear S J hJ hS hJi hT hreg hscalar t).mkContinuousOfExistsBound
    (by
      obtain ⟨C, _, hC⟩ := vectorGalerkinPath_exists_uniform_bound S J hJ hS hJi hT hreg hscalar
      exact ⟨C, fun u => hC u t t.property⟩)

/-- The continuous linear evolution agrees exactly with its genuine real-time solution lift. -/
theorem vectorGalerkinEvolution_apply (t : Icc (0 : ℝ) T)
    (u : TensorL2 1 0 (S.family.metric c)) :
    vectorGalerkinEvolution S J hJ hS hJi hT hreg hscalar t u =
      vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u t := rfl

/-- At the initial endpoint the evolution operator is exactly the native projection coefficient. -/
theorem vectorGalerkinEvolution_initial :
    vectorGalerkinEvolution S J hJ hS hJi hT hreg hscalar ⟨0, le_rfl, hT.le⟩ =
      vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi := by
  ext u
  exact vectorGalerkinPath_initial S J hJ hS hJi hT hreg hscalar u

/-- One coefficient Lipschitz constant controls all times for a fixed compact smooth trial. -/
theorem vectorGalerkinEvolution_exists_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : Icc (0 : ℝ) T) (u v : TensorL2 1 0 (S.family.metric c)),
      ‖vectorGalerkinEvolution S J hJ hS hJi hT hreg hscalar t u -
        vectorGalerkinEvolution S J hJ hS hJi hT hreg hscalar t v‖ ≤ C * ‖u - v‖ := by
  obtain ⟨C, hC, hb⟩ := vectorGalerkinPath_exists_uniform_bound S J hJ hS hJi hT hreg hscalar
  refine ⟨C, hC, ?_⟩
  intro t u v
  rw [← map_sub, vectorGalerkinEvolution_apply]
  exact hb (u - v) t t.property

/-- Canonical evolution differences obey native physical mass and integrated gradient estimates. -/
theorem vectorGalerkinPath_difference_bounds (u v : TensorL2 1 0 (S.family.metric c)) :
    let F := vectorGalerkinPath S J hJ hS hJi hT hreg hscalar
    (∀ t ∈ Icc (0 : ℝ) T,
      vectorGalerkinMass (S.family.metric (c - t)) J hJ
        (F u t - F v t) (F u t - F v t) ≤ ‖u - v‖ ^ 2 * Real.exp (B * t)) ∧
    IntervalIntegrable (fun t => vectorDirichletForm (S.family.metric (c - t)) J hJ
      (F u t - F v t) (F u t - F v t)) volume 0 T ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      2 * (∫ s in (0 : ℝ)..t, vectorDirichletForm (S.family.metric (c - s)) J hJ
        (F u s - F v s) (F u s - F v s)) ≤
      ‖u - v‖ ^ 2 * (1 + max B 0 * t * Real.exp (max B 0 * t)) :=
  IsReversedVectorGalerkinOn.difference_bounds hS hJi hT.le hreg hscalar
    (vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar u)
    (vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar v) u v
    (vectorGalerkinPath_initial S J hJ hS hJi hT hreg hscalar u)
    (vectorGalerkinPath_initial S J hJ hS hJi hT hreg hscalar v)

variable {W : ℕ → Type*} [∀ n, NormedAddCommGroup (W n)]
  [∀ n, InnerProductSpace ℝ (W n)] [∀ n, FiniteDimensional ℝ (W n)]

/-- Arbitrary trial families share the physical difference constants; only coefficient constants
    may vary with the trial. No nesting, density, or comparison across trial masses is used. -/
theorem vectorGalerkinEvolution_family_bounds
    (J : ∀ n, W n →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hJi : ∀ n, Function.Injective (J n)) :
    let F := fun n => vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar
    let A := fun n => vectorGalerkinEvolution S (J n) (hJ n) hS (hJi n) hT hreg hscalar
    (∃ C : ℕ → ℝ, ∀ n, 0 < C n ∧
      ∀ (t : Icc (0 : ℝ) T) (u v : TensorL2 1 0 (S.family.metric c)),
        ‖A n t u - A n t v‖ ≤ C n * ‖u - v‖) ∧
    ∀ n (u v : TensorL2 1 0 (S.family.metric c)),
      (∀ t ∈ Icc (0 : ℝ) T,
        vectorGalerkinMass (S.family.metric (c - t)) (J n) (hJ n)
          (F n u t - F n v t) (F n u t - F n v t) ≤ ‖u - v‖ ^ 2 * Real.exp (B * t)) ∧
      IntervalIntegrable (fun t => vectorDirichletForm (S.family.metric (c - t)) (J n) (hJ n)
        (F n u t - F n v t) (F n u t - F n v t)) volume 0 T ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        2 * (∫ s in (0 : ℝ)..t, vectorDirichletForm (S.family.metric (c - s)) (J n) (hJ n)
          (F n u s - F n v s) (F n u s - F n v s)) ≤
        ‖u - v‖ ^ 2 * (1 + max B 0 * t * Real.exp (max B 0 * t)) := by
  dsimp only
  refine ⟨?_, fun n u v =>
    vectorGalerkinPath_difference_bounds S (J n) (hJ n) hS (hJi n) hT hreg hscalar u v⟩
  choose C hC hb using fun n =>
    vectorGalerkinEvolution_exists_uniform_bound S (J n) (hJ n) hS (hJi n) hT hreg hscalar
  exact ⟨C, fun n => ⟨hC n, hb n⟩⟩

end DifferentialGeometry.PDE.RicciFlow
end
