/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.VectorCountableCore
import RicciFlow.Analysis.Integration.L2.VectorProjectionConvergence
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinStability

/-!
# Canonical finite vector Galerkin families from native geometry

A single dense family of actual compact smooth trials supports the native finite evolutions for
all completed initial inputs. Initial reconstructions converge in the fixed initial metric.
Physical evolution estimates have common constants; coefficient bounds may depend on the trial.
No positive-time convergence or infinite-dimensional PDE limit is asserted.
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
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section Trial
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {D : RealTimeInterval}
  (S : SolutionOn (I := I) (M := M) D)
  (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))

/-- The actual zero coefficient path solves the homogeneous physical finite equation. -/
theorem IsReversedVectorGalerkinOn.zero (c T : ℝ) :
    IsReversedVectorGalerkinOn S J hJ c T (fun _ => 0) := by
  refine ⟨continuousOn_const, ?_⟩
  intro t _
  refine ⟨0, hasDerivWithinAt_const t (Ici (0 : ℝ)) 0, ?_⟩
  intro z
  simp only [map_zero, zero_apply, add_zero]

variable (hS : IsSolutionOn S) (hJi : Function.Injective J) {c T B : ℝ}
  (hT : 0 < T) (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
  (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
    -B ≤ metricScalarAt (S.family.metric (c - t)) x)

/-- Canonical zero-data lifts vanish on the closed slab; their off-slab values are immaterial. -/
theorem vectorGalerkinPath_zero :
    EqOn (vectorGalerkinPath S J hJ hS hJi hT hreg hscalar 0) (fun _ => 0)
      (Icc (0 : ℝ) T) := by
  have he := vectorGalerkinPath_eqOn S J hJ hS hJi hT hreg hscalar 0
    (IsReversedVectorGalerkinOn.zero S J hJ c T)
    (by exact (map_zero (vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi)).symm)
  intro t ht
  exact (he ht).symm

/-- Absolute physical bounds follow by comparing the actual solution with the actual zero path.
    Interval integrability precedes the physical gradient integral estimate. -/
theorem vectorGalerkinPath_energy_bounds (u : TensorL2 1 0 (S.family.metric c)) :
    let F := vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u
    (∀ t ∈ Icc (0 : ℝ) T,
      vectorGalerkinMass (S.family.metric (c - t)) J hJ (F t) (F t) ≤
        ‖u‖ ^ 2 * Real.exp (B * t)) ∧
    IntervalIntegrable (fun t =>
      vectorDirichletForm (S.family.metric (c - t)) J hJ (F t) (F t)) volume 0 T ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      2 * (∫ τ in (0 : ℝ)..t,
        vectorDirichletForm (S.family.metric (c - τ)) J hJ (F τ) (F τ)) ≤
          ‖u‖ ^ 2 * (1 + max B 0 * t * Real.exp (max B 0 * t)) := by
  simpa only [sub_zero] using IsReversedVectorGalerkinOn.difference_bounds hS hJi hT.le
    hreg hscalar (vectorGalerkinPath_isSolution S J hJ hS hJi hT hreg hscalar u)
    (IsReversedVectorGalerkinOn.zero S J hJ c T) u 0
    (vectorGalerkinPath_initial S J hJ hS hJi hT hreg hscalar u)
    (by exact (map_zero (vectorL2ProjectionCoeff (S.family.metric c) J hJ hJi)).symm)
end Trial

private def familyProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T B : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (s : ℕ → SmoothCcTensor (S.family.metric c) 1 0)
    (J : ∀ n, vectorCountableSpan (S.family.metric c) s n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hJi : ∀ n, Function.Injective (J n)) : Prop :=
  let K := fun n => vectorCoreToL2 (S.family.metric c) (J n) (hJ n)
  let P := fun n => vectorL2Projection (S.family.metric c) (J n) (hJ n)
  let p := fun n => vectorL2ProjectionCoeff (S.family.metric c) (J n) (hJ n) (hJi n)
  let F := fun n => vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar
  let A := fun n => vectorGalerkinEvolution S (J n) (hJ n) hS (hJi n) hT hreg hscalar
  let R := fun n u => K n (F n u 0)
  DenseRange (fun n => (s n : TensorL2 1 0 (S.family.metric c))) ∧
  (∀ n (v : vectorCountableSpan (S.family.metric c) s n), K n v = v.val) ∧
  (∀ n (v w : vectorCountableSpan (S.family.metric c) s n),
    vectorGalerkinMass (S.family.metric c) (J n) (hJ n) v w = ⟪v, w⟫_ℝ) ∧
  (∀ n, (K n).range = vectorCountableSpan (S.family.metric c) s n) ∧
  Monotone (fun n => (K n).range) ∧
  Dense (⋃ n, ((K n).range : Set (TensorL2 1 0 (S.family.metric c)))) ∧
  (∀ n (u : TensorL2 1 0 (S.family.metric c)),
    F n u 0 = p n u ∧ IsReversedVectorGalerkinOn S (J n) (hJ n) c T (F n u)) ∧
  (∀ n (t : Icc (0 : ℝ) T) (u : TensorL2 1 0 (S.family.metric c)), A n t u = F n u t) ∧
  (∀ n, A n ⟨0, le_rfl, hT.le⟩ = p n) ∧
  (∀ n (u : TensorL2 1 0 (S.family.metric c)) (γ : ℝ → vectorCountableSpan (S.family.metric c) s n),
    IsReversedVectorGalerkinOn S (J n) (hJ n) c T γ → γ 0 = p n u →
      EqOn γ (F n u) (Icc (0 : ℝ) T)) ∧
  (∀ n (u v : TensorL2 1 0 (S.family.metric c)), p n u = p n v →
    EqOn (F n u) (F n v) (Icc (0 : ℝ) T)) ∧
  (∀ n, EqOn (F n 0) (fun _ => 0) (Icc (0 : ℝ) T)) ∧
  (∀ n (u : TensorL2 1 0 (S.family.metric c)), R n u = P n u) ∧
  (∀ n (u : TensorL2 1 0 (S.family.metric c)) (v : vectorCountableSpan (S.family.metric c) s n),
    vectorGalerkinMass (S.family.metric c) (J n) (hJ n) (F n u 0) v = ⟪u, K n v⟫_ℝ ∧
    ⟪u - R n u, K n v⟫_ℝ = 0) ∧
  (∀ n (u : TensorL2 1 0 (S.family.metric c)),
    ‖u‖ ^ 2 = vectorGalerkinMass (S.family.metric c) (J n) (hJ n) (F n u 0) (F n u 0) +
      ‖u - R n u‖ ^ 2) ∧
  (∀ n (v : vectorCountableSpan (S.family.metric c) s n), p n (K n v) = v ∧ P n (K n v) = K n v) ∧
  (∀ (i j : ℕ), i ≤ j → ∀ u : TensorL2 1 0 (S.family.metric c),
    P j (P i u) = P i u ∧ P i (P j u) = P i u ∧
    ‖u - P j u‖ ≤ ‖u - P i u‖) ∧
  (∀ u : TensorL2 1 0 (S.family.metric c),
    Tendsto (fun n => R n u) atTop (𝓝 u) ∧
    Tendsto (fun n => ‖u - R n u‖) atTop (𝓝 0) ∧
    Tendsto (fun n => vectorGalerkinMass (S.family.metric c) (J n) (hJ n)
      (F n u 0) (F n u 0)) atTop (𝓝 (‖u‖ ^ 2))) ∧
  (∃ C : ℕ → ℝ, ∀ n, 0 < C n ∧
    ∀ (t : Icc (0 : ℝ) T) (u v : TensorL2 1 0 (S.family.metric c)),
      ‖A n t u - A n t v‖ ≤ C n * ‖u - v‖) ∧
  (∀ n (u v : TensorL2 1 0 (S.family.metric c)),
    (∀ t ∈ Icc (0 : ℝ) T,
      vectorGalerkinMass (S.family.metric (c - t)) (J n) (hJ n)
        (F n u t - F n v t) (F n u t - F n v t) ≤
          ‖u - v‖ ^ 2 * Real.exp (B * t)) ∧
    IntervalIntegrable (fun t => vectorDirichletForm (S.family.metric (c - t)) (J n) (hJ n)
      (F n u t - F n v t) (F n u t - F n v t)) volume 0 T ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      2 * (∫ τ in (0 : ℝ)..t,
        vectorDirichletForm (S.family.metric (c - τ)) (J n) (hJ n)
          (F n u τ - F n v τ) (F n u τ - F n v τ)) ≤
        ‖u - v‖ ^ 2 * (1 + max B 0 * t * Real.exp (max B 0 * t))) ∧
  ∀ n (u : TensorL2 1 0 (S.family.metric c)),
    (∀ t ∈ Icc (0 : ℝ) T,
      vectorGalerkinMass (S.family.metric (c - t)) (J n) (hJ n) (F n u t) (F n u t) ≤
        ‖u‖ ^ 2 * Real.exp (B * t)) ∧
    IntervalIntegrable (fun t =>
      vectorDirichletForm (S.family.metric (c - t)) (J n) (hJ n) (F n u t) (F n u t))
      volume 0 T ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      2 * (∫ τ in (0 : ℝ)..t,
        vectorDirichletForm (S.family.metric (c - τ)) (J n) (hJ n) (F n u τ) (F n u τ)) ≤
          ‖u‖ ^ 2 * (1 + max B 0 * t * Real.exp (max B 0 * t))

private theorem familyProperties_of_dense {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T B : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (s : ℕ → SmoothCcTensor (S.family.metric c) 1 0)
    (J : ∀ n, vectorCountableSpan (S.family.metric c) s n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hJi : ∀ n, Function.Injective (J n))
    (hs : DenseRange (fun n => (s n : TensorL2 1 0 (S.family.metric c))))
    (hK : ∀ n (v : vectorCountableSpan (S.family.metric c) s n),
      vectorCoreToL2 (S.family.metric c) (J n) (hJ n) v = v.val)
    (hnest : Monotone (fun n => Set.range (vectorCoreToL2 (S.family.metric c) (J n) (hJ n))))
    (hdense : Dense (⋃ n, Set.range (vectorCoreToL2 (S.family.metric c) (J n) (hJ n)))) :
    familyProperties S hS hT hreg hscalar s J hJ hJi := by
  have hr (n : ℕ) : (vectorCoreToL2 (S.family.metric c) (J n) (hJ n)).range =
      vectorCountableSpan (S.family.metric c) s n := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      change vectorCoreToL2 (S.family.metric c) (J n) (hJ n) v ∈
        vectorCountableSpan (S.family.metric c) s n
      rw [hK]
      exact v.property
    · intro hz
      exact ⟨⟨z, hz⟩, hK n ⟨z, hz⟩⟩
  have hm (n : ℕ) (v w : vectorCountableSpan (S.family.metric c) s n) :
      vectorGalerkinMass (S.family.metric c) (J n) (hJ n) v w = ⟪v, w⟫_ℝ := by
    rw [← inner_vectorCoreToL2 (S.family.metric c) (J n) (hJ n), hK, hK]
    rfl
  have hn : Monotone (fun n => (vectorCoreToL2 (S.family.metric c) (J n) (hJ n)).range) := by
    intro i j hij
    exact hnest hij
  have hd : Dense (⋃ n, ((vectorCoreToL2 (S.family.metric c) (J n) (hJ n)).range :
      Set (TensorL2 1 0 (S.family.metric c)))) := hdense
  have hnext (n : ℕ) : (vectorCoreToL2 (S.family.metric c) (J n) (hJ n)).range ≤
      (vectorCoreToL2 (S.family.metric c) (J (n + 1)) (hJ (n + 1))).range :=
    hn (Nat.le_succ n)
  have hR (n : ℕ) (u : TensorL2 1 0 (S.family.metric c)) :
      vectorCoreToL2 (S.family.metric c) (J n) (hJ n)
        (vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar u 0) =
      vectorL2Projection (S.family.metric c) (J n) (hJ n) u := by
    rw [vectorGalerkinPath_initial, ← vectorL2Projection_eq_core]
  dsimp only [familyProperties]
  refine ⟨hs, hK, hm, hr, hn, hd, ?_, ?_, ?_, ?_, ?_, ?_, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n u
    exact ⟨vectorGalerkinPath_initial S (J n) (hJ n) hS (hJi n) hT hreg hscalar u,
      vectorGalerkinPath_isSolution S (J n) (hJ n) hS (hJi n) hT hreg hscalar u⟩
  · exact fun n => vectorGalerkinEvolution_apply S (J n) (hJ n) hS (hJi n) hT hreg hscalar
  · exact fun n => vectorGalerkinEvolution_initial S (J n) (hJ n) hS (hJi n) hT hreg hscalar
  · intro n u γ hγ h0
    exact vectorGalerkinPath_eqOn S (J n) (hJ n) hS (hJi n) hT hreg hscalar u hγ h0
  · exact fun n =>
      vectorGalerkinPath_eqOn_of_projection_eq S (J n) (hJ n) hS (hJi n) hT hreg hscalar
  · exact fun n => vectorGalerkinPath_zero S (J n) (hJ n) hS (hJi n) hT hreg hscalar
  · intro n u v
    constructor
    · rw [vectorGalerkinPath_initial]
      exact vectorL2ProjectionCoeff_normal (S.family.metric c) (J n) (hJ n) (hJi n) u v
    · rw [hR]
      exact vectorL2Projection_orthogonal (S.family.metric c) (J n) (hJ n) u v
  · intro n u
    calc
      ‖u‖ ^ 2 = ‖vectorL2Projection (S.family.metric c) (J n) (hJ n) u‖ ^ 2 +
          ‖u - vectorL2Projection (S.family.metric c) (J n) (hJ n) u‖ ^ 2 :=
        vectorL2Projection_pythagoras (S.family.metric c) (J n) (hJ n) u
      _ = _ := by rw [← hR, norm_sq_vectorCoreToL2]
  · intro n v
    exact ⟨vectorL2ProjectionCoeff_on_range (S.family.metric c) (J n) (hJ n) (hJi n) v,
      vectorL2Projection_on_range (S.family.metric c) (J n) (hJ n) v⟩
  · intro i j hij u
    have h := vectorL2Projection_nested (S.family.metric c) J hJ (hn hij) u
    exact ⟨h.1, h.2,
      norm_sub_vectorL2Projection_le_of_le (S.family.metric c) J hJ (hn hij) u⟩
  · intro u
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hR] using vectorL2Projection_tendsto (S.family.metric c) J hJ hnext hd u
    · simpa only [hR] using
        norm_sub_vectorL2Projection_tendsto_zero (S.family.metric c) J hJ hnext hd u
    · simpa only [vectorGalerkinPath_initial] using
        vectorL2ProjectionCoeff_mass_tendsto (S.family.metric c) J hJ hJi hnext hd u
  · choose C hC hb using fun n =>
      vectorGalerkinEvolution_exists_uniform_bound S (J n) (hJ n) hS (hJi n) hT hreg hscalar
    exact ⟨C, fun n => ⟨hC n, hb n⟩⟩
  · exact fun n =>
      vectorGalerkinPath_difference_bounds S (J n) (hJ n) hS (hJi n) hT hreg hscalar
  · exact fun n => vectorGalerkinPath_energy_bounds S (J n) (hJ n) hS (hJi n) hT hreg hscalar

/-- Native geometry supplies one dense compact smooth finite family for all completed inputs.
    Its canonical finite evolutions have converging initial reconstructions and common physical
    bounds. Every coefficient space is the literal inherited finite completed span. -/
theorem exists_canonical_vectorGalerkin_family :
  ∀ {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T B : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x),
    let g0 := S.family.metric c
    ∃ (s : ℕ → SmoothCcTensor g0 1 0)
      (J : ∀ n, vectorCountableSpan g0 s n →ₗ[ℝ]
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
      (hJi : ∀ n, Function.Injective (J n)),
      let K := fun n => vectorCoreToL2 g0 (J n) (hJ n)
      let P := fun n => vectorL2Projection g0 (J n) (hJ n)
      let p := fun n => vectorL2ProjectionCoeff g0 (J n) (hJ n) (hJi n)
      let F := fun n => vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar
      let A := fun n => vectorGalerkinEvolution S (J n) (hJ n) hS (hJi n) hT hreg hscalar
      let R := fun n u => K n (F n u 0)
      DenseRange (fun n => (s n : TensorL2 1 0 g0)) ∧
      (∀ n (v : vectorCountableSpan g0 s n), K n v = v.val) ∧
      (∀ n (v w : vectorCountableSpan g0 s n),
        vectorGalerkinMass g0 (J n) (hJ n) v w = ⟪v, w⟫_ℝ) ∧
      (∀ n, (K n).range = vectorCountableSpan g0 s n) ∧
      Monotone (fun n => (K n).range) ∧
      Dense (⋃ n, ((K n).range : Set (TensorL2 1 0 g0))) ∧
      (∀ n (u : TensorL2 1 0 g0),
        F n u 0 = p n u ∧ IsReversedVectorGalerkinOn S (J n) (hJ n) c T (F n u)) ∧
      (∀ n (t : Icc (0 : ℝ) T) (u : TensorL2 1 0 g0), A n t u = F n u t) ∧
      (∀ n, A n ⟨0, le_rfl, hT.le⟩ = p n) ∧
      (∀ n (u : TensorL2 1 0 g0) (γ : ℝ → vectorCountableSpan g0 s n),
        IsReversedVectorGalerkinOn S (J n) (hJ n) c T γ → γ 0 = p n u →
          EqOn γ (F n u) (Icc (0 : ℝ) T)) ∧
      (∀ n (u v : TensorL2 1 0 g0), p n u = p n v →
        EqOn (F n u) (F n v) (Icc (0 : ℝ) T)) ∧
      (∀ n, EqOn (F n 0) (fun _ => 0) (Icc (0 : ℝ) T)) ∧
      (∀ n (u : TensorL2 1 0 g0), R n u = P n u) ∧
      (∀ n (u : TensorL2 1 0 g0) (v : vectorCountableSpan g0 s n),
        vectorGalerkinMass g0 (J n) (hJ n) (F n u 0) v = ⟪u, K n v⟫_ℝ ∧
        ⟪u - R n u, K n v⟫_ℝ = 0) ∧
      (∀ n (u : TensorL2 1 0 g0),
        ‖u‖ ^ 2 = vectorGalerkinMass g0 (J n) (hJ n) (F n u 0) (F n u 0) +
          ‖u - R n u‖ ^ 2) ∧
      (∀ n (v : vectorCountableSpan g0 s n), p n (K n v) = v ∧ P n (K n v) = K n v) ∧
      (∀ (i j : ℕ), i ≤ j → ∀ u : TensorL2 1 0 g0,
        P j (P i u) = P i u ∧ P i (P j u) = P i u ∧
        ‖u - P j u‖ ≤ ‖u - P i u‖) ∧
      (∀ u : TensorL2 1 0 g0,
        Tendsto (fun n => R n u) atTop (𝓝 u) ∧
        Tendsto (fun n => ‖u - R n u‖) atTop (𝓝 0) ∧
        Tendsto (fun n => vectorGalerkinMass g0 (J n) (hJ n)
          (F n u 0) (F n u 0)) atTop (𝓝 (‖u‖ ^ 2))) ∧
      (∃ C : ℕ → ℝ, ∀ n, 0 < C n ∧
        ∀ (t : Icc (0 : ℝ) T) (u v : TensorL2 1 0 g0),
          ‖A n t u - A n t v‖ ≤ C n * ‖u - v‖) ∧
      (∀ n (u v : TensorL2 1 0 g0),
        (∀ t ∈ Icc (0 : ℝ) T,
          vectorGalerkinMass (S.family.metric (c - t)) (J n) (hJ n)
            (F n u t - F n v t) (F n u t - F n v t) ≤
              ‖u - v‖ ^ 2 * Real.exp (B * t)) ∧
        IntervalIntegrable (fun t => vectorDirichletForm (S.family.metric (c - t)) (J n) (hJ n)
          (F n u t - F n v t) (F n u t - F n v t)) volume 0 T ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          2 * (∫ τ in (0 : ℝ)..t,
            vectorDirichletForm (S.family.metric (c - τ)) (J n) (hJ n)
              (F n u τ - F n v τ) (F n u τ - F n v τ)) ≤
            ‖u - v‖ ^ 2 * (1 + max B 0 * t * Real.exp (max B 0 * t))) ∧
      ∀ n (u : TensorL2 1 0 g0),
        (∀ t ∈ Icc (0 : ℝ) T,
          vectorGalerkinMass (S.family.metric (c - t)) (J n) (hJ n) (F n u t) (F n u t) ≤
            ‖u‖ ^ 2 * Real.exp (B * t)) ∧
        IntervalIntegrable (fun t =>
          vectorDirichletForm (S.family.metric (c - t)) (J n) (hJ n) (F n u t) (F n u t))
          volume 0 T ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          2 * (∫ τ in (0 : ℝ)..t,
            vectorDirichletForm (S.family.metric (c - τ)) (J n) (hJ n) (F n u τ) (F n u τ)) ≤
              ‖u‖ ^ 2 * (1 + max B 0 * t * Real.exp (max B 0 * t)) := by
  intro D S hS c T B hT hreg hscalar
  obtain ⟨s, hs, J, hJ, hJi, hK, hnest, hdense⟩ :=
    exists_dense_vectorCore_family (S.family.metric c)
  exact ⟨s, J, hJ, hJi,
    familyProperties_of_dense S hS hT hreg hscalar s J hJ hJi hs hK hnest hdense⟩

end DifferentialGeometry.PDE.RicciFlow
end
