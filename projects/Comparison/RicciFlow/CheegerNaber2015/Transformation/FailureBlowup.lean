/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.ExpandingScale
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.NativeComponentSplittingBlowups

/-!
# Expanding failures for the geometric singular scale

Maps failing the requested splitting conclusion above their own Definition 1.30
scale produce expanding failures at radius one. The transformed prefix Laplacians
compute the geometric scale on each actual rescaled harmonic map.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Failure of a single target tolerance on every manifold in a sequence yields a
normalized expanding family whose unit-ball splitting still fails, whose original
radii are above the geometric singular scales, and whose geometric scales after
rescaling are at most one. -/
theorem exists_expanding_family_of_singularScale_failures
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (p i) 3)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hu : ∀ i, IsComponentSplittingOnBall (g i) (u i) (p i) 2 (δ i))
    (x : ∀ i, M i) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) 1)
    {η : ℝ} (hη : 0 < η) (hbad : ∀ i, (componentSplittingFailureRadii (g i) (u i) (x i)
      ((hu i).singularScale (hg i) (hx i)) η).Nonempty) :
    ∃ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (A : ℕ → Matrix (Fin k) (Fin k) ℝ)
      (B : ℕ → ℝ → Matrix (Fin k) (Fin k) ℝ), Tendsto r atTop (𝓝 0) ∧
      (∀ i, (hu i).singularScale (hg i) (hx i) ≤ r i) ∧
      (∀ i, (A i).IsLowerTriangular ∧ ∀ a, 0 < A i a a) ∧
      let g' := fun i => scaleMetric ((r i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr i))) (g i)
      let v := fun i a y => ∑ b, A i a b * ((r i)⁻¹ * (u i b y - u i b (x i)))
      ∃ h : IsExpandingSplittingFamily g' x r v B η, (∀ i, h.singularScale i (δ i) ≤ 1) ∧
        ∀ᶠ i in atTop, ¬∃ C : Matrix (Fin k) (Fin k) ℝ, C.IsLowerTriangular ∧
          (∀ a, 0 < C a a) ∧
          IsComponentSplittingOnBall (g' i) (fun a y => ∑ b, C a b * v i b y) (x i) 1 η := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  obtain ⟨σ, hσ, hblow⟩ := exists_native_componentSplitting_blowups M g hg p (NeZero.pos _)
    hRic u δ hδ hu x hx
  let s := fun i => variationSingularScale (riemannianBallOf (g i) (x i))
    (fun ℓ => (σ i ℓ).variation) (fun ℓ => (riemannianVolumeMeasure I (M i) (g i)).withDensity
      (fun y => ENNReal.ofReal (prefixDifferentialWedgeNorm (g i) (u i) ℓ y))) (δ i) (1 / 2)
  have heq (i : ℕ) : (hu i).singularScale (hg i) (hx i) = s i :=
    harmonicMapSingularScale_eq_of_all_prefix_tests (g i) (u i) (x i) (δ i) (1 / 2)
      ((hg i).isCompact_closure_ball _ _) ((hu i).harmonic_near_halfBall (hx i)) (σ i)
      (fun ℓ => (hσ i ℓ).2.2)
  have hfail (i : ℕ) : (componentSplittingFailureRadii (g i) (u i) (x i) (s i) η).Nonempty := by
    rw [← heq i]
    exact hbad i
  obtain ⟨r, hr, A, B, hrr, hrzero, _, hA, hgeo, hevent⟩ := hblow hη hfail
  let g' := fun i => scaleMetric ((r i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr i))) (g i)
  let v := fun i a y => ∑ b, A i a b * ((r i)⁻¹ * (u i b y - u i b (x i)))
  have h : IsExpandingSplittingFamily g' x r v B η :=
    ⟨fun i => (hgeo i).1, hr, hrzero, fun i => (hgeo i).2.1,
      fun i a => ((hgeo i).2.2.1 a).1, fun i a => ((hgeo i).2.2.1 a).2.1,
      fun i => (hA i).2.2, hevent.mono fun _ hi => hi.2⟩
  refine ⟨r, hr, A, B, hrzero, fun i => (heq i).le.trans (hrr i).2.2.1,
    fun i => ⟨(hA i).1, (hA i).2.1⟩, h, ?_, hevent.mono fun _ hi => hi.1⟩
  intro i
  let τ (ℓ : Fin (k + 1)) := (∏ b : Fin ℓ.val, A i (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)
    (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) • (((r i)⁻¹ ^ Module.finrank ℝ E * r i ^ 2) • σ i ℓ)
  have he := harmonicMapSingularScale_eq_of_all_prefix_tests (g' i) (v i) (x i) (δ i)
    (1 / (2 * r i)) ((h.complete i).isCompact_closure_ball _ _) (h.harmonic_near_cap i) τ
    (fun ℓ => ((hgeo i).2.2.2.1 ℓ).2)
  exact he.le.trans (hgeo i).2.2.2.2

end DifferentialGeometry
