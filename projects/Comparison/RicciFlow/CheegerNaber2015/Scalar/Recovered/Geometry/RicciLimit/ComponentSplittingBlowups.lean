/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingRescaling
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingReference
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingBlowupGeometry

/-! Actual centered blow-ups and reference normalizations from original failures. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Operator
  Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original splitting errors tending to zero and actual nonempty failures
produce centered geometric blow-ups with expanding caps, failed unit scales,
and good triangular normalizations all expressed on a single reference map. -/
theorem exists_componentSplitting_blowup_normalizations
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 0 < Module.finrank ℝ E)
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 3)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hu : ∀ i, IsComponentSplittingOnBall (g i) (u i) (o i) 2 (δ i))
    (x : ∀ i, M i) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (o i) 1)
    (s : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hfail : ∀ i, (componentSplittingFailureRadii (g i) (u i) (x i) (s i) ε).Nonempty) :
    ∃ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i),
      (∀ i, r i ∈ componentSplittingFailureRadii (g i) (u i) (x i) (s i) ε) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun i => 1 / (2 * r i)) atTop atTop ∧
      ∀ᶠ i in atTop,
        let g' := scaleMetric ((r i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr i))) (g i)
        let w := fun a y => (r i)⁻¹ * (u i a y - u i a (x i))
        RiemannianMetricComplete g' ∧
        ricciBoundedBelowOn g' (riemannianBallOf g' (x i) (r i)⁻¹)
          (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r i ^ 2) ∧
        ∃ (A₀ : Matrix (Fin k) (Fin k) ℝ) (B : ℝ → Matrix (Fin k) (Fin k) ℝ),
          A₀.IsLowerTriangular ∧ (∀ a, 0 < A₀ a a) ∧ B 2 = 1 ∧
          (let v := fun a y => ∑ b, A₀ a b * w b y
           (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (v a) (riemannianBallOf g' (x i) (r i)⁻¹) ∧
             (∀ y ∈ riemannianBallOf g' (x i) (r i)⁻¹,
               laplacian (LeviCivita g') g' (v a) y = 0) ∧ v a (x i) = 0) ∧
           (¬∃ C : Matrix (Fin k) (Fin k) ℝ, C.IsLowerTriangular ∧
             (∀ a, 0 < C a a) ∧ IsComponentSplittingOnBall g'
               (fun a y => ∑ b, C a b * v b y) (x i) 1 ε) ∧
           ∀ R ∈ Icc (2 : ℝ) (1 / (2 * r i)), (B R).IsLowerTriangular ∧
             (∀ a, 0 < B R a a) ∧ IsComponentSplittingOnBall g'
               (fun a y => ∑ b, B R a b * v b y) (x i) R ε) := by
  obtain ⟨r, hr, hrzero, hgood⟩ :=
    exists_tendsto_zero_componentSplitting_failure_radii M g hg o hn hRic u δ hδzero
      hu x hx s hε hfail
  let hp : ∀ i, 0 < r i := fun i => (hr i).1
  have hdouble : Tendsto (fun i => 2 * r i) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => by
      exact mul_pos (by norm_num) (hp i)⟩
    simpa only [mul_zero] using tendsto_const_nhds.mul hrzero
  have hcap : Tendsto (fun i => 1 / (2 * r i)) atTop atTop := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hdouble
  refine ⟨r, hp, fun i => (hr i).2, hrzero, hcap, ?_⟩
  filter_upwards [hrzero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with i hi
  have hcap₂ : (2 : ℝ) ≤ 1 / (2 * r i) := by
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (hp i))]
    nlinarith
  have hscaled := componentSplitting_failed_radius_rescale (hp i) (hr i).2 (hgood i)
  dsimp only at hscaled
  obtain ⟨A₀, B, hAt, hAp, hB₂, hpreserve, hfamily⟩ :=
    exists_componentSplitting_reference_normalization hcap₂
      (fun R hR => hscaled.2 R hR.1 hR.2)
  have hgeometry := (hu i).blowup_geometry (hg i) (hx i) (hRic i) (hp i) A₀
  exact ⟨hgeometry.1, hgeometry.2.1, A₀, B, hAt, hAp, hB₂,
    hgeometry.2.2, hpreserve hscaled.1, hfamily⟩
end DifferentialGeometry
