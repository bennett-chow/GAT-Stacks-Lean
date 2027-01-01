/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalTensorEvolution
import RicciFlow.Analysis.Sobolev.HodgeFamily
import RicciFlow.Analysis.Sobolev.PrincipalLaplacian

/-!
# Local strong evolution for the geometric Hodge coefficients

The coefficients are constructed from the given Ricci flow. Their operator
continuity and the vanishing initial principal perturbation are proved, not
input assumptions. One positive interval works for every initial datum on
the specified Sobolev scale. This is a strong Sobolev existence result;
smoothness, continuation, and construction of a smooth kernel are separate.
-/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The geometric Hodge equation of a smooth Ricci flow has a unique local
strong solution pair for every H^(n+1) initial datum. No Duhamel representation
is assumed of a competing solution; uniqueness covers the full strong class. -/
theorem exists_unique_local_hodge_strong_evolution
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r) (n : ℕ) :
    ∃ T : ℝ, 0 < T ∧ T ≤ b ∧ T ≤ 1 ∧
      ∀ u0 : TensorHs (g 0) 0 1 ((n : ℝ) + 1),
      ∃! p : timeH1 (TensorHs (g 0) 0 1 (n : ℝ)) T ×
          timeL2 (TensorHs (g 0) 0 1 ((n : ℝ) + 2)) T,
        timeH1.trace0 _ T p.1 =
          tensorHsInclusion (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) u0 ∧
        timeL2Inclusion (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) p.2 =
          timeH1.toTimeL2 _ T p.1 ∧
        (timeH1.timeDeriv _ T p.1 : ℝ → TensorHs (g 0) 0 1 (n : ℝ)) =ᵐ[timeMeasure T]
          fun q => covariantPrincipalPartHs (g 0) (g q) 1 n (p.2 q) +
            hodgeOneFormLowerOrderHs (g 0) (g q) n
              (tensorHsInclusion (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith) (p.2 q)) := by
  let A2 := fun q => covariantPrincipalPartHs (g 0) (g q) 1 n -
    tensorScaleLaplacian (g := g 0) (r := 0) (s := 1) (n : ℝ)
  have h2 : ContinuousOn A2 (Icc 0 b) :=
    (covariantPrincipalPartHs_continuousOn_of_joint (g 0) 1 n g hg).sub continuousOn_const
  have h1 := hodgeOneFormLowerOrderHs_continuousOn_of_flow
    (g 0) g (uniqueDiffOn_Icc hb) hg hflow n
  have h20 : A2 0 = 0 := by
    dsimp only [A2]
    rw [covariantPrincipalPartHs_self, sub_self]
  obtain ⟨T, hT, hTb, hT1, hex⟩ := exists_unique_local_tensor_strong_evolution
    (g 0) 0 1 (n : ℝ) hb A2 (fun q => hodgeOneFormLowerOrderHs (g 0) (g q) n) h2 h1 h20
  refine ⟨T, hT, hTb, hT1, ?_⟩
  intro u0
  obtain ⟨p, ⟨hinit, hlink, heq⟩, huniq⟩ := hex u0
  refine ⟨p, ⟨hinit, hlink, ?_⟩, ?_⟩
  · filter_upwards [heq] with q hq
    rw [hq]
    dsimp only [A2]
    rw [sub_apply]
    abel
  · intro p' hp'
    apply huniq p'
    refine ⟨hp'.1, hp'.2.1, ?_⟩
    filter_upwards [hp'.2.2] with q hq
    rw [hq]
    dsimp only [A2]
    rw [sub_apply]
    abel

/-- The actual Hodge coefficients of a smooth Ricci flow construct a unique local
strong evolution from the natural H^(n+1) initial trace space. The spatial
field, time evolution, initial trace, and Hodge equation are identified. -/
theorem exists_unique_local_hodge_trace_evolution
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r) (n : ℕ) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ b ∧ T ≤ 1 ∧
      ∀ u0 : TensorHs (g 0) 0 1 ((n : ℝ) + 1),
      ∃! force : timeL2 (TensorHs (g 0) 0 1 (n : ℝ)) T,
        timeH1.trace0 _ T (heatDuhamelEvolution (n : ℝ) hT u0 force) =
          tensorHsInclusion (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) u0 ∧
        timeL2Inclusion (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)
            (heatDuhamelEvolutionField (n : ℝ) hT u0 force) =
          timeH1.toTimeL2 _ T (heatDuhamelEvolution (n : ℝ) hT u0 force) ∧
        (timeH1.timeDeriv _ T (heatDuhamelEvolution (n : ℝ) hT u0 force) :
            ℝ → TensorHs (g 0) 0 1 (n : ℝ)) =ᵐ[timeMeasure T]
          fun q => covariantPrincipalPartHs (g 0) (g q) 1 n
              (heatDuhamelEvolutionField (n : ℝ) hT u0 force q) +
            hodgeOneFormLowerOrderHs (g 0) (g q) n
              (tensorHsInclusion (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)
                (heatDuhamelEvolutionField (n : ℝ) hT u0 force q)) := by
  let A2 := fun q => covariantPrincipalPartHs (g 0) (g q) 1 n -
    tensorScaleLaplacian (g := g 0) (r := 0) (s := 1) (n : ℝ)
  have h2 : ContinuousOn A2 (Icc 0 b) :=
    (covariantPrincipalPartHs_continuousOn_of_joint (g 0) 1 n g hg).sub continuousOn_const
  have h1 := hodgeOneFormLowerOrderHs_continuousOn_of_flow
    (g 0) g (uniqueDiffOn_Icc hb) hg hflow n
  have h20 : A2 0 = 0 := by
    dsimp only [A2]
    rw [covariantPrincipalPartHs_self, sub_self]
  obtain ⟨T, hT, hTb, hT1, hex⟩ := exists_unique_local_tensor_trace_evolution
    (g 0) 0 1 (n : ℝ) hb A2 (fun q => hodgeOneFormLowerOrderHs (g 0) (g q) n) h2 h1 h20
  refine ⟨T, hT, hTb, hT1, ?_⟩
  intro u0
  obtain ⟨force, ⟨hinit, hlink, heq⟩, huniq⟩ := hex u0
  refine ⟨force, ⟨hinit, hlink, ?_⟩, ?_⟩
  · filter_upwards [heq] with q hq
    rw [hq]
    dsimp only [A2]
    rw [sub_apply]
    abel
  · intro force' hforce'
    apply huniq force'
    refine ⟨hforce'.1, hforce'.2.1, ?_⟩
    filter_upwards [hforce'.2.2] with q hq
    rw [hq]
    dsimp only [A2]
    rw [sub_apply]
    abel

/-- The actual Hodge coefficients of a smooth Ricci flow construct a unique local
strong Sobolev evolution for arbitrary initial one-form data. Its initial
trace and evolution equation concern the same constructed Duhamel solution. -/
theorem exists_unique_local_hodge_sobolev_evolution
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r) (n : ℕ) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ b ∧ T ≤ 1 ∧
      ∀ u0 : TensorHs (g 0) 0 1 ((n : ℝ) + 2),
      ∃! force : timeL2 (TensorHs (g 0) 0 1 (n : ℝ)) T,
        timeH1.trace0 _ T (maximalRegularityDuhamelMap (n : ℝ) hT u0 force) =
          tensorHsInclusion (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) u0 ∧
        (timeH1.timeDeriv _ T (maximalRegularityDuhamelMap (n : ℝ) hT u0 force) :
            ℝ → TensorHs (g 0) 0 1 (n : ℝ)) =ᵐ[timeMeasure T]
          fun q => covariantPrincipalPartHs (g 0) (g q) 1 n
              (maximalRegularityDuhamelSolutionField (n : ℝ) hT u0 force q) +
            hodgeOneFormLowerOrderHs (g 0) (g q) n
              (maximalRegularityDuhamelSolutionFieldHa1 (n : ℝ) hT u0 force q) := by
  let A2 := fun q => covariantPrincipalPartHs (g 0) (g q) 1 n -
    tensorScaleLaplacian (g := g 0) (r := 0) (s := 1) (n : ℝ)
  have h2 : ContinuousOn A2 (Icc 0 b) :=
    (covariantPrincipalPartHs_continuousOn_of_joint (g 0) 1 n g hg).sub continuousOn_const
  have h1 := hodgeOneFormLowerOrderHs_continuousOn_of_flow
    (g 0) g (uniqueDiffOn_Icc hb) hg hflow n
  have h20 : A2 0 = 0 := by
    dsimp only [A2]
    rw [covariantPrincipalPartHs_self, sub_self]
  obtain ⟨T, hT, hTb, hT1, hex⟩ := exists_unique_local_tensor_sobolev_evolution
    (g 0) 0 1 (n : ℝ) hb A2 (fun q => hodgeOneFormLowerOrderHs (g 0) (g q) n) h2 h1 h20
  refine ⟨T, hT, hTb, hT1, ?_⟩
  intro u0
  obtain ⟨force, ⟨hinit, heq⟩, huniq⟩ := hex u0
  refine ⟨force, ⟨hinit, ?_⟩, ?_⟩
  · filter_upwards [heq, timeScaleLaplacian_coeFn
      (maximalRegularityDuhamelSolutionField (n : ℝ) hT u0 force)] with q hq hlap
    rw [hq, hlap]
    dsimp only [A2]
    rw [sub_apply]
    abel
  · intro force' hforce'
    apply huniq force'
    refine ⟨hforce'.1, ?_⟩
    filter_upwards [hforce'.2, timeScaleLaplacian_coeFn
      (maximalRegularityDuhamelSolutionField (n : ℝ) hT u0 force')] with q hq hlap
    rw [hq, hlap]
    dsimp only [A2]
    rw [sub_apply]
    abel

/-- The actual Hodge coefficients of a smooth Ricci flow construct a local
strong Sobolev evolution for arbitrary initial one-form data. Its initial
trace and evolution equation concern the same constructed Duhamel solution. -/
theorem exists_local_hodge_sobolev_evolution
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r) (n : ℕ) :
    ∃ T : ℝ, ∃ hT : 0 < T, T ≤ b ∧ T ≤ 1 ∧
      ∀ u0 : TensorHs (g 0) 0 1 ((n : ℝ) + 2),
      ∃ u : MaximalRegularitySolutionSpace (g := g 0) (r := 0) (s := 1) (n : ℝ) T,
      ∃ force : timeL2 (TensorHs (g 0) 0 1 (n : ℝ)) T,
        u = maximalRegularityDuhamelMap (n : ℝ) hT u0 force ∧
        timeH1.trace0 _ T u =
          tensorHsInclusion (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) u0 ∧
        (timeH1.timeDeriv _ T u : ℝ → TensorHs (g 0) 0 1 (n : ℝ)) =ᵐ[timeMeasure T]
          fun q => covariantPrincipalPartHs (g 0) (g q) 1 n
              (maximalRegularityDuhamelSolutionField (n : ℝ) hT u0 force q) +
            hodgeOneFormLowerOrderHs (g 0) (g q) n
              (maximalRegularityDuhamelSolutionFieldHa1 (n : ℝ) hT u0 force q) := by
  obtain ⟨T, hT, hTb, hT1, hex⟩ := exists_unique_local_hodge_sobolev_evolution
    g hb hg hflow n
  refine ⟨T, hT, hTb, hT1, ?_⟩
  intro u0
  obtain ⟨force, hforce, _⟩ := hex u0
  exact ⟨maximalRegularityDuhamelMap (n : ℝ) hT u0 force, force, rfl, hforce⟩

end RicciFlow.Analysis.Heat
