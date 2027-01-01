/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ScalarGenerator
import RicciFlow.Analysis.Normed.Group.ActionContinuity
import RicciFlow.Analysis.Manifold.ChartJetParameter

/-!
# Joint continuity of the actual scalar generator on finite observations

The genuine two-derivative-loss estimate and coefficient time modulus imply
continuity in both time and actual finite-smooth input. No abstract compatible
jet completion or operator-norm continuity of the heat action is required.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Filter ChartedSpace
open scoped ContDiff Topology Manifold NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- The actual scalar generator is jointly continuous in time and actual input,
from continuous Cm+2 observations to actual Cm observations on the same cores. -/
theorem continuousOn_scalarGenerator_observation
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J : Set ℝ} (hJ : IsCompact J) (hconv : Convex ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {ι : Type*} [Finite ι] (K : ι → CompactPreferredChartCore I M) (m : ℕ)
    {P : Type*} [TopologicalSpace P] (S : Set P) (φ : P → M → ℝ)
    (hφ : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (φ p))
    (hc : ContinuousOn (fun p => finiteChartJetObservation K (m + 2) (φ p) (hφ p)) S) :
    ∃ hA : ∀ p, ∀ t ∈ J, ContMDiff I 𝓘(ℝ, ℝ) m (laplacianSubPotential (g t) (Q t) (φ p)),
      ContinuousOn (fun z : ℝ × P => finiteChartJetFamily K m J
        (fun t => laplacianSubPotential (g t) (Q t) (φ z.2)) (hA z.2) z.1) (J ×ˢ S) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨C, hC, hgen⟩ := exists_finiteChartJet_generator_bounds g Q hJ hconv hg hQ K m
  have hall (p : P) := hgen (φ p) (hφ p)
  choose hA₀ hb ht using hall
  let hA (p : P) (t : ℝ) (ht : t ∈ J) :
      ContMDiff I 𝓘(ℝ, ℝ) m (laplacianSubPotential (g t) (Q t) (φ p)) := hA₀ p t ht
  refine ⟨hA, ?_⟩
  apply continuousOn_action_of_observation_bound (C := C)
    (fun p => finiteChartJetObservation K (m + 2) (φ p) (hφ p))
    (fun t p => finiteChartJetFamily K m J
      (fun t => laplacianSubPotential (g t) (Q t) (φ p)) (hA p) t) hc
  · intro p _
    let L : ℝ≥0 := ⟨C * ‖finiteChartJetObservation K (m + 2) (φ p) (hφ p)‖,
      mul_nonneg hC (norm_nonneg _)⟩
    have hl : LipschitzOnWith L (fun t => finiteChartJetFamily K m J
        (fun t => laplacianSubPotential (g t) (Q t) (φ p)) (hA p) t) J := by
      apply (lipschitzOnWith_iff_dist_le_mul (α := ℝ) (β := FiniteChartJetSpace K m)).mpr
      intro s hs t ht'
      rw [finiteChartJetFamily_eq K m J _ (hA p) hs (hA p s hs),
        finiteChartJetFamily_eq K m J _ (hA p) ht' (hA p t ht'), dist_eq_norm, Real.dist_eq]
      have hh := ht p t ht' s hs
      change _ ≤ (C * ‖finiteChartJetObservation K (m + 2) (φ p) (hφ p)‖) * |s - t|
      calc
        _ ≤ C * |s - t| * ‖finiteChartJetObservation K (m + 2) (φ p) (hφ p)‖ := hh
        _ = _ := by ring
    exact hl.continuousOn
  · intro t ht' p _ q _
    rw [finiteChartJetFamily_eq K m J _ (hA p) ht' (hA p t ht'),
      finiteChartJetFamily_eq K m J _ (hA q) ht' (hA q t ht')]
    obtain ⟨hδ, hbδ, _⟩ := hgen (φ p - φ q) ((hφ p).sub (hφ q))
    have he : laplacianSubPotential (g t) (Q t) (φ p - φ q) =
        laplacianSubPotential (g t) (Q t) (φ p) -
          laplacianSubPotential (g t) (Q t) (φ q) :=
      laplacianSubPotential_sub (g t) (Q t) ((hφ p).of_le (by simp)) ((hφ q).of_le (by simp))
    have hδ' : ContMDiff I 𝓘(ℝ, ℝ) m
        (laplacianSubPotential (g t) (Q t) (φ p - φ q)) := hδ t ht'
    have ho : finiteChartJetObservation K m
        (laplacianSubPotential (g t) (Q t) (φ p - φ q)) hδ' =
        finiteChartJetObservation K m (laplacianSubPotential (g t) (Q t) (φ p)) (hA p t ht') -
          finiteChartJetObservation K m (laplacianSubPotential (g t) (Q t) (φ q)) (hA q t ht') :=
      (finiteChartJetObservation_congr K m hδ'
      ((hA p t ht').sub (hA q t ht')) he).trans
      (finiteChartJetObservation_sub K m _ _ (hA p t ht') (hA q t ht'))
    have hn := hbδ t ht'
    change ‖finiteChartJetObservation K m
      (laplacianSubPotential (g t) (Q t) (φ p - φ q)) _‖ ≤ _ at hn
    rw [ho, finiteChartJetObservation_sub K (m + 2) (φ p) (φ q) (hφ p) (hφ q)] at hn
    exact hn

end RicciFlow.Geometry.Operator
