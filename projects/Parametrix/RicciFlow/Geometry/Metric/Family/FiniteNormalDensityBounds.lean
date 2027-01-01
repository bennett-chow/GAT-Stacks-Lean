/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.FiniteOriginalNormalAtlas

/-! # Uniform finite derivatives of the actual Jacobian in a finite frame atlas -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry
open RicciFlow.Geometry.Exponential
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F}
  {g : ℝ → SmoothRiemannianMetric I M} {a c : ℝ}

/-- The actual Jacobian in the retained preferred base coordinates. -/
def FiniteOriginalNormalAtlas.coordinateDensity (A : FiniteOriginalNormalAtlas b g a c)
    (p : Icc a c ×ˢ (univ : Set M)) (q : (ℝ × E) × F) : ℝ :=
  originalNormalDensity b (A.frame p) g ((extChartAt (𝓘(ℝ, ℝ).prod I) p.1).symm q.1) q.2

/-- Every finite joint derivative of the actual Jacobian is uniformly bounded
on all selected compact base cores and the entire smaller closed vector disk.
The atlas, frames, and cores are fixed before the radius and derivative order. -/
theorem FiniteOriginalNormalAtlas.density_derivative_bounds
    (A : FiniteOriginalNormalAtlas b g a c) {R : ℝ} (hRr : R < A.radius) (m : ℕ) :
    ∃ B > 0, ∀ p ∈ A.centers, ∀ q ∈ A.core p ×ˢ Metric.closedBall (0 : F) R, ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k (A.coordinateDensity p) q‖ ≤ B := by
  classical
  let Ω := fun p : Icc a c ×ˢ (univ : Set M) =>
    (extChartAt (𝓘(ℝ, ℝ).prod I) p.1).target ∩
      (extChartAt (𝓘(ℝ, ℝ).prod I) p.1).symm ⁻¹' A.domain p
  have hΩ (p : Icc a c ×ˢ (univ : Set M)) : IsOpen (Ω p) :=
    (continuousOn_extChartAt_symm p.1).isOpen_inter_preimage
      (isOpen_extChartAt_target p.1) (A.domain_open p)
  have hK (p : Icc a c ×ˢ (univ : Set M)) : A.core p ×ˢ Metric.closedBall (0 : F) R ⊆
      Ω p ×ˢ Metric.ball 0 A.radius := by
    intro q hq
    exact ⟨⟨A.core_target p hq.1, A.core_domain p hq.1⟩, hq.2.trans_lt hRr⟩
  have hcomp (p : Icc a c ×ˢ (univ : Set M)) :
      ContMDiffOn (𝓘(ℝ, ℝ × E).prod 𝓘(ℝ, F)) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × E) × F => ((extChartAt (𝓘(ℝ, ℝ).prod I) p.1).symm q.1, q.2))
        (Ω p ×ˢ Metric.ball 0 A.radius) :=
    (((contMDiffOn_extChartAt_symm p.1).comp contMDiff_fst.contMDiffOn
      (fun _ h => h.1.1)).prodMk contMDiff_snd.contMDiffOn)
  have hc (p : Icc a c ×ˢ (univ : Set M)) : ContDiffOn ℝ ∞ (A.coordinateDensity p)
      (Ω p ×ˢ Metric.ball 0 A.radius) := by
    have hh := (A.frame_spec p).density_smooth.comp (hcomp p) (fun _ h => ⟨h.1.2, h.2⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiffOn
  have hb (p : Icc a c ×ˢ (univ : Set M)) (k : Fin (m + 1)) : ∃ B : ℝ,
      ∀ q ∈ A.core p ×ˢ Metric.closedBall (0 : F) R,
      ‖iteratedFDeriv ℝ k (A.coordinateDensity p) q‖ ≤ B :=
    ((A.core_compact p).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv (hc p)
        ((hΩ p).prod Metric.isOpen_ball) (by simp)).mono (hK p))
  choose B hB using hb
  let D := 1 + ∑ p ∈ A.centers, ∑ k : Fin (m + 1), max 0 (B p k)
  have hn : 0 ≤ ∑ p ∈ A.centers, ∑ k : Fin (m + 1), max 0 (B p k) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _))
  refine ⟨D, by dsimp only [D]; linarith, ?_⟩
  intro p hp q hq k hk
  let j : Fin (m + 1) := ⟨k, by omega⟩
  have hs := Finset.single_le_sum (f := fun i : Fin (m + 1) => max 0 (B p i))
    (fun _ _ => le_max_left _ _) (Finset.mem_univ j)
  have ht := Finset.single_le_sum
    (f := fun z => ∑ i : Fin (m + 1), max 0 (B z i))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _)) hp
  exact (hB p j q hq).trans ((le_max_right 0 (B p j)).trans (by dsimp only [D]; linarith))

end RicciFlow.Geometry.Metric.Family
