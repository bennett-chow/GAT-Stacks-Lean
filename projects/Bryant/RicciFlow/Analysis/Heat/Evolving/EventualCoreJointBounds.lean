/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.EventualCoreRestriction
import RicciFlow.Analysis.Heat.Evolving.CoreFullJointJetBound

/-! # Actual eventual joint jet bounds on a fixed observation core -/
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff NNReal
namespace RicciFlow.Analysis.Heat.Evolving
private theorem contDiffOn_regroup
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {B : Set ℝ} {U : Set V} {S : Set W} {f : ℝ × (V × W) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (B ×ˢ (U ×ˢ S))) :
    ContDiffOn ℝ ∞ (fun z : (ℝ × V) × W => f (z.1.1, (z.1.2, z.2)))
      ((B ×ˢ U) ×ˢ S) :=
  hf.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
    (fun _ hz => ⟨hz.1.1, hz.1.2, hz.2⟩)

universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The actual retained scalar sequence has eventual joint smoothness and every
full joint-jet bound on a fixed separated observation box. The original source
core is fixed while the cap, kernel and restricted target image vary. -/
theorem eventual_core_joint_smoothness_and_bounds
    (g : ℝ → SmoothRiemannianMetric I M) {a b c c₁ d l l₁ h R r S s : ℝ}
    (hn : 0 < Module.finrank ℝ E) (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (had : a ≤ -d) (hcb : -c < b)
    (hr : 0 < r) (hR1 : R ≤ 1) (hcc : c < c₁) (hcd : c₁ < d) (hrR : r < R)
    (hcl : -c < l) (hll : l < l₁) (hlh : l₁ < h) (hhb : h ≤ b) (hsS : s < S)
    (U : TopologicalSpace.Opens M) (p q : U)
    (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hball : closedBall x₀ R ⊆
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target)
    (x₁ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hlater : closedBall x₁ S ⊆
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)
    {C : ℝ} (L : ℕ → Set M) (A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C)
    (hcover : ∀ K : Set M, IsCompact K → ∃ n, ∀ i ≥ n, K ⊆ interior (L i))
    (hUcompact : IsCompact (closure (U : Set M))) :
    let f (i : ℕ) (w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
        (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
      (A i).pullbackKernel
        ((extChartAt I p).symm ((toEuclidean (E := E)).symm w.1.2)).val w.1.1
        ((extChartAt I q).symm ((toEuclidean (E := E)).symm w.2.2)).val (-w.2.1)
    let D := (Icc l₁ h ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) ×ˢ
      (Icc c₁ d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I q).target))
    let Q := (Icc l₁ h ×ˢ closedBall x₁ s) ×ˢ (Icc c₁ d ×ˢ closedBall x₀ r)
    (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (f i) D) ∧
      ∀ k, ∃ B : ℝ≥0, ∀ᶠ i in atTop, ∀ w ∈ Q,
        ‖iteratedFDerivWithin ℝ k (f i) D w‖ ≤ B := by
  classical
  dsimp only
  obtain ⟨N, hN⟩ := eventually_restrict_closed_kernel_cores L A hcover U hUcompact
  constructor
  · filter_upwards [eventually_ge_atTop N] with i hi
    obtain ⟨hU, Y, hY, hYe, Φ, hΦ, hinv, hmetric, hkernel⟩ := hN i hi
    have he : (fun w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
        (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      (A i).pullbackKernel
        ((extChartAt I p).symm ((toEuclidean (E := E)).symm w.1.2)).val w.1.1
        ((extChartAt I q).symm ((toEuclidean (E := E)).symm w.2.2)).val (-w.2.1)) =
      (fun w => (A i).kernel
        (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm w.1.2))).val w.1.1
        (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm w.2.2))).val (-w.2.1)) := by
      funext w
      exact hkernel _ _ _ _
    rw [he]
    have hj := core_kernel_reverse_joint_chart_contDiffOn (A i).isKernel.smooth had
      (show -c₁ < l₁ by linarith) hhb U Y Φ p q
    exact contDiffOn_regroup hj
  · intro k
    obtain ⟨B, hB⟩ := exists_uniform_core_full_joint_jet_bound
      g hn hab hg had hcb hr hR1 hcc hcd hrR hcl hll hlh hhb hsS U p q x₀ hball x₁ hlater k
    refine ⟨B, ?_⟩
    filter_upwards [eventually_ge_atTop N] with i hi
    obtain ⟨hU, Y, hY, hYe, Φ, hΦ, hinv, hmetric, hkernel⟩ := hN i hi
    have he : (fun w : (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ×
        (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =>
      (A i).pullbackKernel
        ((extChartAt I p).symm ((toEuclidean (E := E)).symm w.1.2)).val w.1.1
        ((extChartAt I q).symm ((toEuclidean (E := E)).symm w.2.2)).val (-w.2.1)) =
      (fun w => (A i).kernel
        (Φ ((extChartAt I p).symm ((toEuclidean (E := E)).symm w.1.2))).val w.1.1
        (Φ ((extChartAt I q).symm ((toEuclidean (E := E)).symm w.2.2))).val (-w.2.1)) := by
      funext w
      exact hkernel _ _ _ _
    rw [he]
    exact hB F H' J (A i).N (A i).metric (A i).kernel (A i).locallySmooth
      (A i).isKernel Y Φ (fun t _ => hmetric t)

end RicciFlow.Analysis.Heat.Evolving
