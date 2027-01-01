/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactCoreParametrix

/-! # A single residual constant for all moving poles in the core -/
noncomputable section
open Set Function Manifold DifferentialGeometry MeasureTheory Filter HeatParametrix
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [SigmaCompactSpace N] in
/-- The residual constant is chosen before the earlier pole and its time.
It therefore remains uniform when that pole moves in the retained compact core. -/
theorem compact_core_parametrix_uniform_residual
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {J₀ J₁ : Set ℝ} (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J₁)
    {a b : ℝ} (hab : a ≤ b) (hKJ : Icc a b ⊆ J₁)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ r ∈ Icc a b, Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ =
      (g r).restrictOpen U) {Q K : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hz : ∀ y ∈ K, ∀ n : ℕ, ∀ s : ℝ, ∀ r ∈ Icc a b, ∀ x ∉ Q,
      normalParametrix g d.coefficients d.domain d.radius n s (r, y, x) = 0)
    (n : ℕ) :
    let P := atlasParametrix basis g J₀ J₁ d n
    ∃ A ≥ 0, ∀ y : U, y.val ∈ K → ∀ s ∈ Ico a b,
      let q := fun r => (Subtype.val : V → N).extend
        (fun z : V => P (Φ.symm z).val r y.val s) 0
      ∀ r ∈ Ioc s b, ∀ z, |fixedPoleResidual G q s b z r| ≤
        A * (r - s) ^ ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2) := by
  classical
  intro P
  obtain ⟨A, hA, hR⟩ := atlasParametrix_residualBound basis g d n hab hKJ hg
  refine ⟨A, hA, ?_⟩
  intro y hy s hs q r hr z
  have hrab : r ∈ Icc a b := ⟨hs.1.trans hr.1.le, hr.2⟩
  let u : ℝ → M → ℝ := fun r x => P x r y.val s
  have hu := (atlasParametrix_kernelSmoothOn basis g d n hKJ).contMDiffOn_fixed_earlier_pole
    hs.1 y.val
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨hr, mem_univ x⟩)
  have hsupp : tsupport (u r) ⊆ Q := by
    apply closure_minimal _ hQ.isClosed
    intro x hx
    by_contra h
    exact hx (hz y.val hy n s r hrab x h)
  have hc : HasCompactSupport (u r) := hQ.of_isClosed_subset isClosed_closure hsupp
  apply abs_fixedPoleResidual_core_transport_le g G U V Φ (hmetric r hrab)
    hus hc (hsupp.trans hQU)
    (mul_nonneg hA (Real.rpow_nonneg (sub_pos.mpr hr.1).le _))
  intro x
  exact hR (b - a) s r hs.1 hr.1 hr.2 (by linarith [hs.1, hr.2]) x y.val

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
