/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineTwoChartHeatLimits
import RicciFlow.VolumeDichotomy.ClosedLineDirectionalSeedOnTail
import RicciFlow.VolumeDichotomy.ClosedLineLaterDirectionalPairing

/-! # The physical two-chart directional heat identity on a common sequence -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Geometry.Operator RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness Function
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Bamler.Entropy
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

variable {j : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin j)) M]
  [IsManifold (𝓡 j) ∞ M] [T2Space M]

variable {k : ℕ} {A : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  [IsManifold (𝓡 k) ∞ A] [T2Space A]

set_option maxHeartbeats 800000 in
-- The source indices of the two spatial charts are identified through the same pole presentation.
/-- The integral of the earlier signed derivative against the actual limiting
kernel equals the later inner product of the two limiting gradients. The
test has compact support on the earlier chart. Its heat evolution, both later
jets, and the closed kernels all use the prescribed rows of the later comparison. -/
theorem closedStrongLine_directional_heat_identity_from_slice_jets
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {s d : ℝ} (hsd : s < d) (hd : d < h) (L : ℝ)
    (X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n))) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    let D (n : ℕ) (t : ℝ) (w : N → ℝ) (x : N) :=
      (g n t).inner x (gradientFun (g n t) (y n 0 t) x) (gradientFun (g n t) w x)
    let P (n : ℕ) := kernelEvolution (g n) (K n) s
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (K n) (h - 1) h (p n),
    let S := X.closedNoncollapsedPresentation hh g hg p L hN
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ (g₀ : SmoothRiemannianMetric (𝓡 j) M) (z : M) (m : Set M → ℝ)
      (c : RegularSliceComparison g₀ z (fun i => S.metric i d) (S.sliceKernel d) m),
      (∀ B ∈ 𝓝 z, 0 < m B) →
      ∀ (g₁ : SmoothRiemannianMetric (𝓡 k) A) (e : ℕ → A → N)
        (he : ∀ i, IsLocalDiffeomorph (𝓡 k) 𝓘(ℝ, E) ∞ (e i)), (∀ i, Injective (e i)) →
        MetricCInfConvergenceOnCompacts
          (fun i => localPullMetric (S.metric (c.seq i) s) (e i) (he i)) g₁ g₁ →
      ∀ a : A → ℝ, ContMDiff (𝓡 k) 𝓘(ℝ) ∞ a → HasCompactSupport a →
        let ψ i := (e i).extend a 0
        let row (i : ℕ) := X.seq (c.seq i)
        let g₂ := g₀.restrictOpen c.domain
        let F (i : ℕ) := ![y (row i) 0 d, P (row i) (ψ i) d]
        ∀ [SigmaCompactSpace A] [SigmaCompactSpace c.domain]
          (u k₀ : A → ℝ) (v : Fin 2 → c.domain → ℝ),
          ContMDiff (𝓡 k) 𝓘(ℝ) ∞ u →
          (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (y (row i) 0 s)) →
          (∀ z : A, MapCInfConvergenceOnCompacts (extChartAt (𝓡 k) z).target
            (fun i => scalarOnE (I := 𝓡 k) z (y (row i) 0 s ∘ e i))
            (scalarOnE (I := 𝓡 k) z u)) →
          (∀ᶠ i in atTop, Continuous (fun a => K (row i) (c.embed i ⟨z,c.contains⟩) d (e i a) s)) →
          TendstoLocallyUniformly (fun i a => K (row i) (c.embed i ⟨z,c.contains⟩) d (e i a) s)
            k₀ atTop →
          (∀ᶠ i in atTop, ∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F i l)) →
          (∀ l, ContMDiff (𝓡 j) 𝓘(ℝ) ∞ (v l)) →
          (∀ l (b : c.domain), MapCInfConvergenceOnCompacts (extChartAt (𝓡 j) b).target
            (fun i => scalarOnE (I := 𝓡 j) b (F i l ∘ c.embed i)) (scalarOnE (I := 𝓡 j) b (v l))) →
          (∃ U : c.domain → ℝ, ContinuousAt U ⟨z,c.contains⟩ ∧
            TendstoLocallyUniformly (fun i b => P (row i) (D (row i) s (ψ i)) d (c.embed i b))
              U atTop) →
          (∫ b in tsupport a, k₀ b * g₁.inner b (gradientFun g₁ u b) (gradientFun g₁ a b)
            ∂riemannianVolumeMeasure (𝓡 k) A g₁) =
            g₂.inner ⟨z,c.contains⟩ (gradientFun g₂ (v 0) ⟨z,c.contains⟩)
              (gradientFun g₂ (v 1) ⟨z,c.contains⟩) := by
  intro K D P hN S hy g₀ z m c hm g₁ e he hin hg₁ a ha hC ψ row g₂ F _ _ u k₀ v
    hu hy₀ hj₀ hk hkc hf hv hjV hU
  obtain ⟨U, hUc, hleft⟩ := hU
  let z' : c.domain := ⟨z,c.contains⟩
  let V (b : c.domain) := g₂.inner b (gradientFun g₂ (v 0) b) (gradientFun g₂ (v 1) b)
  have hV : Continuous V := (contMDiff_g_inner_of_smooth_sections g₂
    ⟨_,gradientFun_smooth g₂ (hv 0)⟩ ⟨_,gradientFun_smooth g₂ (hv 1)⟩).continuous
  have hright := closedLine_actual_later_gradient_pairing (fun i => g (row i) d) g₂ c.embed
    c.localDiffeo c.metric (fun l i => F i l) v hf hv hjV
  have heq := closedStrongLine_two_chart_heat_limits_eq hh g hg p hlim y hsd.le hd L X hN hy
    g₀ z m c hm g₁ e he hin hg₁ a ha hC U V hUc hV.continuousAt hleft hright
  have hpoint := closedLine_moving_pole_directional_seed_of_eventually (fun i => g (row i))
    (fun i => K (row i)) s (fun _ => d) (fun i => c.embed i z') (Eventually.of_forall fun _ => hsd)
    e he hin g₁ hg₁ (fun i => y (row i) 0 s) u a k₀ hy₀ hu ha hC hj₀ hk hkc
  have hp := (tendstoLocallyUniformlyOn_univ.mpr hleft).tendsto_at (mem_univ z')
  exact (tendsto_nhds_unique hpoint hp).trans heq

end RicciFlow.VolumeDichotomy
