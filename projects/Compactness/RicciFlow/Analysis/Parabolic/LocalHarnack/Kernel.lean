/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalHarnack.Geometric
import DifferentialGeometry.Analysis.Heat.Kernel.Regularity
import DifferentialGeometry.Analysis.Heat.Kernel.Positivity

/-! # Local Harnack for the actual closed heat kernel -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Local geometric Harnack for the actual closed heat kernel. A simultaneous
positive time shift and positive additive regularization are removed by
continuity, so no connectedness or strict kernel positivity is required. -/
theorem local_heatKernel_harnack_from_center
    (g : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (o z : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (hscale : b * (κ + (r⁻¹) ^ 2) ≤ 1)
    (y : M) (hy : y ∈ riemannianBallOf g o r) :
    heatKernel g a o z ≤ (b / a) ^ localLiYauConstant (Module.finrank ℝ E) *
      Real.exp ((riemannianEDistOf g o y).toReal ^ 2 / (2 * (b - a))) *
        heatKernel g b y z := by
  have hreg (ε : ℝ) (hε : 0 < ε) :
      ε + heatKernel g (a + ε) o z ≤
        (b / a) ^ localLiYauConstant (Module.finrank ℝ E) *
          Real.exp ((riemannianEDistOf g o y).toReal ^ 2 / (2 * (b - a))) *
            (ε + heatKernel g (b + ε) y z) := by
    let D : RealTimeInterval :=
      { carrier := Ioi (-ε)
        regular := Ioi (-ε)
        initial := 0
        initial_mem := by simpa using neg_neg_of_pos hε
        regular_subset := Subset.rfl
        regular_isOpen := isOpen_Ioi
        regular_mem_nhds := fun ht => Ioi_mem_nhds ht }
    let u : ℝ → M → ℝ := fun s x => ε + heatKernel g (s + ε) x z
    have htime {s : ℝ} (hs : s ∈ D.carrier) : 0 < s + ε := by
      change -ε < s at hs
      linarith
    have hshift : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (p.1 + ε, p.2)) :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ) :=
      contMDiffOn_const.add ((contMDiffOn_heatKernel_left g z).comp
        hshift.contMDiffOn (fun p hp => ⟨htime hp.1, mem_univ _⟩))
    have hs : ∀ s : ℝ, s ∈ D.carrier → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) :=
      fun s hs => contMDiff_const.add (heatKernel_left_contMDiff g (htime hs) z)
    have hp : ∀ s : ℝ, s ∈ D.carrier → ∀ x : M, 0 < u s x :=
      fun s hs x => add_pos_of_pos_of_nonneg hε (heatKernel_nonneg g (htime hs) x z)
    have he : ∀ s : ℝ, s ∈ D.regular → ∀ x : M,
        HasDerivAt (fun t => u t x) (laplacian (LeviCivita g) g (u s) x) s := by
      intro s hs x
      have hf := heatKernel_left_contMDiff g (htime hs) z
      have hd := ((heatKernel_hasDerivAt g (htime hs) x z).comp s
        ((hasDerivAt_id s).add_const ε)).const_add ε
      have hl := laplacian_add_const (x := x) (LeviCivita g) g ε
        (Filter.Eventually.of_forall fun w => hf.mdifferentiable (by simp) w)
        ((gradientFun_contMDiffAt g hf.contMDiffAt).mdifferentiableAt (by simp))
      dsimp only [u]
      rw [hl]
      rw [mul_one] at hd
      exact hd
    exact local_heat_harnack_from_center g (RiemannianMetricComplete.of_compact g) hn
      u hu hs hp he ha hab (fun s hs => by change -ε < s; linarith [hs.1])
      hκ hr o hRic hscale y hy
  have ht (t : ℝ) (ht : 0 < t) (x : M) :
      Tendsto (fun ε : ℝ => ε + heatKernel g (t + ε) x z) (𝓝[>] 0)
        (𝓝 (heatKernel g t x z)) := by
    have hk := (heatKernel_hasDerivAt g ht x z).continuousAt
    have hmap : ContinuousAt (fun ε : ℝ => t + ε) 0 :=
      continuousAt_const.add continuousAt_id
    have hk' : ContinuousAt (fun ε : ℝ => heatKernel g (t + ε) x z) 0 :=
      (show ContinuousAt (fun s => heatKernel g s x z) (t + 0) by simpa using hk).comp
        hmap
    have hh : ContinuousAt (fun ε : ℝ => ε + heatKernel g (t + ε) x z) 0 :=
      continuousAt_id.add hk'
    simpa only [add_zero, zero_add] using hh.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto (ht a ha o)
    ((ht b (ha.trans hab) y).const_mul _) (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hreg ε hε)

end RicciFlow.Analysis.Parabolic
