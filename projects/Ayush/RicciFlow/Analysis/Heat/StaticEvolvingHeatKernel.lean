/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingKernelUniqueness
import RicciFlow.Analysis.Heat.StaticSemigroupApproximateIdentity
import DifferentialGeometry.Analysis.Heat.Kernel.Approximation
import DifferentialGeometry.Analysis.Heat.Kernel.Regularity
import DifferentialGeometry.Analysis.Heat.Kernel.Smoothness

/-!
# The static heat kernel satisfies the evolving heat-kernel contract

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 3.7,
displays (3.9)–(3.11), for the constant family `g_t ≡ g` on a compact connected boundaryless
manifold. The evolving heat-kernel contract
`RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel` is the only analytic hypothesis of the
evolving case of journal Theorem 3.36 in this repository. This file proves that it holds for
constant families. The kernel is the static heat kernel
`staticHeatDensity g x t y s = H_g(t - s, x, y)`, where `H_g` is the spectral heat kernel of the
pinned DifferentialGeometry library.

Main results:
- `isEvolvingHeatKernel_staticHeatDensity`: every field of the contract, on every slab `[a, b]`.
  The adjoint equation uses `Δ_y H(τ, x, ·) = Δ_x H(τ, ·, y)` (`laplacian_heatKernel_symm`, from
  symmetry of `H` and uniqueness of time derivatives) and the vanishing of the volume rate of a
  constant family (`volumeRateWithin_const`).
- `compactEvolvingHeatKernelConclusion_const`: existence and uniqueness on the kernel domain;
  uniqueness is the general `IsEvolvingHeatKernel.eqOn_kernelDomain`.
- `eqOn_staticHeatDensity_of_isEvolvingHeatKernel`: every kernel satisfying the contract for a
  constant family is the static heat kernel on the kernel domain.

So the conditional evolving theorems are non-vacuous: their hypotheses hold for every static
metric with nonnegative Ricci curvature (`Bamler.SmoothFlow` consumer
`RicciFlow.Bamler.MetricFlow.SmoothFlowEvolvingStatic`).
-/

open MeasureTheory ProbabilityTheory Set Filter Function
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [local instance] borelOf

/-- For a constant family the endpoint-safe half trace of the time derivative of the metric
vanishes. -/
theorem volumeRateWithin_const (g : SmoothRiemannianMetric I M) (a b s : ℝ) (y : M) :
    volumeRateWithin (fun _ : ℝ => g) a b s y = 0 := by
  unfold volumeRateWithin
  have h : (Matrix.of fun i j =>
      derivWithin (fun _ : ℝ => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g y y i j)
        (Icc a b) s) = 0 := by
    ext i j
    simp
  rw [h]
  simp

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M]
  (g : SmoothRiemannianMetric I M)

/-- The kernel evolution of the static density is integration against the static conjugate
heat-kernel measures (the identity at equal times). -/
theorem kernelEvolution_staticHeatDensity {s t : ℝ} (hst : s ≤ t) (φ : M → ℝ) (x : M) :
    kernelEvolution (fun _ : ℝ => g) (staticHeatDensity g) s φ t x =
      ∫ y, φ y ∂staticHeatKernel g s t x := by
  have := borelSpace_borelOf M
  rcases hst.eq_or_lt with rfl | hlt
  · rw [kernelEvolution_self, staticHeatKernel_self, Kernel.id_apply, integral_dirac]
  · rw [integral_staticHeatKernel g hlt]
    simp only [kernelEvolution, hlt.ne', ↓reduceIte]
    rfl

/-- **The two Laplacians of the heat kernel agree**: `Δ_y H(τ, x, ·) = Δ_x H(τ, ·, y)` for
`τ > 0`. Both are the time derivative of `H(·, x, y) = H(·, y, x)` at `τ`. -/
theorem laplacian_heatKernel_symm {τ : ℝ} (hτ : 0 < τ) (x y : M) :
    laplacian (DifferentialGeometry.Geometry.Connection.LeviCivita g) g
        (fun z => heatKernel g τ x z) y =
      laplacian (DifferentialGeometry.Geometry.Connection.LeviCivita g) g
        (fun z => heatKernel g τ z y) x := by
  have hf : (fun z => heatKernel g τ x z) = fun z => heatKernel g τ z x :=
    funext fun z => heatKernel_symm g τ x z
  rw [hf]
  have h1 := heatKernel_hasDerivAt g hτ y x
  have h2 := heatKernel_hasDerivAt g hτ x y
  have hfun : (fun s => heatKernel g s y x) = fun s => heatKernel g s x y :=
    funext fun s => heatKernel_symm g s y x
  rw [hfun] at h1
  exact h1.unique h2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Continuous functions are integrable against the Riemannian volume of `g`. -/
private theorem integrable_volume_of_continuous {φ : M → ℝ} (hφ : Continuous φ) :
    Integrable φ (riemannianVolumeMeasure I M g) := by
  have := borelSpace_borelOf M
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact hφ.integrable_of_hasCompactSupport (.of_compactSpace _)

variable [ConnectedSpace M]

/-- The static kernel evolution of continuous data converges uniformly to the data as the time
decreases to the initial time. -/
theorem eventually_dist_kernelEvolution_staticHeatDensity_lt {s : ℝ} {φ : M → ℝ}
    (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≥] s, ∀ x,
      dist (kernelEvolution (fun _ : ℝ => g) (staticHeatDensity g) s φ t x) (φ x) < ε := by
  have h := eventually_dist_integral_staticHeatKernel_lt g hφ hε
  have hmap : Tendsto (fun t => t - s) (𝓝[≥] s) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 := ((continuous_sub_right s).tendsto s).mono_left
        (nhdsWithin_le_nhds (s := Ici s))
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ici.mp ht))
  filter_upwards [hmap.eventually h, self_mem_nhdsWithin] with t ht hts x
  have h1 := ht s x
  rw [show s + (t - s) = t by ring] at h1
  rwa [kernelEvolution_staticHeatDensity g hts]

/-- The static kernel evolution of continuous data is smooth at positive times. -/
theorem contMDiffOn_kernelEvolution_staticHeatDensity {s b : ℝ} {φ : M → ℝ}
    (hφ : Continuous φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution (fun _ : ℝ => g) (staticHeatDensity g) s φ))
      (Ioc s b ×ˢ (univ : Set M)) := by
  intro p hp
  set c : ℝ := (s + p.1) / 2 with hc
  have hsc : s < c := by rw [hc]; linarith [hp.1.1]
  have hcp : c < p.1 := by rw [hc]; linarith [hp.1.1]
  have hcb : c ≤ b + 1 := by linarith [hp.1.2]
  have hS := isHeatOnStationary_integral_staticHeatKernel g hsc hcb
    (integrable_volume_of_continuous g hφ)
  have hopen : IsOpen (Ioo c (b + 1) ×ˢ (univ : Set M)) := isOpen_Ioo.prod isOpen_univ
  have hmem : p ∈ Ioo c (b + 1) ×ˢ (univ : Set M) :=
    ⟨⟨hcp, by linarith [hp.1.2]⟩, mem_univ _⟩
  have hat := hS.jointSmooth.contMDiffAt (hopen.mem_nhds hmem)
  refine (hat.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
    (show s < p.1 from hp.1.1)] with q hq
  exact kernelEvolution_staticHeatDensity g (le_of_lt (show s < q.1 from hq)) φ q.2

/-- The static kernel evolution of continuous data is a classical solution of the heat equation
of `g` on `[s, b]` with initial value `φ`. -/
theorem isHeatSolution_kernelEvolution_staticHeatDensity {s b : ℝ} (φ : M → ℝ)
    (hφ : Continuous φ) :
    IsHeatSolution (fun _ : ℝ => g) s b φ
      (kernelEvolution (fun _ : ℝ => g) (staticHeatDensity g) s φ) where
  continuous := by
    intro p hp
    rcases hp.1.1.eq_or_lt with h0 | hlt
    · obtain ⟨t₀, x₀⟩ := p
      have h0' : s = t₀ := h0
      subst h0'
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have hfst : Tendsto (fun q : ℝ × M => q.1) (𝓝[Icc s b ×ˢ univ] (s, x₀)) (𝓝[≥] s) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with q hq
          exact hq.1.1
      have h1 := hfst.eventually
        (eventually_dist_kernelEvolution_staticHeatDensity_lt g hφ (half_pos hε))
      have hsnd : Tendsto (fun q : ℝ × M => φ q.2) (𝓝[Icc s b ×ˢ univ] (s, x₀))
          (𝓝 (φ x₀)) :=
        ((hφ.tendsto x₀).comp (continuous_snd.tendsto (s, x₀))).mono_left nhdsWithin_le_nhds
      have h2 := hsnd.eventually (Metric.ball_mem_nhds (φ x₀) (half_pos hε))
      filter_upwards [h1, h2] with q hq1 hq2
      have hq1' := hq1 q.2
      have hq2' : dist (φ q.2) (φ x₀) < ε / 2 := Metric.mem_ball.mp hq2
      have e0 : Function.uncurry (kernelEvolution (fun _ : ℝ => g) (staticHeatDensity g) s φ)
          (s, x₀) = φ x₀ := kernelEvolution_self _ _ _ _ _
      rw [e0]
      calc dist (Function.uncurry
              (kernelEvolution (fun _ : ℝ => g) (staticHeatDensity g) s φ) q) (φ x₀)
          ≤ dist (kernelEvolution (fun _ : ℝ => g) (staticHeatDensity g) s φ q.1 q.2) (φ q.2) +
              dist (φ q.2) (φ x₀) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hq1' hq2'
        _ = ε := add_halves ε
    · have hc := (contMDiffOn_kernelEvolution_staticHeatDensity g (b := b) hφ).continuousOn p
        ⟨⟨hlt, hp.1.2⟩, hp.2⟩
      refine hc.mono_of_mem_nhdsWithin ?_
      refine mem_nhdsWithin.mpr ⟨{q : ℝ × M | s < q.1},
        isOpen_lt continuous_const continuous_fst, hlt,
        fun q hq => ⟨⟨hq.1, hq.2.1.2⟩, mem_univ _⟩⟩
  spatialC2 t ht := by
    have h := contMDiff_integral_staticHeatKernel g ht.1 hφ
    have hfun : kernelEvolution (fun _ : ℝ => g) (staticHeatDensity g) s φ t =
        fun x => ∫ y, φ y ∂staticHeatKernel g s t x :=
      funext fun x => kernelEvolution_staticHeatDensity g ht.1.le φ x
    rw [hfun]
    exact h.of_le (by simp)
  equation t ht x := by
    set c : ℝ := (s + t) / 2 with hc
    have hsc : s < c := by rw [hc]; linarith [ht.1]
    have hct : c < t := by rw [hc]; linarith [ht.1]
    have hcb : c ≤ b := by linarith [ht.2]
    have hS := isHeatOnStationary_integral_staticHeatKernel g hsc hcb
      (integrable_volume_of_continuous g hφ)
    have he := hS.equation t (show t ∈ Ioo c b from ⟨hct, ht.2⟩) x
    have hfun : kernelEvolution (fun _ : ℝ => g) (staticHeatDensity g) s φ t =
        fun x => ∫ y, φ y ∂staticHeatKernel g s t x :=
      funext fun x => kernelEvolution_staticHeatDensity g ht.1.le φ x
    refine (he.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds ht.1] with r hr
      exact kernelEvolution_staticHeatDensity g hr.le φ x
    · rw [hfun]
      simp only [zero_mul, add_zero]
      rfl
  initial x := kernelEvolution_self _ _ _ _ _

/-- **The static heat kernel satisfies the evolving heat-kernel contract.** On a compact
connected boundaryless manifold, `K(x,t;y,s) = H_g(t - s, x, y)` satisfies every field of
`IsEvolvingHeatKernel` for the constant family `g_t ≡ g` on every time slab `[a, b]`. -/
theorem isEvolvingHeatKernel_staticHeatDensity (a b : ℝ) :
    IsEvolvingHeatKernel (fun _ : ℝ => g) a b (staticHeatDensity g) where
  smooth := by
    intro p hp
    refine ⟨{q | q.2.1 < q.1.1},
      (isOpen_lt continuous_snd.fst continuous_fst.fst).mem_nhds hp.2.1,
      kernelUncurry (staticHeatDensity g), ?_, fun q _ => rfl⟩
    have hι : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
        (fun q : (ℝ × M) × (ℝ × M) => (q.1.1 - q.2.1, (q.1.2, q.2.2))) :=
      (contMDiff_fst.fst.sub contMDiff_snd.fst).prodMk
        (contMDiff_fst.snd.prodMk contMDiff_snd.snd)
    exact (contMDiffOn_heatKernel g).comp hι.contMDiffOn
      (fun q hq => ⟨Set.mem_Ioi.mpr (sub_pos.mpr hq), mem_univ _⟩)
  positive s t _ hst _ x y := heatKernel_pos g (sub_pos.mpr hst) x y
  forward s t _ hst _ x y := by
    have h := (heatKernel_hasDerivAt g (sub_pos.mpr hst) x y).comp t
      ((hasDerivAt_id' t).sub_const s)
    exact (h.congr_deriv (mul_one _)).hasDerivWithinAt
  adjoint s t _ hst _ x y := by
    have hτ : 0 < t - s := sub_pos.mpr hst
    have h := (heatKernel_hasDerivAt g hτ x y).comp s ((hasDerivAt_id' s).const_sub t)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    rw [volumeRateWithin_const]
    change _ = -laplacian (DifferentialGeometry.Geometry.Connection.LeviCivita g) g
      (fun z => heatKernel g (t - s) x z) y - 0 * heatKernel g (t - s) x y
    rw [laplacian_heatKernel_symm g hτ x y]
    ring
  integrableEarlier s t _ hst _ x φ hφ := by
    have := borelSpace_borelOf M
    exact (((continuous_heatKernel_uncurry g (sub_pos.mpr hst)).comp
      (continuous_const.prodMk continuous_id)).mul hφ).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  integrableLater s t _ hst _ y φ hφ := by
    have := borelSpace_borelOf M
    exact (((continuous_heatKernel_uncurry g (sub_pos.mpr hst)).comp
      (continuous_id.prodMk continuous_const)).mul hφ).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  mass s t _ hst _ x := integral_heatKernel g (sub_pos.mpr hst) x
  composition s r t _ hsr hrt _ x y := by
    have h := heatKernel_convolution g (sub_pos.mpr hsr) (sub_pos.mpr hrt) x y
    rw [sub_add_sub_cancel] at h
    exact h.symm
  solvesContinuousData s _ φ hφ := isHeatSolution_kernelEvolution_staticHeatDensity g φ hφ
  uniqueContinuousData s _ φ hφ u hu t ht x := by
    have hsol := isHeatSolution_kernelEvolution_staticHeatDensity g (b := b) (s := s) φ hφ
    exact eq_of_heat_of_heat (leviCivitaFamily (fun _ : ℝ => g)) (u := u)
      (w := kernelEvolution (fun _ : ℝ => g) (staticHeatDensity g) s φ) hu.continuous
      hsol.continuous hu.spatialC2 hsol.spatialC2 hu.equation hsol.equation
      (fun x => (hu.initial x).trans (hsol.initial x).symm) t ht x
  smoothPositiveTimeData s _ φ hφ := contMDiffOn_kernelEvolution_staticHeatDensity g hφ
  uniformInitial s _ φ hφ := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(eventually_dist_kernelEvolution_staticHeatDensity_lt g hφ hε).filter_mono
      (nhdsWithin_mono _ fun t ht => Set.mem_Ici.mpr ht.1.le)] with t ht x
    rw [dist_comm]
    exact ht x
  smoothInitial s hs φ hφ := by
    have h := contMDiffOn_integral_staticHeatKernel_Icc g s ⟨φ, hφ⟩ (sub_pos.mpr hs.2)
    have hτ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × M => (q.1 - s, q.2)) :=
      (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
    refine (h.comp hτ.contMDiffOn (fun q hq =>
      ⟨⟨sub_nonneg.mpr hq.1.1, by linarith [hq.1.2]⟩, mem_univ _⟩)).congr ?_
    intro q hq
    change kernelEvolution (fun _ : ℝ => g) (staticHeatDensity g) s φ q.1 q.2 =
      ∫ y, φ y ∂staticHeatKernel g s (s + (q.1 - s)) q.2
    rw [show s + (q.1 - s) = q.1 by ring]
    exact kernelEvolution_staticHeatDensity g hq.1.1 φ q.2
  weakEarlier t ht x φ hφ := by
    have hmap : Tendsto (fun s => t - s) (𝓝[Ico a t] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 := ((continuous_sub_left t).tendsto t).mono_left
          (nhdsWithin_le_nhds (s := Ico a t))
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr hs.2
    exact (tendsto_integral_heatKernel_mul_of_continuous g hφ x).comp hmap
  weakLater s _ y φ hφ := by
    have hmap : Tendsto (fun t => t - s) (𝓝[Ioc s b] s) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 := ((continuous_sub_right s).tendsto s).mono_left
          (nhdsWithin_le_nhds (s := Ioc s b))
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr ht.1
    refine Tendsto.congr (fun t => ?_)
      ((tendsto_integral_heatKernel_mul_of_continuous g hφ y).comp hmap)
    change ∫ x, heatKernel g (t - s) y x * φ x ∂riemannianVolumeMeasure I M g =
      ∫ x, heatKernel g (t - s) x y * φ x ∂riemannianVolumeMeasure I M g
    congr 1
    funext x
    rw [heatKernel_symm g (t - s) y x]

/-- **The evolving heat-kernel existence-and-uniqueness contract holds for constant families**
on a compact connected boundaryless manifold, on every time slab `[a, b]`. -/
theorem compactEvolvingHeatKernelConclusion_const (a b : ℝ) :
    CompactEvolvingHeatKernelConclusion (fun _ : ℝ => g) a b :=
  (isEvolvingHeatKernel_staticHeatDensity g a b).compactEvolvingHeatKernelConclusion

/-- **The heat kernel of a constant family is the static heat kernel**: every kernel satisfying
the evolving heat-kernel contract for `g_t ≡ g` on `[a, b]` equals `H_g(t - s, x, y)` at all
`a ≤ s < t ≤ b`. -/
theorem eqOn_staticHeatDensity_of_isEvolvingHeatKernel {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel (fun _ : ℝ => g) a b K) :
    EqOn (kernelUncurry K) (kernelUncurry (staticHeatDensity g)) (kernelDomain M a b) :=
  (isEvolvingHeatKernel_staticHeatDensity g a b).eqOn_kernelDomain hK

end RicciFlow.Analysis.Heat.SmoothKernel

end
