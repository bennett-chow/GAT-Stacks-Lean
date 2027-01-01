/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalPositivity.Interval
import RicciFlow.Geometry.Operator.Family.DriftContinuity

/-! # Noncompact strong maximum principle for the actual smooth metric -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- Strong positivity and backward zero propagation on a possibly noncompact
connected manifold. The operator is the actual Levi-Civita Laplacian and drift.
The solution is only continuous at the initial time, and the terminal time
uses its one-sided derivative. No completeness or global solution bound is used. -/
theorem strong_maximum_principle_of_smooth_metric
    (g : ℝ → SmoothRiemannianMetric I M) {s T : ℝ} (hT : s < T)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Icc s T ×ˢ univ))
    (X : ℝ → (x : M) → TangentSpace I x)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (Icc s T ×ˢ univ))
    (u : ℝ → M → ℝ)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc s T ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s T ×ˢ univ))
    (hu_nonneg : ∀ t ∈ Icc s T, ∀ x, 0 ≤ u t x)
    (V : ℝ → M → ℝ) (ell : ℝ)
    (hV : ∀ t ∈ Icc s T, ∀ x, ell ≤ V t x)
    (hu_super : ∀ t ∈ Ioc s T, ∀ x,
      V t x * u t x ≤ derivWithin (fun q => u q x) (Icc s T) t -
        (laplacian (LeviCivita (g t)) (g t) (u t) x +
          (g t).inner x (X t x) (gradientFun (g t) (u t) x))) :
    (∀ c : M, 0 < u T c → ∀ y : M, 0 < u T y) ∧
    (∀ a b : ℝ, s ≤ a → a < b → b ≤ T →
      ∀ c : M, 0 < u a c → ∀ y : M, 0 < u b y) ∧
    (∀ y : M, u T y = 0 → ∀ t ∈ Icc s T, ∀ x : M, u t x = 0) := by
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    { metric := g
      connection := fun t => LeviCivita (g t)
      metricCompatible := fun t => by
        simpa [LeviCivita] using leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  have hgradcont : ∀ rho : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ rho →
      ContinuousOn (fun p : ℝ × M => (G.metric p.1).inner p.2
        (gradientFun (G.metric p.1) rho p.2) (gradientFun (G.metric p.1) rho p.2))
        (Icc s T ×ˢ univ) := by
    intro rho hrho
    have hfixed : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (fun _ : ℝ => rho)) (Icc s T ×ˢ univ) :=
      (hrho.comp contMDiff_snd).contMDiffOn
    exact (contMDiffOn_gradient_energy_of_joint_metric_within g hg hfixed).continuousOn
  have hheatcont : ∀ rho : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ rho →
      ContinuousOn (fun p : ℝ × M => heatOperatorWithDrift G p.1 (X p.1) rho p.2)
        (Icc s T ×ˢ univ) := by
    intro rho hrho
    have hfixed : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (fun _ : ℝ => rho)) (Icc s T ×ˢ univ) :=
      (hrho.comp contMDiff_snd).contMDiffOn
    exact (contMDiffOn_laplacian_of_joint_metric_within g hg hfixed).continuousOn.add
      (continuousOn_drift_on_fixed_test g X hX hrho)
  have huslice : ∀ t ∈ Ioc s T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
    intro t ht
    exact hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨ht, mem_univ x⟩)
  have hutime : ∀ t ∈ Icc s T, s < t → ∀ x,
      DifferentiableWithinAt ℝ (fun q => u q x) (Icc s T) t := by
    intro t ht htpos x
    have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun q => u q x) (Ioc s T) :=
      hu.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun q hq => ⟨hq, mem_univ x⟩)
    apply (hc.contDiffOn.differentiableOn (by simp) t ⟨htpos, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htpos),
      self_mem_nhdsWithin] with q hq hq'
    exact ⟨hq, hq'.2⟩
  have huspace : ∀ t ∈ Icc s T, s < t → ∀ x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) x :=
    fun t ht htpos => (huslice t ⟨htpos, ht.2⟩).mdifferentiable (by simp)
  have hugrad : ∀ t ∈ Icc s T, s < t → ∀ x,
      MDiffAt (T% fun y : M => gradientFun (G.metric t) (u t) y) x :=
    fun t ht htpos x => gradientFun_mdiffAt (g t) (huslice t ⟨htpos, ht.2⟩) x
  have hsuper : ∀ t ∈ Icc s T, s < t → ∀ x,
      V t x * u t x ≤ derivWithin (fun q => u q x) (Icc s T) t -
        heatOperatorWithDrift G t (X t) (u t) x :=
    fun t ht htpos x => hu_super t ⟨htpos, ht.2⟩ x
  refine ⟨?_, ?_, ?_⟩
  · intro c hc y
    exact terminal_positive_everywhere_on G X hgradcont hheatcont u hu_cont hu_nonneg
      hutime huspace hugrad V ell hV hsuper hT hc y
  · intro a b hsa hab hbT c hc y
    exact positive_on_later_slices G X hgradcont hheatcont u hu_cont hu_nonneg
      hutime huspace hugrad V ell hV hsuper hsa hab hbT hc y
  · intro y hy
    exact zero_on_past_of_terminal_zero G X hgradcont hheatcont u hu_cont hu_nonneg
      hutime huspace hugrad V ell hV hsuper hT hy

end RicciFlow.Analysis.Parabolic
