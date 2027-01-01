/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ActualParametrixRemainder
import RicciFlow.Analysis.Heat.Evolving.CoreSignedPoleTransport
import RicciFlow.Analysis.Heat.Evolving.CoreResidualTransport
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer

/-! # The actual finite parametrix transported from a fixed closed core -/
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

/-- One fixed finite order of a localized actual atlas yields one compact signed
candidate on the target manifold, with actual weak pole, absolute mass and
residual estimates. The target manifold need not be compact. -/
theorem compact_core_fixed_parametrix_properties
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {J₀ J₁ : Set ℝ} (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J₁)
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J₁)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ r ∈ Icc a b, Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ =
      (g r).restrictOpen U)
    (y : U) {Q : Set M} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (n : ℕ) {s : ℝ} (hs : s ∈ Ico a b)
    (hz : ∀ r ∈ Icc a b, ∀ x ∉ Q,
      normalParametrix g d.coefficients d.domain d.radius n s (r, y.val, x) = 0) :
    let P := atlasParametrix basis g J₀ J₁ d n
    let q := fun r => (Subtype.val : V → N).extend
      (fun z : V => P (Φ.symm z).val r y.val s) 0
    ∃ L : Set N, IsCompact L ∧ L ⊆ V ∧
      (∀ r ∈ Ioc s b, ∀ z ∉ L, q r z = 0) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry q) (Ioc s b ×ˢ univ) ∧
      (∀ r ∈ Ioc s b, Integrable (q r) (riemannianVolumeMeasure J N (G r))) ∧
      (∃ B ≥ 0, ∀ᶠ r in 𝓝[Ioc s b] s,
        (∫ z, |q r z| ∂riemannianVolumeMeasure J N (G r)) ≤ B) ∧
      (∀ φ : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ φ →
        Tendsto (fun r => ∫ z, q r z * φ z ∂riemannianVolumeMeasure J N (G r))
          (𝓝[Ioc s b] s) (𝓝 (φ (Φ y).val))) ∧
      (∃ A ≥ 0, ∀ r ∈ Ioc s b, ∀ z,
        |fixedPoleResidual G q s b z r| ≤
          A * (r - s) ^ ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2)) := by
  classical
  intro P q
  let u : ℝ → M → ℝ := fun r x => P x r y.val s
  have hsm := atlasParametrix_kernelSmoothOn basis g d n hKJ
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s b ×ˢ univ) :=
    hsm.contMDiffOn_fixed_earlier_pole hs.1 y.val
  have hrab (r : ℝ) (hr : r ∈ Ioc s b) : r ∈ Icc a b := ⟨hs.1.trans hr.1.le, hr.2⟩
  have hzero : ∀ r ∈ Ioc s b, ∀ x ∉ Q, u r x = 0 :=
    fun r hr x hx => hz r (hrab r hr) x hx
  have hus (r : ℝ) (hr : r ∈ Ioc s b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨hr, mem_univ x⟩)
  have hsupp (r : ℝ) (hr : r ∈ Ioc s b) : tsupport (u r) ⊆ Q :=
    closure_minimal (fun x hx => by_contra fun h => hx (hzero r hr x h)) hQ.isClosed
  have huc (r : ℝ) (hr : r ∈ Ioc s b) : HasCompactSupport (u r) :=
    hQ.of_isClosed_subset isClosed_closure (hsupp r hr)
  obtain ⟨L, hL, hLV, hqL, hqsm, _, _⟩ :=
    RicciFlow.Topology.Manifold.smooth_compact_core_family_transport U V Φ y.val (Φ y).val
      hu hQ hQU hzero
  have hmass (r : ℝ) (hr : r ∈ Ioc s b) :=
    core_transport_integrable_absolute_mass (g r) (G r) U V Φ (hmetric r (hrab r hr))
      (hus r hr) (huc r hr) ((hsupp r hr).trans hQU)
  have hδ := atlasParametrix_signedApproximateIdentity basis g d n hKJ
  obtain ⟨B, hB, hBmass⟩ := hδ.2.1 s hs y.val
  refine ⟨L, hL, hLV, ?_, hqsm, fun r hr => (hmass r hr).1, ⟨B, hB, ?_⟩, ?_, ?_⟩
  · intro r hr z hzL
    exact image_eq_zero_of_notMem_tsupport (fun h => hzL (hqL r hr h))
  · filter_upwards [hBmass, self_mem_nhdsWithin] with r hr hrS
    exact (hmass r hrS).2.trans_le hr
  · apply core_transport_signed_weak_pole g G U V Φ
      (fun r hr => hmetric r (hrab r hr)) hQ hQU hzero y
    intro f hf _
    exact hδ.2.2 s hs y.val f hf.continuous
  · obtain ⟨A, hA, hR⟩ := atlasParametrix_residualBound basis g d n hab.le hKJ hg
    refine ⟨A, hA, ?_⟩
    intro r hr z
    apply abs_fixedPoleResidual_core_transport_le g G U V Φ (hmetric r (hrab r hr))
      (hus r hr) (huc r hr) ((hsupp r hr).trans hQU)
      (mul_nonneg hA (Real.rpow_nonneg (sub_pos.mpr hr.1).le _))
    intro x
    exact hR (b - a) s r hs.1 hr.1 hr.2 (by linarith [hs.1, hr.2]) x y.val

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
