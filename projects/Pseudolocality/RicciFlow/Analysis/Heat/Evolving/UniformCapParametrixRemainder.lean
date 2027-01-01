/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FixedCoreParametrix
import RicciFlow.Analysis.Heat.Evolving.CompactFiniteRemainder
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
  [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- A prototype residual constant is unchanged on every actual closed cap
agreeing on a collar of the support of this one fixed finite parametrix. The
cap's genuine mass-one kernel gives the exact signed Duhamel formula and the
original numerical remainder. No cap-dependent constant is chosen. -/
theorem finite_parametrix_remainder_on_agreeing_cap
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
    (n : ℕ) (hn : (Module.finrank ℝ E : ℝ) / 2 < n)
    {A : ℝ} (hA : 0 ≤ A)
    (hR : ResidualBound g (atlasParametrix basis g J₀ J₁ d n) a b n A (b - a))
    (hG : MetricFamilyLocallySmoothOn G a b)
    (K : KernelFunction N) (hK : IsEvolvingHeatKernel G a b K)
    {s : ℝ} (hs : s ∈ Ico a b)
    (hz : ∀ r ∈ Icc a b, ∀ x ∉ Q,
      normalParametrix g d.coefficients d.domain d.radius n s (r, y.val, x) = 0) :
    let P := atlasParametrix basis g J₀ J₁ d n
    let q := fun r => (Subtype.val : V → N).extend
      (fun z : V => P (Φ.symm z).val r y.val s) 0
    (∀ r ∈ Ioc s b, ∀ z,
      |fixedPoleResidual G q s b z r| ≤
        A * (r - s) ^ ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2)) ∧
    (∀ t ∈ Ioc s b, ∀ x : N,
      IntegrableOn (fun r => ∫ z, K x t z r * fixedPoleResidual G q s b z r
        ∂riemannianVolumeMeasure J N (G r)) (Ioo s t) ∧
      K x t (Φ y).val s - q t x = -(∫ r in Ioo s t, ∫ z,
        K x t z r * fixedPoleResidual G q s b z r ∂riemannianVolumeMeasure J N (G r)) ∧
      |K x t (Φ y).val s - q t x| ≤
        A / ((n : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2) *
          (t - s) ^ ((n : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2)) := by
  classical
  intro P q
  obtain ⟨L, hL, _, hzero, hqsm, hi, ⟨D, hD, hDmass⟩, hweak, _⟩ :=
    compact_core_fixed_parametrix_properties basis g G d hab hKJ hg U V Φ hmetric
      y hQ hQU n hs hz
  let u : ℝ → M → ℝ := fun r x => P x r y.val s
  have hsm :=
    (atlasParametrix_kernelSmoothOn basis g d n hKJ).contMDiffOn_fixed_earlier_pole hs.1 y.val
  have hslic (r : ℝ) (hr : r ∈ Ioc s b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) := by
    rw [← contMDiffOn_univ]
    exact hsm.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨hr, mem_univ x⟩)
  have hsupp (r : ℝ) (hr : r ∈ Ioc s b) : tsupport (u r) ⊆ Q := by
    apply closure_minimal _ hQ.isClosed
    intro x hx
    by_contra hxQ
    exact hx (hz r ⟨hs.1.trans hr.1.le, hr.2⟩ x hxQ)
  have hres (r : ℝ) (hr : r ∈ Ioc s b) (z : N) :
      |fixedPoleResidual G q s b z r| ≤
        A * (r - s) ^ ((n : ℝ) - (Module.finrank ℝ E : ℝ) / 2) := by
    apply abs_fixedPoleResidual_core_transport_le g G U V Φ
      (hmetric r ⟨hs.1.trans hr.1.le, hr.2⟩) (hslic r hr)
      (hQ.of_isClosed_subset isClosed_closure (hsupp r hr)) ((hsupp r hr).trans hQU)
      (mul_nonneg hA (Real.rpow_nonneg (sub_pos.mpr hr.1).le _))
    intro x
    exact hR s r hs.1 hr.1 hr.2 (by linarith [hs.1, hr.2]) x y.val
  refine ⟨hres, ?_⟩
  intro t ht x
  have hrem := compact_fixedPole_finite_remainder x (Φ y).val hG hK.smooth hqsm
    hL hzero hs.1 ht.1 ht.2
    (fun r hr z => hK.adjoint r t (hs.1.trans hr.1.le) hr.2 ht.2 x z)
    (fun r hr => ⟨by
      simpa only [mul_one, sliceVolume] using hK.integrableEarlier r t
        (hs.1.trans hr.1.le) hr.2 ht.2 x (fun _ => 1) continuous_const,
      fun z => (hK.positive r t (hs.1.trans hr.1.le) hr.2 ht.2 x z).le,
      hK.mass r t (hs.1.trans hr.1.le) hr.2 ht.2 x⟩)
    (fun f hf _ => hK.weakEarlier t ⟨hs.1.trans_lt ht.1, ht.2⟩ x f hf.continuous) hD
    (by
      filter_upwards [hDmass, self_mem_nhdsWithin] with r hr hrS
      exact ⟨hi r hrS, hr⟩)
    (fun f hf _ => hweak f hf) (by linarith : -1 < (n : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    (fun r hr z => hres r ⟨hr.1, hr.2.le.trans ht.2⟩ z)
  have he : (n : ℝ) - (Module.finrank ℝ E : ℝ) / 2 + 1 =
      (n : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2 := by ring
  exact ⟨hrem.2.1, hrem.2.2.1, by simpa only [he] using hrem.2.2.2⟩

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
