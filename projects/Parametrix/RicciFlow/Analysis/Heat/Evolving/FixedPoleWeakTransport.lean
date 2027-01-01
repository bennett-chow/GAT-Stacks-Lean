/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Integration.CompactTransport
import RicciFlow.Analysis.Heat.Evolving.FixedPolePairingLimits
import Mathlib.Topology.TietzeExtension

/-!
# Signed weak poles under supported local isometries

A continuous test on the target has a continuous extension of its pullback from
the common compact support and the fixed pole. This suffices for the signed weak
law and avoids assumptions about other earlier poles or exterior geometry.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Manifold RicciFlow.Geometry.Integration
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The actual transported candidate retains the signed weak pole and the
absolute-mass bound, using only the local metric identity on the source. -/
theorem FixedPoleSignedApproximateIdentity.transport
    (e : PartialDiffeomorph I J M N ∞)
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    (u : ℝ → M → ℝ) {s b : ℝ} {y : M} (hy : y ∈ e.source)
    {C : Set M} (hC : IsCompact C) (hCs : C ⊆ e.source)
    (hs : ∀ r ∈ Ioc s b, tsupport (u r) ⊆ C)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s b ×ˢ univ))
    (hmetric : ∀ r ∈ Ioc s b, ∀ x ∈ e.source, ∀ v w : TangentSpace I x,
      (g r).inner x v w = (G r).inner (e x) (mfderiv I J e x v) (mfderiv I J e x w))
    (hδ : FixedPoleSignedApproximateIdentity g u s b y) :
    FixedPoleSignedApproximateIdentity G (compactTransport e u) s b (e y) := by
  have hq := contMDiffOn_compactTransport e u hC hCs hu hs
  have hc (r : ℝ) (hr : r ∈ Ioc s b) : Continuous (u r) :=
    hu.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hr, mem_univ _⟩)
  have hqc (r : ℝ) (hr : r ∈ Ioc s b) : Continuous (compactTransport e u r) :=
    hq.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hr, mem_univ _⟩)
  have hi (r : ℝ) (hr : r ∈ Ioc s b) :
      Integrable (compactTransport e u r) (sliceVolume G r) := by
    apply (integrable_compactTransport_iff e (g r) (G r) (hmetric r hr) u r
      ((hs r hr).trans hCs) (hc r hr).aestronglyMeasurable
      (hqc r hr).aestronglyMeasurable).mpr
    exact hδ.1 r hr
  refine ⟨hi, ?_, ?_⟩
  · obtain ⟨B, hB, hb⟩ := hδ.2.1
    refine ⟨B, hB, ?_⟩
    filter_upwards [hb, self_mem_nhdsWithin] with r hr hrS
    have he := integral_abs_compactTransport e (g r) (G r) (hmetric r hrS) u r
      ((hs r hrS).trans hCs) (hc r hrS).aestronglyMeasurable
      (hqc r hrS).aestronglyMeasurable
    exact he.trans_le hr
  · intro φ hφ
    let D := C ∪ {y}
    have hD : IsCompact D := hC.union isCompact_singleton
    have hDs : D ⊆ e.source := union_subset hCs (singleton_subset_iff.mpr hy)
    let φD : C(D, ℝ) := ⟨fun z => φ (e z), hφ.comp
      (e.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
        (fun z => hDs z.property))⟩
    obtain ⟨ψ, hψ⟩ := φD.exists_restrict_eq hD.isClosed
    have heq (z : M) (hz : z ∈ D) : ψ z = φ (e z) :=
      congrArg (fun f : C(D, ℝ) => f ⟨z, hz⟩) hψ
    have hlim := hδ.2.2 ψ ψ.continuous
    rw [heq y (mem_union_right C (mem_singleton y))] at hlim
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    let f (r : ℝ) (z : M) := u r z * ψ z
    have hsf : tsupport (f r) ⊆ C := by
      apply Subset.trans _ (hs r hr)
      exact closure_mono (fun z hz => left_ne_zero_of_mul hz)
    have htq : compactTransport e f r = fun z => compactTransport e u r z * φ z := by
      funext z
      by_cases hzt : z ∈ e.target
      · change e.target.indicator (fun z => u r (e.symm z) * ψ (e.symm z)) z =
          e.target.indicator (fun z => u r (e.symm z)) z * φ z
        rw [indicator_of_mem hzt, indicator_of_mem hzt]
        by_cases hzC : e.symm z ∈ C
        · rw [heq (e.symm z) (mem_union_left _ hzC)]
          exact congrArg (fun w => u r (e.symm z) * φ w) (e.right_inv hzt)
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hzC (hs r hr h)), zero_mul, zero_mul]
      · simp only [compactTransport, indicator_of_notMem hzt, zero_mul]
    have hfi : Integrable (f r) (sliceVolume g r) := by
      let : IsFiniteMeasureOnCompacts (sliceVolume g r) :=
        riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g r)
      exact ((hc r hr).mul ψ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hqi : Integrable (compactTransport e f r) (sliceVolume G r) := by
      rw [htq]
      obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
      exact (hi r hr).mul_bdd hφ.aestronglyMeasurable
        (Eventually.of_forall (fun z => hA z (mem_univ z)))
    have he := integral_compactTransport e (g r) (G r) (hmetric r hr) f r
      (hsf.trans hCs) hfi hqi
    rw [htq] at he
    exact he.symm

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
