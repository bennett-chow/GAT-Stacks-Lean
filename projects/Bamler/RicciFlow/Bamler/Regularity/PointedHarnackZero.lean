/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.PointedEntropyConvergence
import RicciFlow.Analysis.Entropy.SlicePerelmanIntegral
import RicciFlow.Analysis.Entropy.SlicePerelmanSmooth
import RicciFlow.Geometry.Compactness.PointedZeroIntegral
import RicciFlow.Analysis.Heat.Evolving.PointedKernelMass
import RicciFlow.Analysis.Heat.Evolving.KernelRicciPseudolocality
import RicciFlow.Pseudolocality.Kernel.SharedOutputConsumer
import RicciFlow.Pseudolocality.Compactness.PointedMassPositivity
import RicciFlow.Pseudolocality.Compactness.PointedHarnackUniformConvergence
import RicciFlow.Pseudolocality.Compactness.PointedLimitHarnackSign

/-!
# The same kernel limit has zero Perelman density

Original-reference Nash entropy at any larger admitted scale forces the
source W-entropies to zero at the smaller scale. The actual Harnack signs and
compact pointed integral
convergence then force zero Perelman density of the same smooth kernel
limit at that scale. No global entropy integral of the limit is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Entropy
open RicciFlow.Bamler.Entropy
open RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- Actual Ricci geometry and Nash convergence at any larger admitted
entropy scale produce positivity, the Harnack sign, and zero Harnack density
of the SAME smooth kernel limit at the smaller scale. The entropy reference
may be the oldest source face; the density scale is strictly smaller. -/
theorem kernel_limit_harnack_sign_and_eq_zero_of_nash_at_scale
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (v : ℝ × L.space.M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (hv0 : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 ≤ v z)
    (hcompact : ∀ Q, Q ⊆ Ioo 0 T ×ˢ univ → IsCompact Q → TendstoUniformlyOn
      (fun n z => K (L.subseq (φ n)) (X.obj (L.subseq (φ n))).basepoint 0
        (L.maps.map (φ n) z.2) (-z.1)) v atTop Q)
    (hcharts : ∀ c : OpenPartialHomeomorph (ℝ × L.space.M)
        (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
        (fun n z => K (L.subseq (φ n)) (X.obj (L.subseq (φ n))).basepoint 0
          (L.maps.map (φ n) (c.symm z).2) (-(c.symm z).1))
        (fun z => v (c.symm z)))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
      HasDerivAt (fun s => v (s, x))
        (laplacian (LeviCivita (L.flow (-t))) (L.flow (-t)) (fun y => v (t, y)) x -
          metricScalarAt (L.flow (-t)) x * v (t, x)) t)
    (hcurv : ∀ a b : ℝ, 0 < a → a < b → b < T → ∃ R : ℝ,
      ∀ t ∈ Icc a b, ∀ x : L.space.M,
        normSq0S (L.flow (-t)) x 4 (metricRm04At (L.flow (-t)) x) ≤ R)
    {τ ℓ : ℝ} (hτ : 0 < τ) (hτℓ : τ < ℓ) (hℓ : ℓ ≤ T)
    (hN : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-ℓ) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    (∀ t ∈ Ioo 0 T, ∀ x : L.space.M, 0 < v (t, x)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
        slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t x ≤ 0) ∧
      (∀ x : L.space.M,
        slicePerelmanV (L.flow (-τ)) (fun y => v (τ, y)) τ x = 0) := by
  let S (i : ℕ) : SolutionOn (I := I) (M := (X.obj i).M)
      (RealTimeInterval.closed (-T) 0 (by linarith)) := { base.metric := g i }
  have hS (i : ℕ) : IsSolutionOn (S i) :=
    (hflow i).isSolutionOn (uniqueDiffOn_Icc (neg_lt_zero.mpr hT))
  let u := fun i => Pseudolocality.terminalDensity (K i) (X.obj i).basepoint 0
  have hu (i : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ) := by
    have hh := Pseudolocality.terminalDensity_contMDiffOn
      (hK i).smooth le_rfl (X.obj i).basepoint
    exact hh.mono (fun z hz =>
      ⟨⟨hz.1.1, by simpa only [zero_sub, neg_neg] using hz.1.2.le⟩, mem_univ _⟩)
  have hup (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : (X.obj i).M) : 0 < u i t x :=
    Pseudolocality.terminalDensity_pos (hK i) le_rfl
      ⟨ht.1, by simpa only [zero_sub, neg_neg] using ht.2.le⟩ (X.obj i).basepoint x
  have hm := L.kernel_limit_mass_eq_one hflow K hK hφ hv.continuousOn hcompact
  have hp := L.positive_density_limit_of_mass_one v hv heq hv0 hm hcurv
  have hp' : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 < v z := fun z hz => hp z.1 hz.1 z.2
  have hV (i : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) (x : (X.obj i).M) :
      slicePerelmanV (g i (-t)) (u i t) t x ≤ 0 := by
    have hR := Pseudolocality.ricciOutputs_of_full_kernel (S i) (hS i)
      (neg_lt_zero.mpr hT) (Subset.refl _) (Subset.refl _)
      (hflow i).metric_local_extension (hK i)
    have hh := hR.harnack 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩ (X.obj i).basepoint t
      ⟨ht.1, by simpa only [zero_sub, neg_neg] using ht.2.le⟩ x
    rw [RicciFlow.Pseudolocality.Kernel.terminalV_eq_slicePerelmanV] at hh
    simpa only [S, u, zero_sub] using hh
  have hc : ∀ c : OpenPartialHomeomorph (ℝ × L.space.M)
        (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
        (fun n z => u (L.subseq (φ n)) (c.symm z).1 (L.maps.map (φ n) (c.symm z).2))
        (fun z => v (c.symm z)) := by
    simpa only [u, Pseudolocality.terminalDensity, zero_sub] using hcharts
  refine ⟨hp, L.harnack_density_limit_nonpos hS u φ hφ v hu hup hv hp' hc hV, ?_⟩
  have ht : τ ∈ Ioo 0 T := ⟨hτ, by linarith⟩
  have hphys : -τ ∈ Icc (-T) 0 := ⟨by linarith [ht.2], by linarith⟩
  let w := fun i => slicePerelmanV (g i (-τ)) (u i τ) τ
  let wLim := slicePerelmanV (L.flow (-τ)) (fun y => v (τ, y)) τ
  have hus (i : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i τ) :=
    (hu i).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨ht, mem_univ y⟩)
  have hw (i : ℕ) : Continuous (w i) :=
    (contMDiff_slicePerelmanV (g i (-τ)) (hus i) (hup i τ ht) hτ).continuous
  have hwLim : Continuous wLim :=
    (contMDiff_slicePerelmanV (L.flow (-τ))
      (hv.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨ht, mem_univ y⟩)) (hp τ ht) hτ).continuous
  have hi (i : ℕ) : Integrable (w i)
      (riemannianVolumeMeasure I (X.obj i).M (g i (-τ))) := by
    let : IsFiniteMeasure (riemannianVolumeMeasure I (X.obj i).M (g i (-τ))) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g i (-τ))
    exact (hw i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW := (tendsto_pointedWEntropy_and_integral_dissipation_zero_of_nash_at_scale
    hflow K hK hτ hτℓ hℓ hN).1
  have htotal : Tendsto
      (fun n => ∫ y, w (L.subseq (φ n)) y
        ∂riemannianVolumeMeasure I (X.obj (L.subseq (φ n))).M
          (g (L.subseq (φ n)) (-τ))) atTop (𝓝 (0 : ℝ)) := by
    have hidentity (i : ℕ) :
        (∫ y, w i y ∂riemannianVolumeMeasure I (X.obj i).M (g i (-τ))) =
          densityWEntropy (g i (-τ)) τ (fun y => K i (X.obj i).basepoint 0 y (-τ)) := by
      have hueq : u i τ = (fun y => K i (X.obj i).basepoint 0 y (-τ)) := by
        funext y
        simp only [u, Pseudolocality.terminalDensity, zero_sub]
      exact (integral_slicePerelmanV_eq_densityWEntropy
        (g i (-τ)) (hus i) (hup i τ ht) hτ).trans
        (congrArg (densityWEntropy (g i (-τ)) τ) hueq)
    simp_rw [hidentity]
    exact hW.comp (L.strictMono.comp hφ).tendsto_atTop
  obtain ⟨C, hC, _⟩ := L.exists_slice_metric_convergence hphys φ hφ
  exact RicciFlow.Geometry.Compactness.eq_zero_of_nonpos_pointed_integrals_tendsto_zero
    (L.sliceMaps (-τ) φ hφ) C hC w wLim hw hwLim (fun i x => hV i τ ht x) hi
    (L.original_harnack_density_tendstoLocallyUniformly_at_time hS u φ hφ v
      hu hup hv hp' hc ht) htotal


/-- Legacy doubled-scale projection with its original public contract. -/
theorem kernel_limit_harnack_sign_and_eq_zero_of_nash
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, PreconnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (g i) (Icc (-T) 0))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (v : ℝ × L.space.M → ℝ)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (hv0 : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 ≤ v z)
    (hcompact : ∀ Q, Q ⊆ Ioo 0 T ×ˢ univ → IsCompact Q → TendstoUniformlyOn
      (fun n z => K (L.subseq (φ n)) (X.obj (L.subseq (φ n))).basepoint 0
        (L.maps.map (φ n) z.2) (-z.1)) v atTop Q)
    (hcharts : ∀ c : OpenPartialHomeomorph (ℝ × L.space.M)
        (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
        (fun n z => K (L.subseq (φ n)) (X.obj (L.subseq (φ n))).basepoint 0
          (L.maps.map (φ n) (c.symm z).2) (-(c.symm z).1))
        (fun z => v (c.symm z)))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
      HasDerivAt (fun s => v (s, x))
        (laplacian (LeviCivita (L.flow (-t))) (L.flow (-t)) (fun y => v (t, y)) x -
          metricScalarAt (L.flow (-t)) x * v (t, x)) t)
    (hcurv : ∀ a b : ℝ, 0 < a → a < b → b < T → ∃ R : ℝ,
      ∀ t ∈ Icc a b, ∀ x : L.space.M,
        normSq0S (L.flow (-t)) x 4 (metricRm04At (L.flow (-t)) x) ≤ R)
    {τ : ℝ} (hτ : 0 < τ) (h2τ : 2 * τ ≤ T)
    (hN : Tendsto (fun i => pointedNashEntropy (g i) (K i) (-(2 * τ)) 0
      (X.obj i).basepoint) atTop (𝓝 0)) :
    (∀ t ∈ Ioo 0 T, ∀ x : L.space.M, 0 < v (t, x)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
        slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t x ≤ 0) ∧
      (∀ x : L.space.M,
        slicePerelmanV (L.flow (-τ)) (fun y => v (τ, y)) τ x = 0) := by
  exact kernel_limit_harnack_sign_and_eq_zero_of_nash_at_scale
    L hflow K hK φ hφ v hv hv0 hcompact hcharts heq hcurv hτ
    (show τ < 2 * τ by linarith) h2τ hN

end RicciFlow.Bamler.Regularity
