/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedKernel
import RicciFlow.Analysis.Heat.Evolving.NormalPolynomialAmplitudes
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialJointParameter
import RicciFlow.Analysis.Heat.Evolving.NormalKernelSpatialSmooth
import RicciFlow.Analysis.Manifold.ChartJetManifoldParameter
import RicciFlow.Analysis.Manifold.ChartJetJointContinuity

/-!
# Actual normalized kernel value on the spatial diagonal

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- The actual normalized diagonal kernel tends to one. Continuity of the
actual correction through its zero-length integral and the exact leading
parametrix amplitude suffice; no unproved Gaussian bound is used. -/
theorem NormalParametrixAtlas.correctedKernel_normalized_diagonal
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {T : ℝ} (hT : T ∈ Ioc a z) (p : M) :
    Tendsto (fun s => (4 * Real.pi * (T - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      d.correctedKernel b q₀ g Q N a z s (T, p, p)) (𝓝[Ico a T] T) (𝓝 (1 : ℝ)) := by
  let V := fun s x => d.heatPotential b g Q N s T (fun r v =>
    normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z (r, v) (s, p)) x
  let P := Icc a T
  let f : ℝ → P → M → ℝ := fun r s x =>
    normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z (r, x) (s.val, p)
  obtain ⟨hF, hcF⟩ := d.residualResolvent_spatial_observations b q₀ g hJ₀ hJ hg Q hQ
    (m := 0) (by simpa only [Nat.cast_zero] using hN) hKJ hJJ₀
  have hsK (s : P) : s.val ∈ Icc a z := ⟨s.property.1, s.property.2.trans hT.2⟩
  have hf : ∀ r ∈ Icc a z, ∀ s : P, ContMDiff I 𝓘(ℝ, ℝ) (0 : ℕ) (f r s) :=
    fun r hr s => hF (⟨r, hr⟩, (⟨s.val, hsK s⟩, p))
  let k : Icc a z × P → Icc a z × (Icc a z × M) :=
    fun w => (w.1, (⟨w.2.val, hsK w.2⟩, p))
  have hk : Continuous k :=
    continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).subtype_mk
      (fun w : Icc a z × P => hsK w.2)).prodMk continuous_const)
  have hc : Continuous (fun w : Icc a z × P => finiteChartJetObservation d.cores 0
      (f w.1.val w.2) (hf w.1.val w.1.property w.2)) := hcF.comp (f := k) hk
  obtain ⟨hV, hcV⟩ := d.heatPotential_variable_endpoints_observations b g hJ₀ hJ hg Q N 0
    hKJ hJJ₀ f hf hc (fun s : P => s.val) (fun _ : P => T)
    continuous_subtype_val continuous_const hsK (fun _ => Ioc_subset_Icc_self hT)
    (fun s => s.property.2)
  have hCV : ContinuousOn (fun s => V s p) (Icc a T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hh := continuous_uncurry_of_finiteChartObservation d.cores d.cover 0
      (fun s : P => V s.val) hV hcV
    exact hh.comp (f := fun s : P => (s, p)) (continuous_id.prodMk continuous_const)
  have hz : V T p = 0 := by
    simp only [V, NormalParametrixAtlas.heatPotential, intervalIntegral.integral_same]
  have hVL : Tendsto (fun s => V s p) (𝓝[Ico a T] T) (𝓝 (0 : ℝ)) := by
    have hh := (hCV T ⟨hT.1.le, le_rfl⟩).mono (show Ico a T ⊆ Icc a T from Ico_subset_Icc_self)
    simpa only [ContinuousWithinAt, hz] using hh
  let A := fun s => normalParametrixAmplitude g d.coefficients d.domain d.radius N s (T, p, p)
  have hCA : Continuous A :=
    (contMDiffOn_normalParametrixAmplitude g d.coefficients d.isOpen_domain d.base d.radius N
      d.smooth_phase
      (fun j _ => d.smooth_coefficients j) d.cutoff_zero).continuousOn.comp_continuous
      (f := fun s : ℝ => (s, (T, p, p))) (continuous_id.prodMk continuous_const)
      (fun _ => d.full_base T (hKJ (Ioc_subset_Icc_self hT)) p)
  have hA : A T = 1 := normalParametrixAmplitude_diagonal g d.coefficients d.radius_pos N T p
    (d.diagonal T (hKJ (Ioc_subset_Icc_self hT)) p).1
    (d.diagonal T (hKJ (Ioc_subset_Icc_self hT)) p).2
  have hAL : Tendsto A (𝓝[Ico a T] T) (𝓝 (1 : ℝ)) := by
    simpa only [hA] using (hCA.continuousAt (x := T)).tendsto.mono_left
      (show 𝓝[Ico a T] T ≤ 𝓝 T from nhdsWithin_le_nhds)
  have hpref : Continuous (fun s : ℝ =>
      (4 * Real.pi * (T - s)) ^ ((Module.finrank ℝ E : ℝ) / 2)) :=
    (Real.continuous_rpow_const (by positivity)).comp
      (continuous_const.mul (continuous_const.sub continuous_id))
  have hPL := hpref.continuousAt.tendsto.mono_left
    (show 𝓝[Ico a T] T ≤ 𝓝 T from nhdsWithin_le_nhds)
  have hsum := hAL.add (hPL.mul hVL)
  simp only [mul_zero, add_zero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  symm
  change _ * (normalParametrix g d.coefficients d.domain d.radius N s (T, p, p) + V s p) = _
  rw [mul_add]
  congr 1
  rw [normalParametrix_eq_gaussian_mul_amplitude]
  simp only [gaussianPhase, riemannianEDistOf_self, ENNReal.toReal_zero,
    zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  have hpos : 0 < 4 * Real.pi * (T - s) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hs.2)
  rw [← mul_assoc, neg_div, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]

end HeatParametrix
