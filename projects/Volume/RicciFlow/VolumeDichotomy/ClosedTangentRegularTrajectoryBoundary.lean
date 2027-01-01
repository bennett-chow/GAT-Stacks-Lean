/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRegularTrajectoryCorrection
import RicciFlow.VolumeDichotomy.ClosedTangentRegularTrajectoryPhase
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectedKernel
import RicciFlow.Analysis.Heat.Evolving.NormalPolynomialAmplitudes
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialJointParameter
import RicciFlow.Analysis.Heat.Evolving.NormalKernelSpatialSmooth
import RicciFlow.Analysis.Manifold.ChartJetManifoldParameter
import RicciFlow.Analysis.Manifold.ChartJetJointContinuity

/-!
# Continuity of the actual kernel correction through coincident times

The actual corrected kernel represents the constructed continuous-data
solution at every positive time gap. The original earlier slice volume and
original Volterra correction are retained throughout the actual integrals.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.VolumeDichotomy
open HeatParametrix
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

/-- The actual corrected kernel has the normalized short-time boundary along
a continuous pole curve differentiable at the terminal pole. -/
theorem regularTrajectory_correctedKernel_normalized_boundary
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
    {T : ℝ} (hT : T ∈ Ioc a z)
    (p : M) (γ : ℝ → M) (hcγ : Continuous γ)
    (hdγ : MDifferentiableAt 𝓘(ℝ) I γ T) (hγT : γ T = p) :
    Tendsto (fun s => (4 * Real.pi * (T - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      d.correctedKernel b q₀ g Q N a z s (T, γ s, p))
      (𝓝[Ico a T] T) (𝓝 (1 : ℝ)) := by
  let V := fun s => d.heatPotential b g Q N s T (fun r x =>
    normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
      (r, x) (s, γ s)) p
  have hVC : ContinuousOn V (Icc a T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (regularTrajectory_kernel_correction_continuous b q₀ g hJ₀ hJ hg Q hQ d hN
      hKJ hJJ₀ T ⟨hT.1.le, hT.2⟩).comp
      ((continuous_id.prodMk (hcγ.comp continuous_subtype_val)).prodMk continuous_const)
  have hVzero : V T = 0 := by
    change (∫ r in T..T, _) = 0
    exact intervalIntegral.integral_same
  have hVL : Tendsto V (𝓝[Ico a T] T) (𝓝 0) := by
    simpa only [hVzero] using (hVC T ⟨hT.1.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono T Ico_subset_Icc_self)
  let A := fun s => normalParametrixAmplitude g d.coefficients d.domain d.radius N
    s (T, γ s, p)
  have hAC : Continuous A :=
    (contMDiffOn_normalParametrixAmplitude g d.coefficients d.isOpen_domain d.base d.radius N
      d.smooth_phase (fun j _ => d.smooth_coefficients j)
      d.cutoff_zero).continuousOn.comp_continuous
      (f := fun s : ℝ => (s, (T, γ s, p)))
      (continuous_id.prodMk (continuous_const.prodMk (hcγ.prodMk continuous_const)))
      (fun s => d.full_base T (hKJ (Ioc_subset_Icc_self hT)) (γ s))
  have hAzero : A T = 1 := by
    change normalParametrixAmplitude g d.coefficients d.domain d.radius N T (T, γ T, p) = 1
    rw [hγT]
    exact normalParametrixAmplitude_diagonal g d.coefficients d.radius_pos N T p
      (d.diagonal T (hKJ (Ioc_subset_Icc_self hT)) p).1
      (d.diagonal T (hKJ (Ioc_subset_Icc_self hT)) p).2
  have hAL : Tendsto A (𝓝[Ico a T] T) (𝓝 1) := by
    simpa only [hAzero] using hAC.continuousAt.tendsto.mono_left
      (show 𝓝[Ico a T] T ≤ 𝓝 T from nhdsWithin_le_nhds)
  have hclock : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ => T - r) 0 :=
    ((hasDerivAt_id 0).const_sub T).differentiableAt.mdifferentiableAt
  have hcurve : MDifferentiableAt 𝓘(ℝ) I (fun r => γ (T - r)) 0 := by
    have hγAt : MDifferentiableAt 𝓘(ℝ) I γ (T - 0) := by
      simpa only [sub_zero] using hdγ
    exact hγAt.comp 0 hclock
  have hphase := regularTrajectory_fixed_slice_gaussian_phase_tendsto_zero b g Q d
    (hKJ (Ioc_subset_Icc_self hT)) p (fun r => γ (T - r)) hcurve
    (by simpa only [sub_zero] using hγT)
  have hback : Tendsto (fun s : ℝ => T - s) (𝓝[Ico a T] T) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [id_eq, sub_self] using
        ((hasDerivAt_id T).const_sub T).continuousAt.tendsto.mono_left
          (show 𝓝[Ico a T] T ≤ 𝓝 T from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr hs.2
  have hphase' : Tendsto (fun s : ℝ =>
      (riemannianEDistOf (g T) (γ s) p).toReal ^ 2 / (T - s))
      (𝓝[Ico a T] T) (𝓝 0) := by
    simpa only [Function.comp_def, sub_sub_cancel, riemannianEDistOf_comm (g T) p]
      using hphase.comp hback
  have hExp : Tendsto (fun s => Real.exp
      (-((riemannianEDistOf (g T) (γ s) p).toReal ^ 2) / (4 * (T - s))))
      (𝓝[Ico a T] T) (𝓝 1) := by
    have hh := Real.continuous_exp.continuousAt.tendsto.comp ((hphase'.div_const 4).neg)
    have heq : (fun s : ℝ => Real.exp
        (-((riemannianEDistOf (g T) (γ s) p).toReal ^ 2) / (4 * (T - s)))) =
        (fun s : ℝ => Real.exp
          (-((riemannianEDistOf (g T) (γ s) p).toReal ^ 2 / (T - s) / 4))) := by
      funext s
      congr 1
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [heq]
    simpa only [Function.comp_def, zero_div, neg_zero, Real.exp_zero] using hh
  have hPC : Continuous (fun s : ℝ =>
      (4 * Real.pi * (T - s)) ^ ((Module.finrank ℝ E : ℝ) / 2)) :=
    (Real.continuous_rpow_const (by positivity)).comp
      (continuous_const.mul (continuous_const.sub continuous_id))
  have hPL := hPC.continuousAt.tendsto.mono_left
    (show 𝓝[Ico a T] T ≤ 𝓝 T from nhdsWithin_le_nhds)
  have hsum := (hExp.mul hAL).add (hPL.mul hVL)
  simp only [mul_one, mul_zero, add_zero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  symm
  change _ * (normalParametrix g d.coefficients d.domain d.radius N s (T, γ s, p) + V s) = _
  rw [mul_add]
  congr 1
  rw [normalParametrix_eq_gaussian_mul_amplitude]
  simp only [gaussianPhase]
  have hpos : 0 < 4 * Real.pi * (T - s) :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hs.2)
  rw [← mul_assoc, ← mul_assoc, neg_div, ← Real.rpow_add hpos,
    add_neg_cancel, Real.rpow_zero, one_mul]

end RicciFlow.VolumeDichotomy
