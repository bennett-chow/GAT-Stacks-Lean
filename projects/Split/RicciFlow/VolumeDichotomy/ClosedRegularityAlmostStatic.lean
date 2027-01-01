/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedRegularityCutoffIntegrals
import RicciFlow.VolumeDichotomy.ClosedScalarCutoffTransfer
import RicciFlow.VolumeDichotomy.BamlerUnitRegularity

/-! # Almost staticity on closed approximators from the shrinker's scalar test -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


open Function RicciFlow.Bamler.Structure
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [SigmaCompactSpace N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
private theorem interval_kernel_test_le [CompactSpace N]
    {J : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J)
    {l u v : ℝ} (huv : u < v) (hwin : Icc u v ⊆ Ioo l 0)
    {K : KernelFunction N} (hK : IsEvolvingHeatKernel S.base.metric l 0 K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric l 0) (p : N) (F : ℝ → N → ℝ)
    (hF : ContinuousOn (uncurry F) (Icc u v ×ˢ univ)) {b : ℝ}
    (hb : ∀ t ∈ Icc u v, (∫ y, F t y ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ b) :
    (∫ t in u..v, ∫ y, F t y ∂conjugateKernelMeasure S.base.metric K 0 p t) ≤ (v-u)*b := by
  have ht := hwin ⟨le_rfl,huv.le⟩
  have hh := hK.continuousOn_conjugate_moving_integral hg (ht.1.trans ht.2) le_rfl p
    (hwin.trans Ioo_subset_Icc_self) F hF
  have hi := (show ContinuousOn _ (uIcc u v) by
    simpa only [uIcc_of_le huv.le] using hh).intervalIntegrable
    (μ := volume)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on huv.le hi (intervalIntegrable_const (c := b)) hb

omit [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- Uniform smooth convergence in genuine comparison charts, Peng Lu
compactness and stochastic minimality transfer the model's scalar mean
bound to all three almost-staticity tests. No a priori bound on the closed
scalar upper tails or on the closed Ricci energies is assumed. -/
theorem eventually_almostStatic_of_model_scalar_means [CompactSpace N]
    (hLu : PengLuConjugateKernelCompactness E M N) (hdim : Module.finrank ℝ E = 4)
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) {l q η u v : ℝ} (hq : 0 < q) (p : M)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hpast : 2 / η ≤ splittingStart 0 η 1 - l)
    (hu : splittingEnd 0 η 1 ≤ u) (huv : u < v) (hv : v < 0)
    (J : ℕ → RealTimeInterval) (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := N) (J j))
    (hS : ∀ j, IsSolutionOn (S j)) (hslab : ∀ j, Icc l 0 ⊆ (J j).regular)
    (Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (K : ℕ → KernelFunction N)
    (hK : ∀ j, IsEvolvingHeatKernel (S j).base.metric l 0 (K j))
    (cmp : InnerKernelComparison l 0 (localSignScaledMetric hn q hq)
      (fun j => (S j).base.metric) Φ)
    (hiR : ∀ t ∈ Icc u v,
      Integrable (metricScalarAt (localSignScaledMetric hn q hq t)) (μ p (t / q)))
    (hmodel : ∀ t ∈ Icc u v, (∫ x, metricScalarAt (localSignScaledMetric hn q hq t) x
      ∂μ p (t / q)) ≤ η / 4) : ∀ᶠ j in atTop, IsAlmostStatic (S j) (K j) 0 η 1 (Φ j p) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let G := localSignScaledMetric hn q hq
  let h := fun j => (S j).base.metric
  have hord := splitting_time_order (T := (0:ℝ)) hη.1 hη.2 zero_lt_one
  have hl₀ : l < splittingStart 0 η 1 := by linarith [div_pos (by norm_num : (0:ℝ) < 2) hη.1]
  have hlu := (hl₀.trans hord.1).trans_le hu
  have hl := hlu.trans (huv.trans hv)
  have hwin : Icc u v ⊆ Ioo l 0 := fun _ ht => ⟨hlu.trans_le ht.1,ht.2.trans_lt hv⟩
  have hsrc (j : ℕ) := nativeRicciFlowOn_of_solutionOn_regular_subset _ (hS j) (hslab j)
  have hsm (j : ℕ) := (hsrc j).locallySmooth l ⟨le_rfl,hl.le⟩ 0 ⟨hl.le,le_rfl⟩ hl.le
  have hcarrier (j : ℕ) : Icc l 0 ⊆ (J j).carrier := (hslab j).trans (J j).regular_subset
  have hkernel (j : ℕ) (t : ℝ) (ht : t ∈ Ioo l 0) := (hK j).restrict (hsm j) ht.1.le ht.2 le_rfl
  obtain ⟨k,hk,hraw⟩ := CandidateCanonicalLimitWitness.kernel_uniform_at_zero_of_comparison
    hLu μ hprob hmin hq hl h Φ K hsrc hkernel cmp p
  let D := RealTimeInterval.infiniteOpen q 0 hq
  have hGS := scalarBlowupMetric_isSolutionOn hn hq D (fun _ ht => ht)
  have hgr : Icc l 0 ⊆ D.regular := fun _ ht => ht.2.trans_lt hq
  have hg := nativeRicciFlowOn_of_solutionOn_regular_subset _ hGS hgr
  have hR : ContinuousOn (fun z : ℝ × M => metricScalarAt (G z.1) z.2) (Icc u v ×ˢ univ) :=
    hGS.scalarCont.mono (prod_mono (fun _ ht => (hwin ht).2.trans hq) Subset.rfl)
  have ht₀ : (0:ℝ) ∈ Icc l 0 := ⟨hl.le,le_rfl⟩
  let P := max 0 (metricScalarAt (G 0) p) + 1
  have hP : 0 < P := by dsimp [P]; linarith [le_max_left (0:ℝ) (metricScalarAt (G 0) p)]
  have hpole : ∀ᶠ j in atTop, (S j).scalar 0 (Φ j p) ≤ P := by
    have ht : Icc (0:ℝ) 0 ⊆ Icc l 0 := Icc_subset_Icc hl.le le_rfl
    have hj := eventually_scalar_sub_le_on_comparison_chart G cmp.extensionMetric h Φ cmp.reference
      (a := 0) (b := 0) le_rfl ((hg.locallySmooth 0 ht₀ 0 ht₀ le_rfl).contMDiffOn)
      (K := {p}) isCompact_singleton
      (fun d hd => (cmp.jets {p} isCompact_singleton 2 d hd).mono fun j hj t h => hj t (ht h))
      ((cmp.agrees {p} isCompact_singleton).mono fun j hj => by
        obtain ⟨U,ho,hCU,hUs,hm⟩ := hj
        exact ⟨⟨U,ho⟩,hCU,hUs,fun t hs => hm t (ht hs)⟩) zero_lt_one
    filter_upwards [hj] with j hj'
    have hh := (abs_le.mp (hj' 0 ⟨le_rfl,le_rfl⟩ p (mem_singleton p))).2
    change metricScalarAt (h j 0) (Φ j p) ≤ P
    dsimp only [P]
    linarith only [hh,le_max_right (0:ℝ) (metricScalarAt (G 0) p)]
  let B := 2*(P+η)
  have hB : 0 < B := by dsimp [B]; linarith [hη.1]
  let c := (v-u)*η/(4*B)
  have hlen := sub_pos.mpr huv
  have hc : 0 < c := div_pos (mul_pos hlen hη.1) (by positivity)
  let γ := c*η/2
  have hγ : 0 < γ := half_pos (mul_pos hc hη.1)
  obtain ⟨ζ,hs,hcpt,hr,hm⟩ := exists_unit_pole_kernel_cutoff μ hprob hmin hq hv p (a := u) hγ
  let ζj := fun j => transportedScalar (Φ j) (fun _ => ζ) 0
  let νj := fun j => conjugateKernelMeasure (h j) (K j) 0 (Φ j p)
  have hboth := cmp.eventually_cutoff_mass_and_scalar hdim huv.le hwin G h Φ K hg
    (fun j => hkernel j u (hwin ⟨le_rfl,huv.le⟩)) hR p _ (fun t => hprob p (t/q))
    k hk ζ hs hcpt hr (hraw _ hcpt u v hwin) (lt_min hγ (div_pos hη.1 (by norm_num : (0:ℝ)<4)))
  filter_upwards [hpole,hboth] with j hpolej hj
  obtain ⟨hζ,hζr,hcmp⟩ := hj
  have hZ (t : ℝ) (ht : t ∈ Icc u v) : (∫ y, ζj j y * (S j).scalar t y ∂νj j t) ≤ η/2 := by
    have hnn (x : M) : 0 ≤ metricScalarAt (G t) x := by
      dsimp only [G,localSignScaledMetric]
      rw [metricScalarAt_scaleMetric]
      exact mul_nonneg (inv_pos.mpr hq).le (scalarCanonicalScalar_nonneg hn
        (by have ht' := (hwin ht).2; exact (div_neg_of_neg_of_pos ht' hq).trans zero_lt_one) x)
    have hir := hiR t ht
    have hzint := hir.bdd_mul hs.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => (by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (hr x).1] using (hr x).2 : ‖ζ x‖ ≤ 1))
    have hm' := (integral_mono hzint hir (fun x => mul_le_of_le_one_left (hnn x) (hr x).2)).trans
      (hmodel t ht)
    change (∫ y, ζj j y * metricScalarAt (h j t) y ∂νj j t) ≤ η/2
    have hh := (abs_le.mp (hcmp t ht).2).2.trans (min_le_right γ (η/4))
    change (∫ y, ζj j y * metricScalarAt (h j t) y ∂νj j t) -
      (∫ x, ζ x * metricScalarAt (G t) x ∂μ p (t/q)) ≤ η/4 at hh
    linarith only [hh,hm']
  have hmass (t : ℝ) (ht : t ∈ Icc u v) : (∫ y, 1-ζj j y ∂νj j t) ≤ 2*γ := by
    have hh := (abs_le.mp (hcmp t ht).1).2.trans (min_le_left γ (η/4))
    change (∫ y, 1-ζj j y ∂νj j t) - (∫ x, 1-ζ x ∂μ p (t/q)) ≤ γ at hh
    linarith only [hh,hm t ht]
  have htj := (hwin.trans Ioo_subset_Icc_self).trans (hcarrier j)
  have hIz := interval_kernel_test_le (S j) huv hwin (hK j) (hsm j) (Φ j p)
    (fun t y => ζj j y * (S j).scalar t y)
    ((hζ.comp continuous_snd).continuousOn.mul
      ((hS j).scalarCont.mono (prod_mono htj Subset.rfl))) hZ
  have hIm := interval_kernel_test_le (S j) huv hwin (hK j) (hsm j) (Φ j p)
    (fun _ y => 1-ζj j y) (continuousOn_const.sub (hζ.comp continuous_snd).continuousOn) hmass
  let : Nonempty N := ⟨Φ j p⟩
  have hL (x : N) : -η ≤ (S j).scalar u x := by
    have hmin' := scalar_lower_bound_from_finite_past (S j) (hS j) hlu
      (fun _ ht => hcarrier j ⟨ht.1.le,ht.2.trans (huv.trans hv).le⟩)
      (fun _ ht => hslab j ⟨ht.1.le,ht.2.le.trans (huv.trans hv).le⟩) x
    apply le_trans _ hmin'
    rw [hdim]
    apply (le_div_iff₀ (by linarith : 0 < 2*(u-l))).mpr
    have hh := (div_le_iff₀ hη.1).mp (hpast.trans (sub_le_sub_right (hord.1.le.trans hu) l))
    change -η * (2*(u-l)) ≤ -(4:ℝ)
    nlinarith only [hh]
  have havg := closed_scalar_integral_le_cutoff (S j) (hS j) hdim (Φ j p) (hK j) (hsm j)
    (Ioo_subset_Icc_self.trans (hslab j)) hlu.le huv.le hv
    ((Icc_subset_Icc hlu.le le_rfl).trans (hcarrier j)) hL (ζj j) hζ hζr hc
  apply closed_almostStatic_of_later_scalar_integral (S j) (hS j) hdim (Φ j p) (hK j) (hsm j)
    (Ioo_subset_Icc_self.trans (hslab j))
    (Ioc_subset_Icc_self.trans (hcarrier j)) hη hpast hu huv hv
  apply havg.trans
  have hco : c * B = (v-u)*η/4 := by dsimp [c]; field_simp
  have hcost : (4*c)⁻¹ * ((v-u)*(2*γ)) = (v-u)*η/4 := by dsimp [γ]; field_simp
  have hE := mul_le_mul_of_nonneg_left (show 2*((S j).scalar 0 (Φ j p) - -η) ≤ B by
    dsimp only [B]; linarith only [hpolej]) hc.le
  have hh' := mul_le_mul_of_nonneg_left hIm (inv_pos.mpr (mul_pos (by norm_num : (0:ℝ)<4) hc)).le
  rw [hcost] at hh'
  rw [hco] at hE
  linarith only [hIz,hE,hh']

end RicciFlow.VolumeDichotomy
