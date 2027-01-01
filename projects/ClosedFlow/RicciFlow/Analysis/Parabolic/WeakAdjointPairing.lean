/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HeatAdjoint
import RicciFlow.Geometry.Operator.LaplacianFamily
import RicciFlow.Analysis.DifferentialInequality.DistributionalGronwall
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import DifferentialGeometry.Analysis.Integration.Measure.Family.LocalVariation
import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-!
# Compact weak adjoint pairing for evolving Riemannian volume

A continuous nonnegative weak heat subsolution with one compact spatial support
pairs with a nonnegative adjoint supersolution according to Gronwall's inequality.
The adjoint uses the actual volume rate, half the metric trace of its time
derivative. No Ricci equation, completeness or global bound on the weight is used.

The metric and weight are smooth only at regular interior times and continuous
at ordinary endpoints. A singular kernel pole requires a separate limit theorem.
-/

noncomputable section

open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold Topology

namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
private theorem adjoint_continuousOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {J : Set ℝ} (hJ : IsOpen J)
    (hJreg : J ⊆ D.regular) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => heatAdjoint g u p.1 p.2) (J ×ˢ univ) := by
  have hd : ContinuousOn (fun p : ℝ × M => deriv (fun s => u s p.2) p.1)
      (J ×ˢ univ) := by
    intro p hp
    exact (DifferentialGeometry.timeDeriv_smoothAt
      (hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp))
      (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hgm (a : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) a p.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) a).baseSet) := by
    apply chartGramMatrix_joint_contMDiffOn
    intro p hp
    exact (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds (hJreg hp.1))).contMDiffWithinAt
  have htr := continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn hJ hgm
  exact (hd.neg.sub (RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_metricFamilySmoothOn
    hg hJ hJreg hu).continuousOn).sub ((continuousOn_const.mul htr).mul hu.continuousOn)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem slice_smooth {J : Set ℝ} (hJ : IsOpen J) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
  intro x
  exact (hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).curry_right

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem time_hasDerivAt {J : Set ℝ} (hJ : IsOpen J) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J) (x : M) :
    HasDerivAt (fun s => u s x) (deriv (fun s => u s x) t) t := by
  have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => u s x) t :=
    (hu.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
    (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((contMDiffAt_iff_contDiffAt.mp hs).differentiableAt (by simp)).hasDerivAt

omit [T2Space M] [SigmaCompactSpace M] in
private theorem test_support (η : ℝ → ℝ) (χ : M → ℝ) (w : ℝ → M → ℝ) :
    tsupport (fun p : ℝ × M => η p.1 * χ p.2 * w p.1 p.2) ⊆ tsupport η ×ˢ tsupport χ := by
  apply closure_minimal _ ((isClosed_tsupport η).prod (isClosed_tsupport χ))
  intro p hp
  constructor
  · by_contra hn
    exact hp (by simp [image_eq_zero_of_notMem_tsupport hn])
  · by_contra hn
    exact hp (by simp [image_eq_zero_of_notMem_tsupport hn])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem test_smooth {J : Set ℝ} (hJ : IsOpen J)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ J)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (J ×ˢ univ)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => η p.1 * χ p.2 * w p.1 p.2) := by
  apply contMDiff_of_tsupport
  intro p hp
  have ht := hηs ((test_support η χ w) hp).1
  exact (((contMDiff_iff_contDiff.mpr hη).contMDiffAt.comp p contMDiffAt_fst).mul
    (hχ.contMDiffAt.comp p contMDiffAt_snd)).mul
    (hw.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ p.2⟩))

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem test_adjoint
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) {x : M} (hχx : χ =ᶠ[𝓝 x] 1) :
    heatAdjoint g (fun s y => η s * χ y * w s y) t x =
      η t * heatAdjoint g w t x - deriv η t * w t x := by
  have hxone : χ x = 1 := hχx.eq_of_nhds
  have hws := slice_smooth hJ hw ht
  have hleft := ((contMDiff_const (c := η t)).mul hχ).mul hws
  have heq : (fun y => η t * χ y * w t y) =ᶠ[𝓝 x] (η t • w t) := by
    filter_upwards [hχx] with y hy
    simp only [hy, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  have hlap := laplacian_congr_of_eventuallyEq (LeviCivita (g t)) (g t)
    hleft.contMDiffAt (contMDiff_const.mul hws).contMDiffAt heq
  have hscale := laplacian_const_smul (LeviCivita (g t)) (g t) (η t)
    (hws.mdifferentiable (by simp)) (gradientFun_mdiffAt (g t) hws x)
  have hd := (((hη.differentiable (by simp) t).hasDerivAt).mul_const (χ x)).mul
    (time_hasDerivAt hJ hw ht x)
  have hdf : deriv (fun s => η s * χ x * w s x) t =
      deriv η t * χ x * w t x + η t * χ x * deriv (fun s => w s x) t := hd.deriv
  have hlf : laplacian (LeviCivita (g t)) (g t) (fun y => η t * χ y * w t y) x =
      η t * laplacian (LeviCivita (g t)) (g t) (w t) x := hlap.trans hscale
  dsimp only [heatAdjoint]
  rw [hdf, hlf, hxone]
  ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem test_adjoint_zero
    (g : ℝ → SmoothRiemannianMetric I M) (η : ℝ → ℝ) (χ : M → ℝ)
    (w : ℝ → M → ℝ) {t : ℝ} (ht : t ∉ tsupport η) (x : M) :
    heatAdjoint g (fun s y => η s * χ y * w s y) t x = 0 := by
  have ht0 := image_eq_zero_of_notMem_tsupport ht
  have htime : (fun s => η s * χ x * w s x) =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with s hs
    simp only [hs, Pi.zero_apply, zero_mul]
  have hd : deriv (fun s => η s * χ x * w s x) t = 0 := by
    rw [htime.deriv_eq, deriv_const]
  simp only [heatAdjoint, hd, ht0, zero_mul, laplacian_const, neg_zero, sub_zero, mul_zero]

omit [I.Boundaryless] in
private theorem compact_integrable (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : Continuous f) {K : Set M} (hK : IsCompact K)
    (hz : ∀ x ∉ K, f x = 0) : Integrable f (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hz)

private theorem time_mul_integrable {J : Set ℝ} (hJ : IsOpen J)
    {f ψ : ℝ → ℝ} (hf : ContinuousOn f J) (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ J) :
    Integrable (fun t => f t * ψ t) := by
  exact ((hf.mul hψ.continuousOn).continuous_of_tsupport_subset hJ
    (tsupport_mul_subset_right.trans hs)).integrable_of_hasCompactSupport hc.mul_left

/-- A continuous weak heat subsolution of fixed compact spatial support pairs
with a nonnegative adjoint supersolution by the exponential comparison law.
Both ordinary time endpoints are included; a singular Dirac pole is not. -/
theorem integral_mul_le_exp_of_weak_heat_subsolution
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {a b c : ℝ} (hab : a < b)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    {h w : ℝ → M → ℝ}
    (hh : ContinuousOn (fun p : ℝ × M => h p.1 p.2) (Icc a b ×ˢ univ))
    (hwc : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Icc a b ×ˢ univ))
    (hws : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) (Ioo a b ×ˢ univ))
    (hh0 : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ h t x)
    (hw0 : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ w t x)
    {K : Set M} (hK : IsCompact K) (hz : ∀ t ∈ Icc a b, ∀ x ∉ K, h t x = 0)
    (hweak : ∀ ζ : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ) →
      HasCompactSupport (Function.uncurry ζ) →
      tsupport (Function.uncurry ζ) ⊆ Ioo a b ×ˢ univ →
      (∀ t x, 0 ≤ ζ t x) →
      (∫ t, ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 0)
    (hadjoint : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ heatAdjoint g w t x)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (∫ x, h t x * w t x ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤
      Real.exp (c * (t - s)) *
        ∫ x, h s x * w s x ∂riemannianVolumeMeasure (I := I) (M := M) (g s) := by
  let F : ℝ → ℝ := fun r => ∫ x, h r x * w r x ∂riemannianVolumeMeasure (I := I) (M := M) (g r)
  let R : ℝ → ℝ := fun r => ∫ x, h r x * heatAdjoint g w r x
    ∂riemannianVolumeMeasure (I := I) (M := M) (g r)
  have hgm (J : Set ℝ) (hJ : J ⊆ D.carrier) (α : M) (i j : Fin (Module.finrank ℝ E)) :=
    (hg.chartGramMatrix_continuousOn_carrier α i j).mono (Set.prod_mono hJ Subset.rfl)
  have hFc : ContinuousOn F (Icc a b) :=
    continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
      (hgm _ hcarrier) _ (hh.mul hwc) hK
      (fun r hr x hx => by simp only [hz r hr x hx, zero_mul])
  have hhi := hh.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hAc := adjoint_continuousOn hg isOpen_Ioo hregular hws
  have hRc : ContinuousOn R (Ioo a b) :=
    continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
      (hgm _ (Ioo_subset_Icc_self.trans hcarrier)) _ (hhi.mul hAc) hK
      (fun r hr x hx => by simp only [hz r (Ioo_subset_Icc_self hr) x hx, zero_mul])
  apply RicciFlow.Analysis.exp_bound_of_distribution_le hab hFc _ hs ht hst
  intro η hη hηc hηs hη0
  obtain ⟨χ, hχ, hχc, hχone, _, hχrange⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) hK isOpen_univ (subset_univ K)
  let ζ : ℝ → M → ℝ := fun r x => η r * χ x * w r x
  have hζs : tsupport (Function.uncurry ζ) ⊆ tsupport η ×ˢ tsupport χ :=
    test_support η χ w
  have hζc : HasCompactSupport (Function.uncurry ζ) :=
    (hηc.prod hχc).of_isClosed_subset (isClosed_tsupport _) hζs
  have hζJ : tsupport (Function.uncurry ζ) ⊆ Ioo a b ×ˢ univ :=
    hζs.trans (Set.prod_mono hηs (subset_univ _))
  have hζ0 (r : ℝ) (x : M) : 0 ≤ ζ r x := by
    by_cases hr : r ∈ Ioo a b
    · exact mul_nonneg (mul_nonneg (hη0 r) (hχrange (mem_range_self x)).1) (hw0 r hr x)
    · have he : η r = 0 := image_eq_zero_of_notMem_tsupport (fun q => hr (hηs q))
      simp only [ζ, he, zero_mul, le_refl]
  have hi := hweak ζ (test_smooth isOpen_Ioo hη hηs hχ hws) hζc hζJ hζ0
  have hident (r : ℝ) :
      (∫ x, h r x * (heatAdjoint g ζ r x - c * ζ r x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g r)) =
        η r * R r - F r * (deriv η r + c * η r) := by
    by_cases hr : r ∈ Ioo a b
    · have hhcont : Continuous (h r) := hhi.comp_continuous
        (continuous_const.prodMk continuous_id) (fun x => ⟨hr, mem_univ x⟩)
      have hwcont : Continuous (w r) := (slice_smooth isOpen_Ioo hws hr).continuous
      have haCont : Continuous (heatAdjoint g w r) := hAc.comp_continuous
        (continuous_const.prodMk continuous_id) (fun x => ⟨hr, mem_univ x⟩)
      have hfint := compact_integrable (g r) (f := fun x => h r x * w r x) (hhcont.mul hwcont) hK
        (fun x hx => by simp only [hz r (Ioo_subset_Icc_self hr) x hx, zero_mul])
      have hrint := compact_integrable (g r) (f := fun x => h r x * heatAdjoint g w r x)
        (hhcont.mul haCont) hK
        (fun x hx => by simp only [hz r (Ioo_subset_Icc_self hr) x hx, zero_mul])
      calc
        _ = ∫ x, η r * (h r x * heatAdjoint g w r x) -
            (h r x * w r x) * (deriv η r + c * η r)
              ∂riemannianVolumeMeasure (I := I) (M := M) (g r) := by
          apply integral_congr_ae
          filter_upwards [] with x
          by_cases hx : x ∈ K
          · have hc : χ =ᶠ[𝓝 x] 1 := hχone.filter_mono (nhds_le_nhdsSet hx)
            rw [test_adjoint g isOpen_Ioo hη hχ hws hr hc]
            change h r x * (η r * heatAdjoint g w r x - deriv η r * w r x -
              c * (η r * χ x * w r x)) = _
            rw [show χ x = 1 from hc.eq_of_nhds]
            ring
          · simp only [hz r (Ioo_subset_Icc_self hr) x hx, zero_mul, mul_zero, sub_self]
        _ = _ := by
          rw [integral_sub (hrint.const_mul (η r)) (hfint.mul_const (deriv η r + c * η r)),
            integral_const_mul, integral_mul_const]
    · have hn : r ∉ tsupport η := fun q => hr (hηs q)
      have hzero (x : M) := test_adjoint_zero g η χ w hn x
      have he : η r = 0 := image_eq_zero_of_notMem_tsupport hn
      simp only [hzero, ζ, he, zero_mul, mul_zero, sub_self, integral_zero,
        deriv_of_notMem_tsupport hn, zero_add]
  have hψ : Continuous (fun r => deriv η r + c * η r) :=
    (hη.continuous_deriv (by simp)).add (continuous_const.mul hη.continuous)
  have hψs : tsupport (fun r => deriv η r + c * η r) ⊆ tsupport η :=
    (tsupport_add ..).trans (union_subset tsupport_deriv_subset tsupport_mul_subset_right)
  have hψc : HasCompactSupport (fun r => deriv η r + c * η r) :=
    hηc.of_isClosed_subset (isClosed_tsupport _) hψs
  have hFi := time_mul_integrable isOpen_Ioo (hFc.mono Ioo_subset_Icc_self)
    hψ hψc (hψs.trans hηs)
  have hRi : Integrable (fun r => η r * R r) := by
    simpa only [mul_comm] using time_mul_integrable isOpen_Ioo hRc hη.continuous hηc hηs
  have hR0 : 0 ≤ ∫ r, η r * R r := by
    apply integral_nonneg
    intro r
    by_cases hr : r ∈ Ioo a b
    · exact mul_nonneg (hη0 r) (integral_nonneg (fun x =>
        mul_nonneg (hh0 r hr x) (hadjoint r hr x)))
    · have he : η r = 0 := image_eq_zero_of_notMem_tsupport (fun q => hr (hηs q))
      simp only [he, zero_mul, Pi.zero_apply, le_refl]
  simp_rw [hident] at hi
  rw [integral_sub hRi hFi] at hi
  linarith

end RicciFlow.Analysis.Parabolic
