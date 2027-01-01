/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.GreenCentered
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci

/-! Localized Bochner energy from actual gradient-length oscillation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
private theorem hessTensorAt_eq_hessianSec (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    hessTensorAt g f x = hessianSec (leviCivitaConnectionOfMetric g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) f hf x := by
  ext v
  have hv : v = Geometry.Curvature.vec2 (I := I) (v 0) (v 1) := by
    funext a
    fin_cases a <;> rfl
  rw [hv, hessTensorAt_apply, hessSec_inner_cov _ _ g
    (leviCivitaConnectionOfMetric_isLeviCivita g).1,
    hessFun_eq_cov_grad g hf]
  rfl

/-- The localized Bochner estimate controls actual invariant Hessian energy by
gradient-length oscillation and the Ricci lower bound. Harmonicity is local. -/
theorem integral_cutoff_hessian_energy_le_of_harmonic [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x)
    {U : Set M} (hU : IsOpen U) (hφU : tsupport φ ⊆ U)
    (hharm : ∀ x ∈ U, ΔG g ⟨u, hu⟩ x = 0) {κ : ℝ}
    (hRic : ricciBoundedBelowOn g (tsupport φ) (-κ)) (c : ℝ) :
    (∫ x, φ x * normSq0S g x 2 (hessTensorAt g u x) ∂riemannianVolumeMeasure I M g) ≤
      (1 / 2 : ℝ) * (∫ x, |ΔG g ⟨φ, hφ⟩ x| *
        |g.inner x (gradFun g u x) (gradFun g u x) - c|
          ∂riemannianVolumeMeasure I M g) +
      κ * (∫ x, φ x * g.inner x (gradFun g u x) (gradFun g u x)
        ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let e := normGradSqFun g u
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e := normGradSqFun_contMDiff g hu
  have hH : Continuous (fun x => normSq0S g x 2 (hessTensorAt g u x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ hu.contMDiffOn
      (mem_univ x)
  have hHφ : Integrable (fun x => φ x * normSq0S g x 2 (hessTensorAt g u x)) μ :=
    (hφ.continuous.mul hH).integrable_of_hasCompactSupport hφc.mul_right
  have hEφ : Integrable (fun x => φ x * e x) μ :=
    (hφ.continuous.mul he.continuous).integrable_of_hasCompactSupport hφc.mul_right
  have hΔφ : Integrable (fun x => φ x * ΔG g ⟨e, he⟩ x) μ :=
    (hφ.continuous.mul (Δ_g_contMDiff g ⟨e, he⟩).continuous).integrable_of_hasCompactSupport
      hφc.mul_right
  have hpoint (x : M) : φ x * normSq0S g x 2 (hessTensorAt g u x) ≤
      (1 / 2 : ℝ) * (φ x * ΔG g ⟨e, he⟩ x) + κ * (φ x * e x) := by
    by_cases hx : x ∈ tsupport φ
    · have hgrad : gradFun g (ΔG g ⟨u, hu⟩) x = 0 :=
        gradFun_eq_zero_of_eventuallyEq_zero g (by
          filter_upwards [hU.mem_nhds (hφU hx)] with y hy
          exact hharm y hy)
      have hb := bochner_pointwise_concrete_metric g hu x
      have hnorm : normSq0S g x 2 (hessTensorAt g u x) = chartHessFrobeniusSq g u x := by
        rw [hessTensorAt_eq_hessianSec g hu]
        exact hessSec_normSq g hu x
      rw [hgrad, map_zero, mul_zero, add_zero, ← hnorm] at hb
      have hric := hRic x hx (gradFun g u x)
      change -κ * e x ≤ _ at hric
      have hi : normSq0S g x 2 (hessTensorAt g u x) ≤
          (1 / 2 : ℝ) * ΔG g ⟨e, he⟩ x + κ * e x := by
        change ΔG g ⟨e, he⟩ x = _ at hb
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hi (hφ0 x)]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hz, zero_mul, mul_zero, add_zero, le_refl]
  have hΔφc : HasCompactSupport (ΔG g ⟨φ, hφ⟩) :=
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g ⟨φ, hφ⟩ hφc)
  have hcenter : Integrable (fun x => ΔG g ⟨φ, hφ⟩ x * (e x - c)) μ :=
    ((Δ_g_contMDiff g ⟨φ, hφ⟩).continuous.mul
      (he.continuous.sub continuous_const)).integrable_of_hasCompactSupport hΔφc.mul_right
  have habs : Integrable (fun x => |ΔG g ⟨φ, hφ⟩ x| * |e x - c|) μ := by
    simpa only [abs_mul] using hcenter.abs
  have hcentle : (∫ x, ΔG g ⟨φ, hφ⟩ x * (e x - c) ∂μ) ≤
      ∫ x, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ := by
    apply integral_mono hcenter habs
    intro x
    change ΔG g ⟨φ, hφ⟩ x * (e x - c) ≤ |ΔG g ⟨φ, hφ⟩ x| * |e x - c|
    simpa only [abs_mul] using le_abs_self (ΔG g ⟨φ, hφ⟩ x * (e x - c))
  change _ ≤ (1 / 2 : ℝ) * (∫ x, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ) +
    κ * (∫ x, φ x * e x ∂μ)
  calc
    _ ≤ ∫ x, (1 / 2 : ℝ) * (φ x * ΔG g ⟨e, he⟩ x) + κ * (φ x * e x) ∂μ :=
      integral_mono hHφ ((hΔφ.const_mul _).add (hEφ.const_mul _)) hpoint
    _ = (1 / 2 : ℝ) * (∫ x, ΔG g ⟨φ, hφ⟩ x * (e x - c) ∂μ) +
        κ * (∫ x, φ x * e x ∂μ) := by
      rw [integral_add (hΔφ.const_mul _) (hEφ.const_mul _), integral_const_mul,
        integral_const_mul, integral_test_laplacian_eq_integral_laplacian_test_sub_const
          g he hφ hφc c]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcentle
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)) le_rfl

/-- A nonnegative cutoff equal to one on A localizes the Bochner bound to a
compact buffer K. The cutoff Laplacian, not an assumed Hessian estimate, is bounded. -/
theorem setIntegral_hessian_energy_le_of_harmonic_cutoff [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    {A K U : Set M} (hA : MeasurableSet A) (hK : IsCompact K) (hU : IsOpen U)
    (hφK : tsupport φ ⊆ K) (hKU : K ⊆ U)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hφone : EqOn φ (fun _ => 1) A)
    {D κ : ℝ} (hκ : 0 ≤ κ) (hΔ : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D)
    (hharm : ∀ x ∈ U, ΔG g ⟨u, hu⟩ x = 0)
    (hRic : ricciBoundedBelowOn g (tsupport φ) (-κ)) (c : ℝ) :
    (∫ x in A, normSq0S g x 2 (hessTensorAt g u x) ∂riemannianVolumeMeasure I M g) ≤
      D / 2 * (∫ x in K, |g.inner x (gradFun g u x) (gradFun g u x) - c|
        ∂riemannianVolumeMeasure I M g) +
      κ * (∫ x in K, g.inner x (gradFun g u x) (gradFun g u x)
        ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let e := normGradSqFun g u
  have he : Continuous e := (normGradSqFun_contMDiff g hu).continuous
  have hH : Continuous (fun x => normSq0S g x 2 (hessTensorAt g u x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      continuousAt_normSq_hessTensorAt_of_contMDiffOn g isOpen_univ hu.contMDiffOn (mem_univ x)
  have hφc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport φ) hφK
  have hφE : Integrable (fun x => φ x * normSq0S g x 2 (hessTensorAt g u x)) μ :=
    (hφ.continuous.mul hH).integrable_of_hasCompactSupport hφc.mul_right
  have hzero (x : M) (hx : x ∉ K) : φ x = 0 ∧ ΔG g ⟨φ, hφ⟩ x = 0 := by
    have hxφ : x ∉ tsupport φ := fun hh => hx (hφK hh)
    refine ⟨image_eq_zero_of_notMem_tsupport hxφ, ?_⟩
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxφ] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [Δ_g_congr_of_eventuallyEq g hφ contMDiff_const hev]
    exact Δ_g_const g 0 x
  have herror : (∫ x, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ) ≤
      D * ∫ x in K, |e x - c| ∂μ := by
    have heq : (∫ x, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ) =
        ∫ x in K, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [(hzero x hx).2, abs_zero, zero_mul]
    rw [heq, ← integral_const_mul]
    apply setIntegral_mono_on
      ((((Δ_g_contMDiff g ⟨φ, hφ⟩).continuous.abs).mul
        ((he.sub continuous_const).abs)).continuousOn.integrableOn_compact hK)
      ((continuous_const.mul ((he.sub continuous_const).abs)).continuousOn.integrableOn_compact hK)
      hK.measurableSet
    intro x hx
    exact mul_le_mul_of_nonneg_right (hΔ x hx) (abs_nonneg _)
  have henergy : (∫ x, φ x * e x ∂μ) ≤ ∫ x in K, e x ∂μ := by
    have heq : (∫ x, φ x * e x ∂μ) = ∫ x in K, φ x * e x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [(hzero x hx).1, zero_mul]
    rw [heq]
    apply setIntegral_mono_on ((hφ.continuous.mul he).continuousOn.integrableOn_compact hK)
      (he.continuousOn.integrableOn_compact hK) hK.measurableSet
    intro x _
    exact mul_le_of_le_one_left (metric_inner_self_nonneg g x (gradFun g u x)) (hφ1 x)
  have hcut := integral_cutoff_hessian_energy_le_of_harmonic g hu hφ hφc hφ0
    hU (hφK.trans hKU) hharm hRic c
  change _ ≤ (1 / 2 : ℝ) * (∫ x, |ΔG g ⟨φ, hφ⟩ x| * |e x - c| ∂μ) +
    κ * (∫ x, φ x * e x ∂μ) at hcut
  change _ ≤ D / 2 * (∫ x in K, |e x - c| ∂μ) + κ * (∫ x in K, e x ∂μ)
  calc
    _ = ∫ x in A, φ x * normSq0S g x 2 (hessTensorAt g u x) ∂μ := by
      apply setIntegral_congr_fun hA
      intro x hx
      change _ = φ x * _
      rw [hφone hx, one_mul]
    _ ≤ ∫ x, φ x * normSq0S g x 2 (hessTensorAt g u x) ∂μ :=
      setIntegral_le_integral hφE (Eventually.of_forall fun x =>
        mul_nonneg (hφ0 x) (normSq0S_nonneg g x 2 _))
    _ ≤ _ := hcut.trans (by
      have ha := mul_le_mul_of_nonneg_left herror (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      have hb := mul_le_mul_of_nonneg_left henergy hκ
      nlinarith)


/-- The Hessian-energy estimate needs smoothness and harmonicity only on the
open buffer U; the original function may be arbitrary outside that domain. -/
theorem setIntegral_hessian_energy_le_of_contMDiffOn_harmonic_cutoff
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    {A K U : Set M} (hA : MeasurableSet A) (hK : IsCompact K) (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hφK : tsupport φ ⊆ K) (hKU : K ⊆ U)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hφone : EqOn φ (fun _ => 1) A)
    {D κ : ℝ} (hκ : 0 ≤ κ) (hΔ : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hRic : ricciBoundedBelowOn g (tsupport φ) (-κ)) (c : ℝ) :
    (∫ x in A, normSq0S g x 2 (hessTensorAt g u x) ∂riemannianVolumeMeasure I M g) ≤
      D / 2 * (∫ x in K, |g.inner x (gradFun g u x) (gradFun g u x) - c|
        ∂riemannianVolumeMeasure I M g) +
      κ * (∫ x in K, g.inner x (gradFun g u x) (gradFun g u x)
        ∂riemannianVolumeMeasure I M g) := by
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hK.isClosed hU hKU hu
  let V := U ∩ interior {x | F x = u x}
  have hV : IsOpen V := hU.inter isOpen_interior
  have hKV : K ⊆ V := by
    intro x hx
    refine ⟨hKU hx, ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (hFu x hx)
  have hFV : ∀ x ∈ V, ΔG g ⟨F, hF⟩ x = 0 := by
    intro x hx
    have heq : F =ᶠ[𝓝 x] u := mem_interior_iff_mem_nhds.mp hx.2
    rw [← laplacian_levi_eq g hF x,
      laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
        (hu.contMDiffAt (hU.mem_nhds hx.1)) heq]
    exact hharm x hx.1
  have hgEq (x : M) (hx : x ∈ K) : gradFun g F x = gradFun g u x := by
    simp only [gradFun_def]
    rw [(hFu x hx).mfderiv_eq]
    rfl
  have hHEq (x : M) (hx : x ∈ K) : hessTensorAt g F x = hessTensorAt g u x := by
    ext v
    have hv : v = Geometry.Curvature.vec2 (I := I) (v 0) (v 1) := by
      funext a
      fin_cases a <;> rfl
    rw [hv, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g (hFu x hx)]
  have hAK : A ⊆ K := by
    intro x hx
    apply hφK
    apply subset_tsupport φ
    change φ x ≠ 0
    rw [hφone hx]
    exact one_ne_zero
  have hbound := setIntegral_hessian_energy_le_of_harmonic_cutoff g hF hφ hA hK hV
    hφK hKV hφ0 hφ1 hφone hκ hΔ hFV hRic c
  have hleft : (∫ x in A, normSq0S g x 2 (hessTensorAt g F x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x in A, normSq0S g x 2 (hessTensorAt g u x) ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_congr_fun hA
    intro x hx
    change normSq0S g x 2 (hessTensorAt g F x) = normSq0S g x 2 (hessTensorAt g u x)
    rw [hHEq x (hAK hx)]
  have herror : (∫ x in K, |g.inner x (gradFun g F x) (gradFun g F x) - c|
      ∂riemannianVolumeMeasure I M g) =
      ∫ x in K, |g.inner x (gradFun g u x) (gradFun g u x) - c|
        ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    change |g.inner x (gradFun g F x) (gradFun g F x) - c| =
      |g.inner x (gradFun g u x) (gradFun g u x) - c|
    rw [hgEq x hx]
  have henergy : (∫ x in K, g.inner x (gradFun g F x) (gradFun g F x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x in K, g.inner x (gradFun g u x) (gradFun g u x)
        ∂riemannianVolumeMeasure I M g := by
    apply setIntegral_congr_fun hK.measurableSet
    intro x hx
    change g.inner x (gradFun g F x) (gradFun g F x) =
      g.inner x (gradFun g u x) (gradFun g u x)
    rw [hgEq x hx]
  rwa [hleft, herror, henergy] at hbound


open scoped ProbabilityTheory ENNReal
/-- The local Bochner estimate in actual conditional averages retains the
relative volume ratio, so no absolute noncollapse hypothesis is introduced. -/
theorem integral_cond_hessian_energy_le_of_contMDiffOn_harmonic_cutoff
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {u φ : M → ℝ}
    {A K U : Set M} (hA : MeasurableSet A) (hK : IsCompact K) (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hφK : tsupport φ ⊆ K) (hKU : K ⊆ U)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hφone : EqOn φ (fun _ => 1) A)
    {D κ : ℝ} (hκ : 0 ≤ κ) (hΔ : ∀ x ∈ K, |ΔG g ⟨φ, hφ⟩ x| ≤ D)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    (hRic : ricciBoundedBelowOn g (tsupport φ) (-κ))
    (hA0 : riemannianVolumeMeasure I M g A ≠ 0) (c : ℝ) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, normSq0S g x 2 (hessTensorAt g u x) ∂μ[|A]) ≤
      μ.real K / μ.real A *
        (D / 2 * (∫ x, |g.inner x (gradFun g u x) (gradFun g u x) - c| ∂μ[|K]) +
          κ * (∫ x, g.inner x (gradFun g u x) (gradFun g u x) ∂μ[|K])) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hAK : A ⊆ K := by
    intro x hx
    apply hφK
    apply subset_tsupport φ
    change φ x ≠ 0
    rw [hφone hx]
    exact one_ne_zero
  have hK0 : μ K ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hA0).trans_le (measure_mono hAK))
  have hKfin : μ K ≠ ⊤ := hK.measure_lt_top.ne
  have hAfin : μ A ≠ ⊤ := ((measure_mono hAK).trans_lt hK.measure_lt_top).ne
  have hAr : (μ A).toReal ≠ 0 := (ENNReal.toReal_pos hA0 hAfin).ne'
  have hKr : (μ K).toReal ≠ 0 := (ENNReal.toReal_pos hK0 hKfin).ne'
  have hmean (S : Set M) (f : M → ℝ) :
      (∫ x, f x ∂μ[|S]) = (μ S).toReal⁻¹ * ∫ x in S, f x ∂μ := by
    simp only [ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul]
  have hb := setIntegral_hessian_energy_le_of_contMDiffOn_harmonic_cutoff g hA hK hU hu hφ
    hφK hKU hφ0 hφ1 hφone hκ hΔ hharm hRic c
  change (∫ x, normSq0S g x 2 (hessTensorAt g u x) ∂μ[|A]) ≤
    μ.real K / μ.real A *
      (D / 2 * (∫ x, |g.inner x (gradFun g u x) (gradFun g u x) - c| ∂μ[|K]) +
        κ * (∫ x, g.inner x (gradFun g u x) (gradFun g u x) ∂μ[|K]))
  simp only [hmean, Measure.real]
  calc
    _ ≤ (μ A).toReal⁻¹ *
        (D / 2 * (∫ x in K, |g.inner x (gradFun g u x) (gradFun g u x) - c| ∂μ) +
          κ * (∫ x in K, g.inner x (gradFun g u x) (gradFun g u x) ∂μ)) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ENNReal.toReal_nonneg)
    _ = _ := by field_simp

end DifferentialGeometry
