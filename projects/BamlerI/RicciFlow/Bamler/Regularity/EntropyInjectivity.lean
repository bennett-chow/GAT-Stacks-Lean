/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.Noncollapse
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import RicciFlow.Topology.FiberBundle.Hausdorff
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local

/-!
# Injectivity from an original-reference entropy lower bound

The terminal curvature bound produces a scalar upper bound on a smaller
terminal ball. Positive-scale entropy monotonicity and the actual-kernel
noncollapse theorem produce its volume lower bound. The geometric
Cheeger--Gromov--Taylor theorem then controls the actual exponential map.

The constant is chosen before the manifold, flow, kernel, point and scale,
for a fixed positive-dimensional boundaryless model. This is a compactness
dependency for Section 10 of Bamler I, arXiv:2008.07093v3; it does not prove
an epsilon-regularity theorem or uniform small-time entropy for changing flows.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Volume RicciFlow.Geometry.Curvature
open scoped Manifold ContDiff

universe u uE uH

namespace RicciFlow.Bamler.Regularity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H]

/-- At a fixed model and entropy deficit, one positive injectivity coefficient
works for every compact actual Ricci flow. The entropy uses the original
reference `t-r²`; no volume or scalar estimate is an input. -/
theorem exists_uniform_expMap_injOn_of_pointedNashEntropy_lower_bound
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] (Y : ℝ) :
    ∃ ι : ℝ, 0 < ι ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M],
        ∀ {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D),
        IsSolutionOn S →
        ∀ {a b : ℝ} {K : KernelFunction M},
        IsEvolvingHeatKernel S.family.metric a b K →
        MetricFamilyLocallySmoothOn S.family.metric a b →
        Ioo a b ⊆ D.regular → Icc a b ⊆ D.carrier →
        ∀ (t r : ℝ) (x : M), 0 < r → a ≤ t - r ^ 2 → t ≤ b →
        -Y ≤ pointedNashEntropy S.family.metric K (t - r ^ 2) t x →
        (∀ y ∈ riemannianBallOf (S.family.metric t) x r,
          curvDerivNorm 0 (S.family.metric t) y ≤ r⁻¹ ^ 2) →
        Set.InjOn (fun v : TangentSpace I x => expMap (S.family.metric t) x v)
          {v | Real.sqrt ((S.family.metric t).inner x v v) < ι * r} := by
  let n := Module.finrank ℝ E
  let d : ℝ := (n : ℝ) + 1
  have hd : 0 < d := by dsimp only [d]; positivity
  have hd1 : 1 ≤ d := by dsimp only [d]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  let κ := noncollapseVolumeConstant n * Real.exp (-Y)
  have hκ : 0 < κ := mul_pos (noncollapseVolumeConstant_pos n) (Real.exp_pos _)
  obtain ⟨ι₀, hι₀, hinj⟩ := local_metric_injectivity (I := I) hκ
  refine ⟨ι₀ / d, div_pos hι₀ hd, ?_⟩
  intro M _ _ _ _ _ _ D S hS a b K hK hg hflow hcarrier t r x hr hpast htb hN hRm
  let : Nonempty M := ⟨x⟩
  let : ConnectedSpace M := ⟨⟨x⟩⟩
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space (E := TangentSpace I)
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let g := S.family.metric t
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let q := r / d
  have hq : 0 < q := div_pos hr hd
  have hqr : q ≤ r := (div_le_iff₀ hd).mpr (by nlinarith only [hd1, hr])
  have hq2 : q ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hq.le hr.le).mpr hqr
  have hball : riemannianBallOf g x q ⊆ riemannianBallOf g x r :=
    fun _ hy => hy.trans_le (ENNReal.ofReal_le_ofReal hqr)
  have hqinv : q⁻¹ = d * r⁻¹ := by
    change (r / d)⁻¹ = d * r⁻¹
    rw [inv_div, div_eq_mul_inv]
  have hnd : (n : ℝ) ^ 2 ≤ d ^ 2 := by
    dsimp only [d]
    nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  have hscalar (y : M) (hy : y ∈ riemannianBallOf g x q) :
      metricScalarAt g y ≤ q⁻¹ ^ 2 := calc
    _ ≤ |metricScalarAt g y| := le_abs_self _
    _ ≤ (n : ℝ) ^ 2 * curvDerivNorm 0 g y := abs_scalar_le_curvDerivNorm g y
    _ ≤ (n : ℝ) ^ 2 * r⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (hRm y (hball hy)) (sq_nonneg _)
    _ ≤ d ^ 2 * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hnd (sq_nonneg _)
    _ = q⁻¹ ^ 2 := by rw [hqinv]; ring
  have hvolume := volume_ball_ge_entropy_of_scalar_le S hS hK hg hflow hcarrier hq
    (by linarith only [hpast, hq2]) htb (NeZero.pos _) x hscalar
  have hmono := pointedNashEntropy_antitoneOn_scale S hS hK hg htb
    (fun v hv => hflow ⟨hv.1, hv.2.trans_le htb⟩)
    (fun v hv => hcarrier ⟨hv.1, hv.2.trans htb⟩) (NeZero.pos _) x
  have hNsmall := hmono
    (show q ^ 2 ∈ Ioc 0 (t - a) from
      ⟨sq_pos_of_pos hq, by linarith only [hpast, hq2]⟩)
    (show r ^ 2 ∈ Ioc 0 (t - a) from
      ⟨sq_pos_of_pos hr, by linarith only [hpast]⟩) hq2
  have hvolreal : κ * q ^ n ≤ μ.real (riemannianBallOf g x q) := by
    apply le_trans _ hvolume
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hN.trans hNsmall))
        (noncollapseVolumeConstant_pos n).le) (pow_pos hq n).le
  have hvol : ENNReal.ofReal (κ * q ^ n) ≤ μ (riemannianBallOf g x q) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr hvolreal
  have hcurv (y : M) (hy : y ∈ riemannianBallOf g x q) :
      q ^ 4 * Tensor0SBundle.normSq0S g y 4 (metricRm04At g y) ≤ 1 := by
    have hfour : q ^ 4 ≤ r ^ 4 := by gcongr
    calc
      _ ≤ q ^ 4 * (r⁻¹ ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (normSqRm_le_sq_of_curvDerivNorm_le g y (hRm y (hball hy))) (by positivity)
      _ ≤ r ^ 4 * (r⁻¹ ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hfour (sq_nonneg _)
      _ = 1 := by field_simp [hr.ne']
  have hi := hinj M g (RiemannianMetricComplete.of_compact g) x q hq hcurv hvol
  have hscale : ι₀ * q = ι₀ / d * r := by dsimp only [q]; ring
  simpa only [hscale] using hi

end RicciFlow.Bamler.Regularity
