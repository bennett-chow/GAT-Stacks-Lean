/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PoissonBochner
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.LocalGreenBound
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.ScaledLocalRicciCutoff

/-! An original-ball bound for the scale-invariant radial Poisson Hessian error. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Tensor0SBundle Integral.Measure Analysis
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual squared Hessian error on the inner half-ball is controlled by the scalar
calibration error on the full ball and the size of the original lower Ricci bound. -/
theorem radial_poisson_half_ball_hessian_le (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o : M) {R : ℝ}
    (hR : 0 < R) (hsmall : R ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {b : M → ℝ} {c A : ℝ} (hc : 2 * (Module.finrank ℝ E : ℝ) ≤ c) (hA : 0 ≤ A) :
    let U := riemannianBallOf g o R
    let T := riemannianBallOf g o (R / 2)
    let μ := riemannianVolumeMeasure I M g
    let e := normGradSqFun g b
    let H := fun x => e x - 4 * b x
    let F := fun x => normSq0S g x 2 (hessTensorAt g b x - (2 : ℝ) • metricTensor0S g x)
    let m : ℝ := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U → (∀ x ∈ U, laplacian (LeviCivita g) g b x = c ∧
      |b x| ≤ A * R ^ 2) → IntegrableOn (fun x => |H x|) U μ →
      IntegrableOn F T μ ∧ (∫ x in T, F x ∂μ) ≤
        (2 * localRicciCutoffBound (Module.finrank ℝ E) / R ^ 2 + m) * (∫ x in U, |H x| ∂μ) +
          4 * m * A * R ^ 2 * μ.real U := by
  intro U T μ e H F m hb hΔ hI
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let K := riemannianClosedBallOf g o (3 / 2 * (R / 2))
  have hk : IsCompact K := hg.closedEBall_isCompact o _
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hT : IsOpen T := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hKU : K ⊆ U := fun x hx => hx.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  have hTK : T ⊆ K := fun x hx =>
    (riemannianClosedBallOf_mono g o (by linarith : R / 2 ≤ 3 / 2 * (R / 2)))
      (show riemannianEDistOf g o x < ENNReal.ofReal (R / 2) from hx).le
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hcutRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * (R / 2))) (-m / (R / 2) ^ 2) := by
    have hbound : -m / (R / 2) ^ 2 ≤ -m := by
      apply (div_le_iff₀ (sq_pos_of_pos (half_pos hR))).mpr
      have hs : (R / 2) ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ R + 1 by positivity)]
      nlinarith [mul_nonneg hm (sub_nonneg.mpr hs)]
    exact fun x _ v => (mul_le_mul_of_nonneg_right hbound (metric_inner_self_nonneg g x v)).trans
      (hRic x v)
  obtain ⟨φ, hφ, _, hs, hbnd, hone, _, hφΔ⟩ :=
    exists_smooth_cutoff_of_local_ricci_at_radius g hg hn o (half_pos hR) hcutRic
  have he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e U := contMDiffOn_inner_gradFun g hU hb hb
  have hF : ContinuousOn F K := by
    have hsmooth : ContinuousOn (fun x => normSq0S g x 2 (hessTensorAt g b x)) K := fun x hx =>
      (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hb (hKU hx)).continuousWithinAt
    apply ((hsmooth.sub continuousOn_const).add continuousOn_const).congr
    exact fun x hx => normSq_radial_hessian_error_eq g hU hb (hKU hx) (hΔ x (hKU hx)).1
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hh := setIntegral_le_of_laplacian_cutoff g hT.measurableSet hTK hk hU hKU
    (he.sub (contMDiffOn_const.mul hb) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ H U) hF
    (he.continuousOn.mono hKU) (fun x _ => normSq0S_nonneg _ _ _ _)
    (fun x _ => normGradSqFun_nonneg _ _ _) hφ hs hbnd
    (fun x hx => hone (show riemannianEDistOf g o x < ENNReal.ofReal (R / 2) from hx).le) hm
    (fun x _ => by simpa only [laplacian_levi_eq g hφ x] using hφΔ x)
    (fun x hx => radial_poisson_bochner_on g hU hb (fun y hy => (hΔ y hy).1) hc
      (ricciBoundedBelowOn_of_global hRic) (hKU hx))
  refine ⟨(hF.integrableOn_compact hk).mono_set hTK, ?_⟩
  let B := 4 * A * R ^ 2
  have hcu : (∫ x in K, |H x| ∂μ) ≤ ∫ x in U, |H x| ∂μ :=
    setIntegral_mono_set hI (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall hKU)
  have henergy : (∫ x in K, e x ∂μ) ≤ (∫ x in U, |H x| ∂μ) + B * μ.real U := by
    have hci : IntegrableOn (fun _ : M => B) K μ := integrableOn_const hk.measure_lt_top.ne
    have hi := setIntegral_mono_on ((he.continuousOn.mono hKU).integrableOn_compact hk)
      ((hI.mono_set hKU).add hci) hk.measurableSet (fun x hx => by
        change e x ≤ |H x| + B
        have hhb := (abs_le.mp (hΔ x (hKU hx)).2).2
        dsimp only [H, B]
        linarith only [le_abs_self (e x - 4 * b x), hhb])
    change _ ≤ ∫ x in K, |H x| + B ∂μ at hi
    rw [integral_add (hI.mono_set hKU) hci, setIntegral_const, smul_eq_mul, mul_comm _ B] at hi
    apply hi.trans (add_le_add hcu (mul_le_mul_of_nonneg_left _ (by dsimp [B]; positivity)))
    exact measureReal_mono hKU (riemannianBall_volume_ne_zero_ne_top g hg o hR).2
  let C := localRicciCutoffBound (Module.finrank ℝ E)
  have hC : 0 ≤ C := (local_ricci_cutoff_bound_pos (show 1 ≤ Module.finrank ℝ E by omega)).le
  have h₁ := mul_le_mul_of_nonneg_left hcu (show 0 ≤ C / (R / 2) ^ 2 / 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left henergy hm
  change _ ≤ C / (R / 2) ^ 2 / 2 * _ + m * _ at hh
  apply hh.trans ((add_le_add h₁ h₂).trans_eq _)
  dsimp only [B, C]
  ring

end DifferentialGeometry
