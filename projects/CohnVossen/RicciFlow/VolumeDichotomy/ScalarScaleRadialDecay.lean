import RicciFlow.VolumeDichotomy.ScalarSectionalFramesAtInfinity
import RicciFlow.VolumeDichotomy.ScalarSpatialDifferential
import RicciFlow.VolumeDichotomy.HighPowerJetBounds
import RicciFlow.VolumeDichotomy.ScalarScaleRadialCodazzi

/-! Radial Ricci and curvature decay in scalar-rescaled adapted frames.
The soliton identities convert first curvature jet bounds into actual radial
component decay on the original scalar-scale escaping sequence.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The scalar-scale radial Ricci component is the scalar differential divided
by twice the scalar curvature and by the scalar-scale gradient length. -/
theorem scalar_scaled_radial_ricci_identity
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (x : M)
    (hS : 0 < metricScalarAt g x) (v : TangentSpace I x) :
    ricciTensor (scaleMetric _ hS g) x
      (potentialUnitNormal (scaleMetric _ hS g) f x) v =
    (Real.sqrt ((f x - metricScalarAt g x) / metricScalarAt g x))⁻¹ *
      (mvfderiv I (fun y => metricScalarAt g y) x v / (2 * metricScalarAt g x)) := by
  have hd := gradientRicciSoliton_differential_scalar hn.2.1 x v
  rw [differential1FormFun_apply_eq_mvfderiv] at hd
  have hnorm : normGradSqFun (scaleMetric _ hS g) f x =
      (f x - metricScalarAt g x) / metricScalarAt g x := by
    rw [normGradSqFun_scaleMetric]
    have hh := hn.2.2 x
    rw [show normGradSqFun g f x = f x - metricScalarAt g x by linarith]
    ring
  rw [potentialUnitNormal, hnorm, ricciTensor_scaleMetric]
  rw [show gradFun (scaleMetric _ hS g) f x =
    (metricScalarAt g x)⁻¹ • gradFun g f x from gradientFun_scale _ hS g f x]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hd]
  ring

/-- On the original sequence the inverse scalar-scale gradient length vanishes.
No extraction of a further subsequence or scalar lower bound is needed. -/
theorem scalar_sectional_frame_inverse_gradient_length_tendsto_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → ScalarSectionalFrame g f)
    (hratio : Tendsto (fun n => metricScalarAt g (p n).center / f (p n).center)
      atTop (𝓝 0)) :
    Tendsto (fun n => (Real.sqrt (normGradSqFun
      (scaleMetric _ (p n).scalar_pos g) f (p n).center))⁻¹) atTop (𝓝 0) := by
  have hreg : ∀ᶠ n in atTop, metricScalarAt g (p n).center < f (p n).center := by
    have he := hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [he] with n hn'
    have hh := hn.2.2 (p n).center
    have hnn := normGradSqFun_nonneg g f (p n).center
    have hpos : 0 < f (p n).center := by have := (p n).scalar_pos; linarith
    exact (div_lt_one hpos).mp hn'
  have hz := inverse_sqrt_potential_ratio_tendsto_zero
    (Eventually.of_forall fun n => (p n).scalar_pos) hreg hratio
  apply hz.congr
  intro n
  rw [normGradSqFun_scaleMetric]
  have hh := hn.2.2 (p n).center
  rw [show normGradSqFun g f (p n).center =
    f (p n).center - metricScalarAt g (p n).center by linarith]
  congr 2
  ring

/-- A uniformly bounded scalar differential in scalar-normalized directions
implies radial Ricci decay in the adapted frames on the original sequence.
This is conditional on the derivative estimate, not on radial Ricci decay. -/
theorem scalar_sectional_frame_radial_ricci_tendsto_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → ScalarSectionalFrame g f)
    (hratio : Tendsto (fun n => metricScalarAt g (p n).center / f (p n).center)
      atTop (𝓝 0)) (i : Fin 4) {C : ℝ}
    (hdS : ∀ᶠ n in atTop,
      |mvfderiv I (fun y => metricScalarAt g y) (p n).center ((p n).basis i) /
        (2 * metricScalarAt g (p n).center)| ≤ C) :
    Tendsto (fun n => ricciTensor (scaleMetric _ (p n).scalar_pos g) (p n).center
      ((p n).basis 0) ((p n).basis i)) atTop (𝓝 0) := by
  have hreg : ∀ᶠ n in atTop, metricScalarAt g (p n).center < f (p n).center := by
    have he := hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [he] with n hn'
    have hh := hn.2.2 (p n).center
    have hnn := normGradSqFun_nonneg g f (p n).center
    have hpos : 0 < f (p n).center := by have := (p n).scalar_pos; linarith
    exact (div_lt_one hpos).mp hn'
  have hz := inverse_sqrt_potential_ratio_tendsto_zero
    (Eventually.of_forall fun n => (p n).scalar_pos) hreg hratio
  have hb : ∀ᶠ n in atTop,
      |ricciTensor (scaleMetric _ (p n).scalar_pos g) (p n).center
        ((p n).basis 0) ((p n).basis i)| ≤
      (Real.sqrt ((f (p n).center - metricScalarAt g (p n).center) /
        metricScalarAt g (p n).center))⁻¹ * C := by
    filter_upwards [hdS] with n hn'
    rw [(p n).normal, scalar_scaled_radial_ricci_identity hn,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left hn' (inv_nonneg.mpr (Real.sqrt_nonneg _))
  apply squeeze_zero_norm' hb
  simpa using hz.mul_const C

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Scalar differential contraction in a scalar-normalized unit direction. -/
theorem scalar_scaled_differential_le_first_curvature_jet
    (g : SmoothRiemannianMetric I M) (x : M) (hS : 0 < metricScalarAt g x)
    (v : TangentSpace I x) (hv : (scaleMetric _ hS g).inner x v v = 1) :
    |mvfderiv I (fun y => metricScalarAt g y) x v / (2 * metricScalarAt g x)| ≤
      (Module.finrank ℝ E : ℝ)^3 *
        DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 1
          (scaleMetric _ hS g) x / 2 := by
  let G := scaleMetric _ hS g
  have hg := scalar_gradient_inner_le_nablaRm G x v
  rw [inner_gradientFun, hv, Real.sqrt_one, mul_one] at hg
  have hnorm : Real.sqrt (Tensor0SBundle.normSq0S G x 5
      (DifferentialGeometry.CheegerGromovCompactness.iterCov G 4 (metricRm04 G) 1 x)) =
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 1 G x := by
    rw [DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNormSq,
      DifferentialGeometry.CheegerGromovCompactness.curvCovDeriv_normSq_eq]
  rw [hnorm] at hg
  have hfun : metricScalarAt G =
      (fun y => (metricScalarAt g x)⁻¹ * metricScalarAt g y) := by
    funext y
    exact metricScalarAt_scaleMetric _ hS g y
  rw [hfun, mvfderiv_const_mul_apply _ v
    ((metricScalar_smooth g).mdifferentiable (by simp) x)] at hg
  have hh := div_le_div_of_nonneg_right hg (by norm_num : (0 : ℝ) ≤ 2)
  convert hh using 1
  simp only [abs_div, abs_mul, abs_inv, abs_of_pos hS, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- A uniform actual first curvature jet bound closes radial Ricci decay. -/
theorem scalar_sectional_frame_radial_ricci_tendsto_zero_of_first_jet_bound
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → ScalarSectionalFrame g f)
    (hratio : Tendsto (fun n => metricScalarAt g (p n).center / f (p n).center)
      atTop (𝓝 0)) {C : ℝ}
    (hjet : ∀ᶠ n in atTop,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 1
        (scaleMetric _ (p n).scalar_pos g) (p n).center ≤ C) (i : Fin 4) :
    Tendsto (fun n => ricciTensor (scaleMetric _ (p n).scalar_pos g) (p n).center
      ((p n).basis 0) ((p n).basis i)) atTop (𝓝 0) := by
  apply scalar_sectional_frame_radial_ricci_tendsto_zero hn p hratio i
    (C := (Module.finrank ℝ E : ℝ)^3*C/2)
  filter_upwards [hjet] with n hn'
  exact (scalar_scaled_differential_le_first_curvature_jet g (p n).center
    (p n).scalar_pos ((p n).basis i) (by simpa using (p n).orthonormal i i)).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn' (by positivity)) (by norm_num))

/-- Every Rm component with a radial last slot vanishes along the original
scalar-scale sequence, provided the actual first curvature jet is bounded. -/
theorem scalar_sectional_frame_radial_rm_tendsto_zero_of_first_jet_bound
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → ScalarSectionalFrame g f)
    (hratio : Tendsto (fun n => metricScalarAt g (p n).center / f (p n).center)
      atTop (𝓝 0)) {C : ℝ}
    (hjet : ∀ᶠ n in atTop,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 1
        (scaleMetric _ (p n).scalar_pos g) (p n).center ≤ C) (a b c : Fin 4) :
    Tendsto (fun n => metricRm04 (scaleMetric _ (p n).scalar_pos g) (p n).center
      ![(p n).basis a, (p n).basis b, (p n).basis c, (p n).basis 0]) atTop (𝓝 0) := by
  have hz := scalar_sectional_frame_inverse_gradient_length_tendsto_zero hn p hratio
  have hb : ∀ᶠ n in atTop,
      |metricRm04 (scaleMetric _ (p n).scalar_pos g) (p n).center
        ![(p n).basis a, (p n).basis b, (p n).basis c, (p n).basis 0]| ≤
      (Real.sqrt (normGradSqFun (scaleMetric _ (p n).scalar_pos g) f (p n).center))⁻¹ *
        (2 * Real.sqrt ((Module.finrank ℝ E : ℝ)^5) * C) := by
    filter_upwards [hjet] with n hn'
    have h := soliton_rm_potential_normal_abs_le
      (gradientRicciSoliton_scaleMetric hn.2.1 _ (p n).scalar_pos)
      (p n).center ((p n).basis a) ((p n).basis b) ((p n).basis c)
      (by simpa using (p n).orthonormal a a)
      (by simpa using (p n).orthonormal b b)
      (by simpa using (p n).orthonormal c c)
    rw [← (p n).normal] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hn' (by positivity))
      (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  apply squeeze_zero_norm' hb
  simpa using hz.mul_const (2 * Real.sqrt ((Module.finrank ℝ E : ℝ)^5) * C)

section ZeroAVR
open MeasureTheory ProbabilityTheory
variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) N} {f : C^∞⟮𝓘(ℝ, E), N; ℝ⟯}
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Actual radial Ricci vanishes along every original scalar-scale escaping
sequence, from Proposition 2.1's proved curvature jets. -/
theorem scalar_sectional_frame_radial_ricci_tendsto_zero_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : N} (hzero : BallVolumeRatioLimit g o 0)
    (κ : N → Kernel ℝ N) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (p : ℕ → ScalarSectionalFrame g f)
    (hf : Tendsto (fun n => f (p n).center) atTop atTop)
    (hratio : Tendsto (fun n => metricScalarAt g (p n).center / f (p n).center)
      atTop (𝓝 0)) (i : Fin 4) :
    Tendsto (fun n => ricciTensor (scaleMetric _ (p n).scalar_pos g) (p n).center
      ((p n).basis 0) ((p n).basis i)) atTop (𝓝 0) := by
  obtain ⟨Cj, _, hjet⟩ := uniform_normalized_curvature_jets_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  have ht : Tendsto p atTop (scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
      (fun v => metricScalarAt g v.center)) := tendsto_scalarScaleEnd_iff.mpr ⟨hf, hratio⟩
  exact scalar_sectional_frame_radial_ricci_tendsto_zero_of_first_jet_bound hn p hratio
    ((ht.eventually hjet).mono fun n hn' => hn' 1) i

/-- Actual radial curvature vanishes along every original scalar-scale escaping
sequence, from Proposition 2.1's proved curvature jets. -/
theorem scalar_sectional_frame_radial_rm_tendsto_zero_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : N} (hzero : BallVolumeRatioLimit g o 0)
    (κ : N → Kernel ℝ N) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (p : ℕ → ScalarSectionalFrame g f)
    (hf : Tendsto (fun n => f (p n).center) atTop atTop)
    (hratio : Tendsto (fun n => metricScalarAt g (p n).center / f (p n).center)
      atTop (𝓝 0)) (a b c : Fin 4) :
    Tendsto (fun n => metricRm04 (scaleMetric _ (p n).scalar_pos g) (p n).center
      ![(p n).basis a, (p n).basis b, (p n).basis c, (p n).basis 0]) atTop (𝓝 0) := by
  obtain ⟨Cj, _, hjet⟩ := uniform_normalized_curvature_jets_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  have ht : Tendsto p atTop (scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
      (fun v => metricScalarAt g v.center)) := tendsto_scalarScaleEnd_iff.mpr ⟨hf, hratio⟩
  exact scalar_sectional_frame_radial_rm_tendsto_zero_of_first_jet_bound hn p hratio
    ((ht.eventually hjet).mono fun n hn' => hn' 1) a b c

end ZeroAVR
end RicciFlow.VolumeDichotomy
