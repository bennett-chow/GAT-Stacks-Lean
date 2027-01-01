/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.EntropyDerivative
import RicciFlow.MeasureTheory.Information.PowerMean
import RicciFlow.Geometry.Manifold.ParameterCurve
import RicciFlow.Geometry.Metric.MinimizingCurve
import RicciFlow.Analysis.IntegralKernel.ManifoldSmoothing
/-!
# Sharp dimension-free power Harnack inequality

EntropyRevision iteration136, thm:power-harnack. All moments, derivatives and
probabilities use the same supplied K,hK. The exponent may be any real p>1.
The proof differentiates actual logarithmic power means along an actual
minimizing curve; no entropy, derivative or comparison conclusion is assumed.
The later endpoint t=b, coincident poles and dimension zero are included.
This module does not construct heat kernels or use pseudolocality.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
include I in
omit [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
private theorem harnackSecondCountable : SecondCountableTopology M := by
  let : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M

/-- Actual normalized logarithmic power moment of the same evolving kernel. -/
def kernelLogPowerMean (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (φ : M → ℝ) (q : ℝ) (x : M) : ℝ :=
  Real.log (kernelEvolution g K s (fun y => φ y ^ q) t x) / q

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ y, 0 < φ y)
include hK has hst htb hφ hpos

/-- Actual power moments are jointly smooth in the real exponent and later source pole. -/
theorem kernelPowerMoment_contMDiff :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => kernelEvolution g K s (fun y => φ y ^ z.1) t z.2) := by
  let : SecondCountableTopology M := harnackSecondCountable (I := I)
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hk : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × M) × M => K z.1.2 t z.2 s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp
      (contMDiff_fst.snd.prodMk contMDiff_snd)
  have hp : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × M) × M => φ z.2 ^ z.1.1) :=
    (contMDiff_rpow_parameter φ hφ hpos).comp (contMDiff_fst.fst.prodMk contMDiff_snd)
  have hi := (hk.mul hp).integral_smul_continuous (sliceVolume g s) _
    (fun _ => (1 : ℝ)) continuous_const
  simpa only [one_smul,kernelEvolution,ite_eq_right hst.ne',Pi.mul_apply] using hi

omit [I.Boundaryless] in
/-- Strict positivity of every real-power moment. -/
theorem kernelPowerMoment_pos (q : ℝ) (x : M) :
    0 < kernelEvolution g K s (fun y => φ y ^ q) t x := by
  apply hK.kernelEvolution_pos has hst htb _
    (hφ.continuous.rpow_const (fun y => Or.inl (hpos y).ne'))
    (fun y => (Real.rpow_pos_of_pos (hpos y) q).le)
  intro hz
  have hh : 0 < (fun y => φ y ^ q) x := Real.rpow_pos_of_pos (hpos x) q
  have he := congrFun hz x
  exact (ne_of_gt hh) he

private theorem kernelLogMoment_contMDiff :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => Real.log (kernelEvolution g K s (fun y => φ y ^ z.1) t z.2)) := by
  intro z
  exact (Real.contDiffAt_log.mpr
    (kernelPowerMoment_pos hK has hst htb φ hφ hpos z.1 z.2).ne').comp_contMDiffAt
    (f := fun z : ℝ × M => kernelEvolution g K s (fun y => φ y ^ z.1) t z.2)
    ((kernelPowerMoment_contMDiff hK has hst htb φ hφ hpos).contMDiffAt)

/-- Actual logarithmic power means are smooth where their exponent is positive. -/
theorem kernelLogPowerMean_contMDiffOn :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelLogPowerMean g K s t φ)) (Ioi 0 ×ˢ univ) := by
  have hl := kernelLogMoment_contMDiff hK has hst htb φ hφ hpos
  exact hl.contMDiffOn.div₀ contMDiffOn_fst (fun z hz => (ne_of_gt hz.1))

omit [I.Boundaryless] in
/-- Varying the actual exponent differentiates to normalized tilted entropy. -/
theorem kernelLogPowerMean_hasDerivAt {q : ℝ} (hq : q ≠ 0) (x : M) :
    let Z := kernelEvolution g K s (fun y => φ y ^ q) t x
    HasDerivAt (fun p => kernelLogPowerMean g K s t φ p x)
      ((∫ y, (φ y ^ q / Z) * Real.log (φ y ^ q / Z)
        ∂conjugateKernelMeasure g K t x s) / q ^ 2) q := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have h := hasDerivAt_log_power_mean (conjugateKernelMeasure g K t x s) φ hφ hpos hq
  simpa only [kernelLogPowerMean,hK.kernelEvolution_eq_integral has hst.le htb] using h

/-- The source partial derivative has exactly the reciprocal exponent factor. -/
theorem kernelLogPowerMean_directional (q : ℝ) (x : M) (v : TangentSpace I x) :
    mvfderiv I (kernelLogPowerMean g K s t φ q) x v =
      mvfderiv I (fun z => Real.log (kernelEvolution g K s (fun y => φ y ^ q) t z)) x v / q := by
  have hl : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun z => Real.log (kernelEvolution g K s (fun y => φ y ^ q) t z)) :=
    (kernelLogMoment_contMDiff hK has hst htb φ hφ hpos).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hd := ((hasDerivAt_id (Real.log (kernelEvolution g K s (fun y => φ y ^ q) t x))).div_const q)
  simp only [id_eq] at hd
  have h := mvfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I)
    (f := fun z => Real.log (kernelEvolution g K s (fun y => φ y ^ q) t z))
    (g := fun u : ℝ => u / q) x hd.differentiableAt.mdifferentiableAt
    (hl.mdifferentiable (by simp) x) v
  rw [mvfderiv_real_model_eq_fderiv,hd.hasFDerivAt.fderiv] at h
  change mvfderiv I (fun z =>
    Real.log (kernelEvolution g K s (fun y => φ y ^ q) t z) / q) x v =
      mvfderiv I (fun z => Real.log (kernelEvolution g K s (fun y => φ y ^ q) t z)) x v * (1/q) at h
  change mvfderiv I (fun z =>
    Real.log (kernelEvolution g K s (fun y => φ y ^ q) t z) / q) x v = _
  simpa only [one_div,div_eq_mul_inv,one_mul] using h
end RicciFlow.Analysis.Heat.Evolving

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Calculus
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ y, 0 < φ y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
include hK has hst htb hφ hpos
/-- Actual derivative of the exponent-path logarithmic mean. -/
theorem kernelLogPowerMean_along_curve_hasDerivAt {p r : ℝ} (hp : 1 < p)
    (γ : ℝ → M) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ r) (hr : 0 ≤ r) :
    let q := 1+(p-1) * r
    let Z := kernelEvolution g K s (fun y => φ y ^ q) t (γ r)
    let D := mvfderiv I (fun x => Real.log (kernelEvolution g K s (fun y => φ y ^ q) t x))
      (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
    HasDerivAt (fun z => kernelLogPowerMean g K s t φ (1+(p-1) * z) (γ z))
      (D/q + (p-1) * (∫ y, (φ y ^ q/Z) * Real.log (φ y ^ q/Z)
        ∂conjugateKernelMeasure g K t (γ r) s)/q ^ 2) r := by
  have hq : 0 < 1+(p-1) * r := by positivity
  have ha : HasDerivAt (fun z : ℝ => 1+(p-1) * z) (p-1) r := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id r).const_mul (p-1)).const_add 1
  have hF := (kernelLogPowerMean_contMDiffOn hK has hst htb φ hφ hpos).contMDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (1+(p-1) * r,γ r) ∈ Ioi 0 ×ˢ univ from ⟨hq,mem_univ _⟩))
  have h := hasDerivAt_along_parameter_curve
    (Function.uncurry (kernelLogPowerMean g K s t φ)) (fun z => 1+(p-1) * z) γ
    (hF.mdifferentiableAt (by simp)) ha hγ
    (kernelLogPowerMean_hasDerivAt hK has hst htb φ hφ hpos hq.ne' (γ r))
  change HasDerivAt _ ((p-1) * (_/_) + mvfderiv I
    (kernelLogPowerMean g K s t φ (1+(p-1) * r)) (γ r) _) r at h
  rw [kernelLogPowerMean_directional hK has hst htb φ hφ hpos] at h
  apply h.congr_deriv
  ring

include hg hSR in
/-- The actual derivative is bounded below by the curve's metric speed cost. -/
theorem kernelLogPowerMean_along_curve_deriv_lower {p r : ℝ} (hp : 1 < p)
    (γ : ℝ → M) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ r) (hr : 0 ≤ r) :
    let V := mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ);
    -(g t).inner (γ r) V V / (4 * (t-s) * (p-1)) ≤
      deriv (fun z => kernelLogPowerMean g K s t φ (1+(p-1) * z) (γ z)) r := by
  let q := 1+(p-1) * r
  let Z := kernelEvolution g K s (fun y => φ y ^ q) t (γ r)
  let V := mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)
  let f := fun x => Real.log (kernelEvolution g K s (fun y => φ y ^ q) t x)
  let D := mvfderiv I f (γ r) V
  let G := (g t).inner (γ r) (gradientFun (g t) f (γ r)) (gradientFun (g t) f (γ r))
  let S := (g t).inner (γ r) V V
  let Ent := ∫ y, (φ y ^ q/Z) * Real.log (φ y ^ q/Z) ∂conjugateKernelMeasure g K t (γ r) s
  have hS : 0 ≤ S := metric_inner_self_nonneg (g t) (γ r) V
  have hG : 0 ≤ G := metric_inner_self_nonneg (g t) (γ r) _
  have he : (t-s) * G ≤ Ent :=
    (kernelEvolution_entropy_derivative hK hg has hst htb (fun y => φ y ^ q)
      (hφ.continuous.rpow_const (fun y => Or.inl (hpos y).ne'))
      (fun y => Real.rpow_pos_of_pos (hpos y) q) hSR (p := 2) (by norm_num) (γ r)).2.2.1
  have hd : D ^ 2 ≤ G * S := by
    have hc := abs_inner_le_sqrt_mul_sqrt (g t) (γ r) (gradientFun (g t) f (γ r)) V
    rw [inner_gradientFun] at hc
    have hh := (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hc
    change |D|^2 ≤ (Real.sqrt G * Real.sqrt S) ^ 2 at hh
    simpa only [sq_abs,mul_pow,Real.sq_sqrt hG,Real.sq_sqrt hS] using hh
  have hde : (t-s) * D ^ 2 ≤ Ent * S :=
    (mul_le_mul_of_nonneg_left hd (sub_pos.mpr hst).le).trans
      (by nlinarith [mul_le_mul_of_nonneg_right he hS])
  have hEnt : 0 ≤ Ent := (mul_nonneg (sub_pos.mpr hst).le hG).trans he
  have hq : 0 < q := by dsimp [q]; positivity
  have hy := Real.entropy_path_young (sub_pos.mpr hst) (sub_pos.mpr hp) hq hS hEnt hde
  rw [(kernelLogPowerMean_along_curve_hasDerivAt hK has hst htb φ hφ hpos hp γ hγ hr).deriv]
  exact hy
end RicciFlow.Analysis.Heat.Evolving

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ y, 0 < φ y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
include hK hg has hst htb hφ hpos hSR
/-- Integrating the actual exponent-path derivative yields its exact speed cost. -/
theorem kernelLogPowerMean_curve_bound {p L : ℝ} (hp : 1 < p)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hSpeed : ∀ r ∈ Icc (0 : ℝ) 1,
      (g t).inner (γ r) (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ r (1 : ℝ)) ≤ L) :
    kernelLogPowerMean g K s t φ 1 (γ 0) ≤
      kernelLogPowerMean g K s t φ p (γ 1) + L/(4 * (t-s) * (p-1)) := by
  let F := fun z => kernelLogPowerMean g K s t φ (1+(p-1) * z) (γ z)
  let C := L/(4 * (t-s) * (p-1))
  have hc : ContinuousOn F (Icc 0 1) := by
    apply (kernelLogPowerMean_contMDiffOn hK has hst htb φ hφ hpos).continuousOn.comp
      (((continuous_const.add (continuous_const.mul continuous_id)).prodMk
        hγ.continuous).continuousOn)
    intro r hr
    exact ⟨add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sub_pos.mpr hp).le hr.1),mem_univ _⟩
  have hd (r : ℝ) (hr : 0 ≤ r) : DifferentiableAt ℝ F r :=
    (kernelLogPowerMean_along_curve_hasDerivAt hK has hst htb φ hφ hpos hp γ
      (hγ.mdifferentiable (by simp) r) hr).differentiableAt
  have hlow (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : -C ≤ deriv F r := by
    have hh := kernelLogPowerMean_along_curve_deriv_lower hK hg has hst htb φ hφ hpos hSR hp
      γ (hγ.mdifferentiable (by simp) r) hr.1
    have hden : 0 < 4 * (t-s) * (p-1) := by positivity
    have hs := div_le_div_of_nonneg_right (hSpeed r hr) hden.le
    dsimp [C]
    dsimp only at hh
    rw [neg_div] at hh
    linarith
  have ha (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun z => F z+C * z) (deriv F r+C) r := by
    have hh := (hd r hr.1.le).hasDerivAt.add ((hasDerivAt_id r).const_mul C)
    simp only [id_eq,mul_one] at hh
    exact hh
  have hm : MonotoneOn (fun z => F z+C * z) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (f := fun z => F z+C * z) (convex_Icc 0 1)
      (hc.add ((continuous_const.mul continuous_id).continuousOn))
    · intro r hr
      rw [interior_Icc] at hr
      exact (ha r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(ha r hr).deriv]
      linarith [hlow r ⟨hr.1.le,hr.2.le⟩]
  have hh := hm (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
  simpa only [F,C,mul_zero,add_zero,mul_one,add_sub_cancel] using hh

/-- Sharp power Harnack inequality for every real p>1 and the same supplied
kernel on a compact connected super-Ricci flow. -/
theorem kernelEvolution_power_harnack [ConnectedSpace M] {p : ℝ} (hp : 1 < p) (x y : M) :
    (kernelEvolution g K s φ t x) ^ p ≤
      kernelEvolution g K s (fun z => (φ z) ^ p) t y *
        Real.exp (p * (riemannianEDistOf (g t) x y).toReal ^ 2/(4 * (t-s) * (p-1))) := by
  obtain ⟨γ,hγ,h0,h1,hs⟩ := exists_unit_interval_minimizing_curve (g t) x y
  have hh := kernelLogPowerMean_curve_bound hK hg has hst htb φ hφ hpos hSR hp γ hγ
    (fun r _ => (hs r).le)
  rw [h0,h1] at hh
  simp only [kernelLogPowerMean,Real.rpow_one,div_one] at hh
  have hleft : 0 < kernelEvolution g K s φ t x := by
    simpa only [Real.rpow_one] using kernelPowerMoment_pos hK has hst htb φ hφ hpos 1 x
  have hright := kernelPowerMoment_pos hK has hst htb φ hφ hpos p y
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have he : p * Real.log (kernelEvolution g K s φ t x) ≤
      Real.log (kernelEvolution g K s (fun z => φ z ^ p) t y) +
        p * (riemannianEDistOf (g t) x y).toReal ^ 2/(4 * (t-s) * (p-1)) := by
    have h := mul_le_mul_of_nonneg_left hh hp0.le
    field_simp [hp0.ne'] at h ⊢
    nlinarith
  have hx := Real.exp_le_exp.mpr he
  rw [Real.exp_add,Real.exp_log hright] at hx
  simpa only [Real.rpow_def_of_pos hleft,mul_comm p] using hx
end RicciFlow.Analysis.Heat.Evolving
