/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ParallelLevelTubeChildren
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceGradientFlowProof
import RicciFlow.Bamler.Structure.SplitRadialConeStructureProof
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Flow
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Topology.Connected.CompactIntersection

/-! # The fiber of the parallel level tube is the level component

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142
("the normal exponential map `Σ⁰∞ × B²_ρ → ℛ_{-1/2}`").

This file proves `ParallelLevelTubeFiberStatement` (`ParallelLevelTubeChildren.lean`) outright
(`parallelLevelTubeFiber`), through the generic lemma `mem_component_of_edist_lt`: a zero `z` of
`f` within `ρ/4` of a point `x` of the level component `Σ` lies in `Σ`.

Proof of the lemma (only orthonormality of the gradients is used). Let
`V = -∑ₐ fₐ ∇fₐ` (`contractField`). Then `dfᵦ(V) = -fᵦ` and `|V|² = |f|²`, so along the flow
`fᵦ(Φₜ w) = e^{-t} fᵦ(w)` and the speed is `e^{-t}|f(w)|`; the flow line from `w` has length
`≤ |f(w)|`. By the mean value inequality for `h = ∑ₐ fₐ(w) fₐ` (`|dh| ≤ |f(w)|`),
`|f(w)| ≤ d(x, w)`. Hence from `w ∈ B(x, ρ/4)` the forward flow stays in `B(x, ρ/2)`, whose
closure is compact, so it exists for all `t ≥ 0` (escape lemma). The sets
`Kₙ = closure Φ(B(x, ρ/4) × [n, ∞))` are compact, connected and decreasing, so their intersection
is connected; it lies in `{f = 0}` (`|f| ≤ e^{-n} ρ/4` on `Kₙ`) and contains `x` and `z` (zeros
of `f` are fixed by `Φ`). So `z` is in the component of `x`, which is `Σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Bundle MeasureTheory TopologicalSpace
open DifferentialGeometry.Geometry.Operator (gradientFun inner_gradientFun gradientFun_smooth)
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure
namespace ParallelLevelTube

/-- Euclidean space `ℝ^d`. -/
local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

section Norm

variable {k : ℕ} {M : Type u} (f : Fin k → M → ℝ)

/-- The Euclidean norm `|f(w)|` of the value of `f`. -/
def normF (w : M) : ℝ :=
  Real.sqrt (∑ a, f a w ^ 2)

theorem normF_nonneg (w : M) : 0 ≤ normF f w :=
  Real.sqrt_nonneg _

theorem normF_sq (w : M) : normF f w ^ 2 = ∑ a, f a w ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg (f a w))

end Norm

section MeanValue

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Mean value along a curve** (copied from
`DifferentialGeometry.Geometry.Collapse.ofReal_abs_sub_le_mul_pathELength`, whose module is not
imported here). If `f` is differentiable at the points of a `C¹` curve `γ` on
`[0, 1]` and `|df(v)| ≤ L |v|_h` there (`L > 0`), then `|f(γ 1) − f(γ 0)| ≤ L · length_h γ`. -/
theorem ofReal_abs_sub_le_mul_pathELength' (h : SmoothRiemannianMetric I M) {f : M → ℝ}
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t)) {L : ℝ} (hL : 0 < L)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
      |mvfderiv I f (γ t) v| ≤ L * Real.sqrt (h.inner (γ t) v v)) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨h.toRiemannianMetric⟩
    ENNReal.ofReal |f (γ 1) - f (γ 0)| ≤ ENNReal.ofReal L * pathELength I γ 0 1 := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨h.toRiemannianMetric⟩
  have henorm : ∀ (z : M) (v : TangentSpace I z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (h.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  have hL0 : ENNReal.ofReal L ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hL
  rcases eq_or_ne (pathELength I γ 0 1) ⊤ with hLtop | hLtop
  · rw [hLtop, ENNReal.mul_top hL0]
    exact le_top
  have hLform : pathELength I γ 0 1 = ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ :=
    pathELength_eq_lintegral_mfderiv_Ioo
  have hucont : ContinuousOn (fun t : ℝ => f (γ t)) (Icc 0 1) := fun t ht =>
    ((hf t ht).continuousAt).comp_continuousWithinAt (hγ.continuousOn t ht)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (γ s))
      (mvfderiv I f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) t := by
    intro t ht
    have hmem : Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      ((hγ.mdifferentiableOn one_ne_zero) t (Ioo_subset_Icc_self ht)).mdifferentiableAt hmem
    have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t) := hf t (Ioo_subset_Icc_self ht)
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => f (γ s)) t := hfd.comp t hγd
    have hdiff : DifferentiableAt ℝ (fun s : ℝ => f (γ s)) t :=
      mdifferentiableAt_iff_differentiableAt.mp hcomp
    have hval : deriv (fun s : ℝ => f (γ s)) t = mvfderiv I f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
      have h := mfderiv_comp t hfd hγd
      rw [mfderiv_eq_fderiv] at h
      have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f (γ t))
        (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm (1 : ℝ)))) h
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using! hv
    have := hdiff.hasDerivAt
    rwa [hval] at this
  have hderivval : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (fun s : ℝ => f (γ s)) t =
      mvfderiv I f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := fun t ht => (hderiv t ht).deriv
  have hbdd : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| ≤
      ENNReal.ofReal L * pathELength I γ 0 1 := by
    rw [hLform, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioo ?_
    filter_upwards with t ht
    rw [hderivval t ht, henorm, ← ENNReal.ofReal_mul hL.le]
    exact ENNReal.ofReal_le_ofReal (hbound t ht _)
  have hfin : ENNReal.ofReal L * pathELength I γ 0 1 < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLtop.lt_top
  have hint : MeasureTheory.IntegrableOn (deriv fun s : ℝ => f (γ s)) (Ioo (0 : ℝ) 1) := by
    refine ⟨(measurable_deriv (fun s : ℝ => f (γ s))).aestronglyMeasurable.restrict, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_enorm]
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ‖deriv (fun s : ℝ => f (γ s)) t‖ₑ
        = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| := by
          refine MeasureTheory.lintegral_congr fun t => ?_
          rw [Real.enorm_eq_ofReal_abs]
      _ ≤ _ := hbdd
      _ < ⊤ := hfin
  have hIint : IntervalIntegrable (deriv fun s : ℝ => f (γ s)) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hint
  have hderivWithin : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => f (γ s))
      (deriv (fun s : ℝ => f (γ s)) t) (Ioi t) t := by
    intro t ht
    have h1 := (hderiv t ht).hasDerivWithinAt (s := Ioi t)
    rwa [← hderivval t ht] at h1
  have hftc : ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => f (γ s)) t = f (γ 1) - f (γ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hucont
      hderivWithin hIint
  have habs : |f (γ 1) - f (γ 0)| ≤ ∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t| := by
    rw [← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hconv : ENNReal.ofReal (∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t|) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |deriv (fun s : ℝ => f (γ s)) t| := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint.abs
      (Filter.Eventually.of_forall fun t => abs_nonneg _)
  calc ENNReal.ofReal |f (γ 1) - f (γ 0)|
      ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, |deriv (fun s : ℝ => f (γ s)) t|) :=
        ENNReal.ofReal_le_ofReal habs
    _ = _ := hconv
    _ ≤ _ := hbdd

end MeanValue

section Field

variable {d k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 d) M]
  [IsManifold (𝓡 d) ∞ M] (g : SmoothRiemannianMetric (𝓡 d) M) (f : Fin k → M → ℝ)

/-- The combination `∑ₐ cₐ ∇fₐ` of the gradients. -/
def gradComb (c : Fin k → ℝ) (y : M) : TangentSpace (𝓡 d) y :=
  ∑ a, c a • gradientFun g (f a) y

/-- The contracting field `V = -∑ₐ fₐ ∇fₐ`. -/
def contractField (y : M) : TangentSpace (𝓡 d) y :=
  gradComb g f (fun a => -f a y) y

theorem inner_gradComb_left (c : Fin k → ℝ) (y : M) (v : TangentSpace (𝓡 d) y) :
    g.inner y (gradComb g f c y) v = ∑ a, c a * g.inner y (gradientFun g (f a) y) v := by
  simp [gradComb]

variable {g f}

theorem inner_gradComb_grad
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) (c : Fin k → ℝ) (y : M) (b : Fin k) :
    g.inner y (gradComb g f c y) (gradientFun g (f b) y) = c b := by
  rw [inner_gradComb_left, Finset.sum_eq_single b
    (fun a _ hab => by rw [hON]; simp [hab])
    (fun h => absurd (Finset.mem_univ b) h), hON]
  simp

theorem inner_gradComb_self
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) (c : Fin k → ℝ) (y : M) :
    g.inner y (gradComb g f c y) (gradComb g f c y) = ∑ a, c a ^ 2 := by
  rw [inner_gradComb_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [g.symm y (gradientFun g (f a) y) (gradComb g f c y), inner_gradComb_grad hON, sq]

theorem mfderiv_contractField
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) (b : Fin k) (y : M) :
    mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (f b) y (contractField g f y) = -f b y := by
  have h1 : mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (f b) y (contractField g f y) =
      g.inner y (gradientFun g (f b) y) (contractField g f y) :=
    (inner_gradientFun g (f b) y _).symm
  rw [h1, g.symm, contractField, inner_gradComb_grad hON]

theorem inner_contractField_self
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) (y : M) :
    g.inner y (contractField g f y) (contractField g f y) = ∑ a, f a y ^ 2 := by
  rw [contractField, inner_gradComb_self hON]
  simp only [neg_sq]

theorem contractField_smooth (hsm : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) :
    ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      (fun y => (⟨y, contractField g f y⟩ : TangentBundle (𝓡 d) M)) := by
  have h : ∀ a ∈ (Finset.univ : Finset (Fin k)), ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      (fun y => (⟨y, (-f a y) • gradientFun g (f a) y⟩ : TangentBundle (𝓡 d) M)) := by
    intro a _
    have h1 := ContMDiff.smul_section (hsm a).neg (gradientFun_smooth g (hsm a))
    exact h1
  have h2 := ContMDiff.sum_section (t := fun a y => (-f a y) • gradientFun g (f a) y) h
  exact h2

theorem contractField_one (hsm : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) :
    ContMDiff (𝓡 d) (𝓡 d).tangent 1
      (fun y => (⟨y, contractField g f y⟩ : TangentBundle (𝓡 d) M)) :=
  (contractField_smooth hsm).of_le (WithTop.coe_le_coe.mpr le_top)

end Field

section Flow

variable {d k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (𝔼 d) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 d) M}
  {f : Fin k → M → ℝ}

/-- Zeros of `f` are fixed by the flow of `V`. -/
theorem flow_eq_self (hsm : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) {y : M}
    (hy : ∀ a, f a y = 0) (t : ℝ) :
    maximalIntegralCurve (contractField g f) y t = y := by
  have hV0 : contractField g f y = 0 := by
    simp only [contractField, gradComb, hy, neg_zero, zero_smul, Finset.sum_const_zero]
  have hc : IsMIntegralCurve (fun _ : ℝ => y) (contractField g f) := isMIntegralCurve_const hV0
  have h0 : (0 : ℝ) ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
    ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
  have ht : t ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  exact (hc.isMIntegralCurveOn _).eqOn_maximalIntegralCurve (contractField_one hsm) h0 rfl ht

/-- Along the flow of `V`, `fᵦ(Φₛ w) = e^{-s} fᵦ(w)`. -/
theorem flow_apply_f (hsm : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a))
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) (w : M) (b : Fin k) {s : ℝ}
    (hs : s ∈ maximalIntegralCurveInterval (contractField g f) w) :
    f b (maximalIntegralCurve (contractField g f) w s) = Real.exp (-s) * f b w := by
  have hv1 := contractField_one (g := g) hsm
  set J := maximalIntegralCurveInterval (contractField g f) w
  set γ := maximalIntegralCurve (contractField g f) w
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (hv1 w)
  have hγ : IsMIntegralCurveOn γ (contractField g f) J :=
    isMIntegralCurveOn_maximalIntegralCurve hv1
  have hJo : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hJc : IsPreconnected J := isPreconnected_maximalIntegralCurveInterval
  have hγ0 : γ 0 = w := maximalIntegralCurve_zero h0
  have hqd : ∀ τ ∈ J, HasDerivAt (fun r => f b (γ r)) (-1 * f b (γ τ)) τ := by
    intro τ hτ
    have hder := (hγ.isMIntegralCurveAt (hJo.mem_nhds hτ)).hasMFDerivAt
    have h := SplitRadialCone.hasDerivAt_comp_of_smulRight hder
      (((hsm b) (γ τ)).mdifferentiableAt (by simp))
    rw [mfderiv_contractField hON] at h
    rw [show -1 * f b (γ τ) = -f b (γ τ) by ring]
    exact h
  have h : f b (γ s) = Real.exp (-1 * s) * f b (γ 0) :=
    eq_exp_mul_of_hasDerivAt hJo hJc h0 hqd s hs
  rw [h, hγ0, neg_one_mul]

omit [T2Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A `C¹` curve with speed at most `F e^{-t}` on `[a, b]` joins points at distance
`≤ F (e^{-a} - e^{-b})`. -/
theorem riemannianEDistOf_le_of_speed_le_exp (g : SmoothRiemannianMetric (𝓡 d) M)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) 1 γ (Icc a b))
    {F : ℝ} (hF : 0 ≤ F) (hC : ∀ t ∈ Icc a b,
      Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ t 1)) ≤ F * Real.exp (-t)) :
    riemannianEDistOf (I := 𝓡 d) g (γ a) (γ b) ≤
      ENNReal.ofReal (F * (Real.exp (-a) - Real.exp (-b))) := by
  let cg : ContinuousRiemannianMetric (𝔼 d) (fun x : M => TangentSpace (𝓡 d) x) :=
    g.toContinuousRiemannianMetric
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 d) x) := ⟨cg.toRiemannianMetric⟩
  have hpath : riemannianEDist (𝓡 d) (γ a) (γ b) ≤ pathELength (𝓡 d) γ a b :=
    riemannianEDist_le_pathELength hγ rfl rfl hab
  change riemannianEDist (𝓡 d) (γ a) (γ b) ≤ _
  refine hpath.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have hpoint : ∀ t ∈ Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ t 1‖ₑ ≤
      ENNReal.ofReal (F * Real.exp (-t)) := by
    intro t ht
    rw [DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
      (I := 𝓡 d) g]
    exact ENNReal.ofReal_le_ofReal (hC t ht)
  refine (setLIntegral_mono' measurableSet_Icc hpoint).trans_eq ?_
  have hcont : Continuous fun t : ℝ => F * Real.exp (-t) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    (Filter.Eventually.of_forall fun t => mul_nonneg hF (Real.exp_pos _).le)]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => -(F * Real.exp (-s))) (F * Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg' t)
    convert (h1.const_mul F).neg using 1
    ring
  have hI : ∫ t in a..b, F * Real.exp (-t) = -(F * Real.exp (-b)) - -(F * Real.exp (-a)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a b)
  rw [hI]
  ring

/-- **The forward flow of `V` from `w` exists for all `t ≥ 0`** if `B(x, R)` is relatively
compact and `d(x, w) + |f(w)| < R`, and stays within `|f(w)|` of `w`. -/
theorem forward_flow (hsm : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a))
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) {x w : M} {R : ℝ}
    (hK : IsCompact (closure (riemannianBallOf g x R)))
    (hw : riemannianEDistOf g x w + ENNReal.ofReal (normF f w) < ENNReal.ofReal R)
    (t : ℝ) (ht : 0 ≤ t) :
    t ∈ maximalIntegralCurveInterval (contractField g f) w ∧
      riemannianEDistOf g w (maximalIntegralCurve (contractField g f) w t) ≤
        ENNReal.ofReal (normF f w) := by
  have hv1 := contractField_one (g := g) hsm
  set J := maximalIntegralCurveInterval (contractField g f) w
  set γ := maximalIntegralCurve (contractField g f) w with hγdef
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (hv1 w)
  have hγ : IsMIntegralCurveOn γ (contractField g f) J :=
    isMIntegralCurveOn_maximalIntegralCurve hv1
  have hJo : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hγ0 : γ 0 = w := maximalIntegralCurve_zero h0
  have hder : ∀ s ∈ J, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (contractField g f (γ s))) :=
    fun s hs => (hγ.isMIntegralCurveAt (hJo.mem_nhds hs)).hasMFDerivAt
  have hsmooth : ∀ s ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 d) 1 γ s := fun s hs =>
    ((hγ.isMIntegralCurveAt (hJo.mem_nhds hs)).contMDiffAt_two (hv1 (γ s))).of_le
      (by norm_num)
  have hmf : ∀ s ∈ J, mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ s 1 = contractField g f (γ s) := by
    intro s hs
    rw [(hder s hs).mfderiv]
    change (1 : ℝ) • contractField g f (γ s) = contractField g f (γ s)
    rw [one_smul]
  have hspeed : ∀ s ∈ J, Real.sqrt (g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) γ s 1)) = normF f w * Real.exp (-s) := by
    intro s hs
    rw [hmf s hs, inner_contractField_self hON]
    have hsum : ∑ a, f a (γ s) ^ 2 = Real.exp (-s) ^ 2 * ∑ a, f a w ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hγdef, flow_apply_f hsm hON w a hs]
      ring
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le, normF]
    ring
  have hF := normF_nonneg f w
  have hdist : ∀ s, 0 ≤ s → Icc 0 s ⊆ J →
      riemannianEDistOf g w (γ s) ≤ ENNReal.ofReal (normF f w) := by
    intro s hs hsub
    have hcont : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 d) 1 γ (Icc 0 s) := fun σ hσ =>
      (hsmooth σ (hsub hσ)).contMDiffWithinAt
    have h := riemannianEDistOf_le_of_speed_le_exp g hs hcont hF
      (fun σ hσ => (hspeed σ (hsub hσ)).le)
    rw [hγ0] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have he := Real.exp_pos (-s)
    rw [neg_zero, Real.exp_zero]
    nlinarith [mul_nonneg hF he.le]
  have hall : ∀ t, 0 ≤ t → t ∈ J := by
    intro t₁ ht₁
    by_contra ht₁J
    have hbdd : BddAbove J := ⟨t₁, fun s hs => by
      by_contra hlt
      exact ht₁J (ordConnected_maximalIntegralCurveInterval.out h0 hs
        ⟨ht₁, (not_le.mp hlt).le⟩)⟩
    have hlub := isLUB_csSup ⟨0, h0⟩ hbdd
    obtain ⟨a, ha, hb0, hsub⟩ :=
      exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB h0 hlub
    have hev1 : ∀ᶠ s in 𝓝[<] sSup J, s ∈ Ioo 0 (sSup J) := Ioo_mem_nhdsLT hb0
    have hev2 := eventually_notMem_nhdsLT_maximalIntegralCurve hv1 h0 hlub hK
    obtain ⟨s, hs1, hs2⟩ := (hev1.and hev2).exists
    apply hs2
    apply subset_closure
    have hsub' : Icc 0 s ⊆ J := fun σ hσ =>
      hsub ⟨lt_of_lt_of_le ha hσ.1, lt_of_le_of_lt hσ.2 hs1.2⟩
    have hd := hdist s hs1.1.le hsub'
    change riemannianEDistOf g x (γ s) < ENNReal.ofReal R
    calc riemannianEDistOf g x (γ s)
        ≤ riemannianEDistOf g x w + riemannianEDistOf g w (γ s) :=
          riemannianEDistOf_triangle g x w (γ s)
      _ ≤ riemannianEDistOf g x w + ENNReal.ofReal (normF f w) := by gcongr
      _ < ENNReal.ofReal R := hw
  exact ⟨hall t ht, hdist t ht fun σ hσ => hall σ hσ.1⟩

end Flow

section Lipschitz

variable {d k : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (𝔼 d) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 d) M} {f : Fin k → M → ℝ}

omit [T2Space M] in
/-- **`f` is `1`-Lipschitz into `ℝᵏ`**: `|f(w)| ≤ d(x, w)` when `f(x) = 0`. -/
theorem ofReal_normF_le (hsm : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a))
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) {x w : M} (hx : ∀ a, f a x = 0) :
    ENNReal.ofReal (normF f w) ≤ riemannianEDistOf g x w := by
  have hF0 := normF_nonneg f w
  rcases hF0.eq_or_lt with hF | hF
  · rw [← hF, ENNReal.ofReal_zero]
    exact zero_le
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨c, hc0, hc1, hc, hlen⟩ := exists_lt_of_edistOf_lt g hr
  let h : M → ℝ := ∑ a, f a w • f a
  have hh : ∀ y, h y = ∑ a, f a w * f a y := fun y => by
    simp only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfa : ∀ a y, HasMFDerivAt (𝓡 d) 𝓘(ℝ, ℝ) (f a) y (mvfderiv (𝓡 d) (f a) y) :=
    fun a y => (((hsm a) y).mdifferentiableAt (by simp)).hasMFDerivAt
  have hhd : ∀ y, HasMFDerivAt (𝓡 d) 𝓘(ℝ, ℝ) h y
      (∑ a, f a w • mvfderiv (𝓡 d) (f a) y) := fun y =>
    HasMFDerivAt.sum fun a _ => (hfa a y).const_smul (f a w)
  have hval : ∀ y (v : TangentSpace (𝓡 d) y), mfderiv (𝓡 d) 𝓘(ℝ, ℝ) h y v =
      g.inner y (gradComb g f (fun a => f a w) y) v := by
    intro y v
    have e1 : mfderiv (𝓡 d) 𝓘(ℝ, ℝ) h y v =
        (∑ a, f a w • mvfderiv (𝓡 d) (f a) y : TangentSpace (𝓡 d) y →L[ℝ] ℝ) v :=
      congrArg (fun L => L v) (hhd y).mfderiv
    rw [e1, inner_gradComb_left, _root_.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [_root_.smul_apply, inner_gradientFun]
    rfl
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace (𝓡 d) (c t),
      |mvfderiv (𝓡 d) h (c t) v| ≤ normF f w * Real.sqrt (g.inner (c t) v v) := by
    intro t _ v
    have e : mvfderiv (𝓡 d) h (c t) v =
        g.inner (c t) (gradComb g f (fun a => f a w) (c t)) v := hval (c t) v
    rw [e]
    refine (DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt g (c t) _
      v).trans_eq ?_
    rw [inner_gradComb_self hON]
    rfl
  have hmain := ofReal_abs_sub_le_mul_pathELength' g hc
    (fun t _ => (hhd (c t)).mdifferentiableAt) hF hbound
  have hmain' : ENNReal.ofReal |h (c 1) - h (c 0)| ≤
      ENNReal.ofReal (normF f w) * metricPathELength (I := 𝓡 d) g c 0 1 := hmain
  have hval1 : h (c 1) - h (c 0) = normF f w * normF f w := by
    rw [hc1, hc0, hh, hh, ← sq, normF_sq]
    simp only [hx, mul_zero, Finset.sum_const_zero, sub_zero, sq]
  rw [hval1, abs_of_nonneg (mul_nonneg hF0 hF0), ENNReal.ofReal_mul hF0] at hmain'
  have hne : ENNReal.ofReal (normF f w) ≠ 0 := (ENNReal.ofReal_pos.mpr hF).ne'
  exact ((ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top).mp hmain').trans hlen.le

/-- **A zero of `f` near the level component lies in it** (generic Riemannian; Bamler III
arXiv:2009.03243v2, line 7142). If the gradients of `f` are orthonormal, `f(x) = 0`, `B(x, ρ)`
is relatively compact, `f(z) = 0` and `d(x, z) < ρ/4`, then `z` lies in the component of
`{f = 0}` through `x`. -/
theorem mem_component_of_edist_lt (hsm : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a))
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) {x z : M} {ρ : ℝ} (hρ : 0 < ρ) (hx : ∀ a, f a x = 0)
    (hK : IsCompact (closure (riemannianBallOf g x ρ))) (hz : ∀ a, f a z = 0)
    (hxz : riemannianEDistOf g x z < ENNReal.ofReal (ρ / 4)) :
    z ∈ connectedComponentIn {y | ∀ a, f a y = 0} x := by
  have hv1 := contractField_one (g := g) hsm
  let B : Set M := riemannianBallOf g x (ρ / 4)
  have hq : ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4) ≤ ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hBF : ∀ w ∈ B, ENNReal.ofReal (normF f w) < ENNReal.ofReal (ρ / 4) := fun w hw =>
    lt_of_le_of_lt (ofReal_normF_le hsm hON hx) hw
  have hfwd : ∀ w ∈ B, ∀ t, 0 ≤ t →
      t ∈ maximalIntegralCurveInterval (contractField g f) w ∧
        riemannianEDistOf g w (maximalIntegralCurve (contractField g f) w t) ≤
          ENNReal.ofReal (normF f w) := fun w hw =>
    forward_flow hsm hON hK ((ENNReal.add_lt_add
      (show riemannianEDistOf g x w < ENNReal.ofReal (ρ / 4) from hw) (hBF w hw)).trans_le hq)
  let Φ : M × ℝ → M := fun p => maximalIntegralCurve (contractField g f) p.1 p.2
  let A : ℕ → Set M := fun n => Φ '' (B ×ˢ Ici (n : ℝ))
  let K : ℕ → Set M := fun n => closure (A n)
  have hcont : ContinuousOn Φ (B ×ˢ Ici 0) :=
    ((TauCeti.contMDiffOn_maximalIntegralCurve (n := ⊤) le_top
      (contractField_smooth (g := g) hsm)).continuousOn).mono
      (fun p hp => (hfwd p.1 hp.1 p.2 hp.2).1)
  have hBc : IsPreconnected B :=
    (isPathConnected_riemannianBallOf g x (by positivity)).isConnected.isPreconnected
  have hsubI : ∀ n : ℕ, B ×ˢ Ici (n : ℝ) ⊆ B ×ˢ Ici 0 := fun n =>
    prod_mono Subset.rfl (Ici_subset_Ici.mpr (Nat.cast_nonneg n))
  have hA : ∀ n, IsPreconnected (A n) := fun n =>
    (hBc.prod isPreconnected_Ici).image Φ (hcont.mono (hsubI n))
  have hAball : ∀ n, A n ⊆ riemannianBallOf g x ρ := by
    rintro n _ ⟨p, ⟨hpB, hpt⟩, rfl⟩
    have hpB' : riemannianEDistOf g x p.1 < ENNReal.ofReal (ρ / 4) := hpB
    have hpt' : (n : ℝ) ≤ p.2 := hpt
    have h1 := (hfwd p.1 hpB p.2 (le_trans (Nat.cast_nonneg n) hpt')).2
    change riemannianEDistOf g x (Φ p) < ENNReal.ofReal ρ
    calc riemannianEDistOf g x (Φ p)
        ≤ riemannianEDistOf g x p.1 + riemannianEDistOf g p.1 (Φ p) :=
          riemannianEDistOf_triangle g x p.1 (Φ p)
      _ < ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4) :=
          ENNReal.add_lt_add hpB' (h1.trans_lt (hBF p.1 hpB))
      _ ≤ ENNReal.ofReal ρ := hq
  have hKc : ∀ n, IsCompact (K n) := fun n =>
    hK.of_isClosed_subset isClosed_closure (closure_mono (hAball n))
  have hanti : Antitone K := fun n m hnm =>
    closure_mono (image_mono (prod_mono Subset.rfl
      (Ici_subset_Ici.mpr (by exact_mod_cast hnm))))
  have hI : IsPreconnected (⋂ n, K n) :=
    DifferentialGeometry.Topology.isPreconnected_iInter_of_directed_isCompact K
      hanti.directed_ge hKc fun n => (hA n).closure
  -- the decay of `f` on `Kₙ`
  have hdecay : ∀ n : ℕ, K n ⊆
      {y | ∑ a, f a y ^ 2 ≤ Real.exp (-(n : ℝ)) ^ 2 * (ρ / 4) ^ 2} := by
    intro n
    refine closure_minimal ?_ (isClosed_le (continuous_finsetSum _ fun a _ =>
      ((hsm a).continuous).pow 2) continuous_const)
    rintro _ ⟨p, ⟨hpB, hpt⟩, rfl⟩
    have hpt' : (n : ℝ) ≤ p.2 := hpt
    have hJ := (hfwd p.1 hpB p.2 (le_trans (Nat.cast_nonneg n) hpt')).1
    have hF4 : normF f p.1 < ρ / 4 :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hBF p.1 hpB)
    change ∑ a, f a (Φ p) ^ 2 ≤ _
    have hsum : ∑ a, f a (Φ p) ^ 2 = Real.exp (-p.2) ^ 2 * normF f p.1 ^ 2 := by
      rw [normF_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change f a (maximalIntegralCurve (contractField g f) p.1 p.2) ^ 2 = _
      rw [flow_apply_f hsm hON p.1 a hJ]
      ring
    rw [hsum]
    have he : Real.exp (-p.2) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he 2)
      (pow_le_pow_left₀ (normF_nonneg f p.1) hF4.le 2) (sq_nonneg _) (sq_nonneg _)
  have hIZ : (⋂ n, K n) ⊆ {y | ∀ a, f a y = 0} := by
    intro y hy
    have hle : ∀ n : ℕ, ∑ a, f a y ^ 2 ≤ Real.exp (-(n : ℝ)) ^ 2 * (ρ / 4) ^ 2 :=
      fun n => hdecay n (mem_iInter.mp hy n)
    have htend : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) ^ 2 * (ρ / 4) ^ 2) atTop (𝓝 0) := by
      have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        tendsto_natCast_atTop_atTop).pow 2).mul_const ((ρ / 4) ^ 2)
      have h0 : (0 : ℝ) = 0 ^ 2 * (ρ / 4) ^ 2 := by ring
      rw [h0]
      exact h
    have hs0 : ∑ a, f a y ^ 2 ≤ 0 := ge_of_tendsto' htend hle
    have hs : ∑ a, f a y ^ 2 = 0 :=
      le_antisymm hs0 (Finset.sum_nonneg fun a _ => sq_nonneg (f a y))
    intro a
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (f a y)).mp hs a
      (Finset.mem_univ a)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hxB : x ∈ B := by
    change riemannianEDistOf g x x < ENNReal.ofReal (ρ / 4)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hmemI : ∀ y ∈ B, (∀ a, f a y = 0) → y ∈ ⋂ n, K n := by
    intro y hyB hy
    refine mem_iInter.mpr fun n => subset_closure ⟨(y, (n : ℝ)), ⟨hyB, Set.self_mem_Ici⟩, ?_⟩
    exact flow_eq_self hsm hy n
  exact hI.subset_connectedComponentIn (hmemI x hxB hx) hIZ (hmemI z hxz hz)

/-- **The tube's zeros lie in the level component.** With the hypotheses of
`ParallelLevelTubeFiberStatement`, a zero of `f` within `ρ/4` of a point of `Σ` lies in `Σ`. -/
theorem mem_levelComponent_of_edist_lt (hsm : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a))
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) {x₀ : M} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb : ∀ x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀,
      IsCompact (closure (riemannianBallOf g x ρ)))
    {x z : M} (hx : x ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀) (hz : ∀ a, f a z = 0)
    (hxz : riemannianEDistOf g x z < ENNReal.ofReal (ρ / 4)) :
    z ∈ connectedComponentIn {x | ∀ a, f a x = 0} x₀ := by
  have hx0 : ∀ a, f a x = 0 := connectedComponentIn_subset _ _ hx
  rw [connectedComponentIn_eq hx]
  exact mem_component_of_edist_lt hsm hON hρ hx0 (hcb x hx) hz hxz

end Lipschitz

end ParallelLevelTube

open ParallelLevelTube

/-- **Child 7a-3(ii-a-1) proved** (generic Riemannian; Bamler III arXiv:2009.03243v2 line 7142):
the fiber `{f = 0} ∩ U` of the `ρ/4`-tube about the level component `Σ` is `Σ`, hence
preconnected. -/
theorem parallelLevelTubeFiber : ParallelLevelTubeFiberStatement.{u} := by
  intro d k _ M _ _ _ _ _ g f hsm hON _ x₀ _ ρ hρ hcb U hU
  set S := connectedComponentIn {x | ∀ a, f a x = 0} x₀ with hSdef
  have hSU : ∀ y ∈ S, y ∈ (U : Set M) := by
    intro y hy
    rw [hU]
    refine ⟨y, hy, ?_⟩
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by positivity)
  have hset : {z : U | ∀ a, f a (z : M) = 0} = ((↑) : U → M) ⁻¹' S := by
    ext z
    constructor
    · intro hz
      have hzU : (z : M) ∈ (U : Set M) := z.2
      rw [hU] at hzU
      obtain ⟨x, hx, hxz⟩ := hzU
      exact mem_levelComponent_of_edist_lt hsm hON hρ hcb hx hz hxz
    · intro hz
      exact connectedComponentIn_subset {x : M | ∀ a, f a x = 0} x₀ (show (z : M) ∈ S from hz)
  have himg : ((↑) : U → M) '' (((↑) : U → M) ⁻¹' S) = S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hSU y hy⟩, hy, rfl⟩
  rw [hset]
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
  convert isPreconnected_connectedComponentIn (F := {x : M | ∀ a, f a x = 0}) (x := x₀) using 1

end RicciFlow.Bamler.Structure
