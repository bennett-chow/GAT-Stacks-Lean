/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesChildren
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceGradientFlowProof
import RicciFlow.Bamler.MetricFlow.RegularChartMeasure
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Extension

/-! # Locally uniform local lines (Theorem 15.50 (v), the ODE step)

Proof of the child `Thm1550LocalUniformLinesStatement` (`Thm1550EntropyLocalLinesChildren.lean`),
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX line 5397.

* `thm1550Uniform_gradientLines` (generic): on a Riemannian manifold, if `|∇f| = 1` then near every
  point `p₀` the integral curves of `∇f` exist on a common interval `[-ε, ε]`
  (`exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ioo`), have unit speed, so are
  `1`-Lipschitz for the Riemannian distance (`riemannianEDistOf_le_of_speed_le`) and stay in a
  prescribed neighbourhood of `p₀`, and satisfy `f(γ σ) = f(γ 0) + σ` (`df(∇f) = |∇f|² = 1`).
* `thm1550LocalUniformLines`: take a regular chart `c` through `(t, p)`; every point of its slice
  at `t` is regular with time in `(a, 0)`, so `y∞_l` is smooth there (`Thm1550Converges`) with
  `|∇y∞_l| = 1` (`Thm1550Gram`). Apply the generic lemma inside the neighbourhood on which the
  slice map is an isometry (`RegularChart.localIsometry`); the image of the initial
  neighbourhood is a neighbourhood of `p` since the slice map is an open embedding
  (`RegularChart.isOpenEmbedding_slice`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Unit gradient lines, locally uniformly.** On a Riemannian manifold, let `f` be smooth
with `|∇f| = 1`. For every `p₀` and every neighbourhood `U` of `p₀` there are a neighbourhood
`w` of `p₀` and `ε > 0` such that through every `q ∈ w` passes a curve `γ` on `[-ε, ε]` in `U`,
`1`-Lipschitz for the Riemannian distance, with `f(γ σ) = f(q) + σ`. -/
theorem thm1550Uniform_gradientLines {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric (𝓡 n) N) {f : N → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : ∀ z, g.inner z (gradientFun g f z) (gradientFun g f z) = 1)
    (p₀ : N) {U : Set N} (hU : U ∈ 𝓝 p₀) :
    ∃ w ∈ 𝓝 p₀, ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ w, ∃ γ : ℝ → N, γ 0 = q ∧
      (∀ σ ∈ Icc (-ε) ε, γ σ ∈ U) ∧
      (∀ σ ∈ Icc (-ε) ε, ∀ σ' ∈ Icc (-ε) ε,
        riemannianEDistOf (I := 𝓡 n) g (γ σ) (γ σ') ≤ ENNReal.ofReal |σ - σ'|) ∧
      ∀ σ ∈ Icc (-ε) ε, f (γ σ) = f q + σ := by
  have hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, gradientFun g f x⟩ : TangentBundle (𝓡 n) N) := gradientFun_smooth g hf
  have hv1 : ContMDiff (𝓡 n) (𝓡 n).tangent 1
      fun x => (⟨x, gradientFun g f x⟩ : TangentBundle (𝓡 n) N) :=
    hW.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨w₁, hw₁, ε₁, hε₁, hcurve⟩ :=
    exists_mem_nhds_forall_exists_isMIntegralCurveOn_Ioo (hv1 p₀)
  obtain ⟨r, hr, hrU⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_pos_riemannianClosedBallOf_subset_of_mem_nhds
      g p₀ hU
  have hbo : IsOpen (riemannianBallOf g p₀ (r / 2)) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g p₀)
      continuous_const
  have hball : riemannianBallOf g p₀ (r / 2) ∈ 𝓝 p₀ := by
    refine hbo.mem_nhds ?_
    change riemannianEDistOf g p₀ p₀ < ENNReal.ofReal (r / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  set ε : ℝ := min (ε₁ / 2) (r / 4) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεε₁ : ε < ε₁ := (min_le_left _ _).trans_lt (by linarith)
  have hεr : ε ≤ r / 4 := min_le_right _ _
  refine ⟨w₁ ∩ riemannianBallOf g p₀ (r / 2), inter_mem hw₁ hball, ε, hε, ?_⟩
  rintro q ⟨hqw, hqb⟩
  obtain ⟨γ, hγ0, hγ⟩ := hcurve 0 q hqw
  rw [zero_sub, zero_add] at hγ
  have hIcc : Icc (-ε) ε ⊆ Ioo (-ε₁) ε₁ := Icc_subset_Ioo (by linarith) hεε₁
  have hder : ∀ s ∈ Ioo (-ε₁) ε₁,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (gradientFun g f (γ s))) :=
    fun s hs => (hγ.isMIntegralCurveAt (isOpen_Ioo.mem_nhds hs)).hasMFDerivAt
  have hsmooth : ∀ s ∈ Ioo (-ε₁) ε₁, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 γ s := fun s hs =>
    ((hγ.isMIntegralCurveAt (isOpen_Ioo.mem_nhds hs)).contMDiffAt_two (hv1 (γ s))).of_le
      (by norm_num)
  have hmf : ∀ s ∈ Ioo (-ε₁) ε₁, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1 = gradientFun g f (γ s) := by
    intro s hs
    rw [(hder s hs).mfderiv]
    change (1 : ℝ) • gradientFun g f (γ s) = gradientFun g f (γ s)
    rw [one_smul]
  have hdist : ∀ a b, a ≤ b → Icc a b ⊆ Ioo (-ε₁) ε₁ →
      riemannianEDistOf (I := 𝓡 n) g (γ a) (γ b) ≤ ENNReal.ofReal (b - a) := by
    intro a b hab hsub
    have hC : ∀ s ∈ Icc a b, Real.sqrt (g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)) ≤ 1 := fun s hs => by
      rw [hmf s (hsub hs), hunit, Real.sqrt_one]
    have h := GradientFlowBall.riemannianEDistOf_le_of_speed_le g hab
      (fun s hs => (hsmooth s (hsub hs)).contMDiffWithinAt) hC
    rwa [one_mul] at h
  have hdist' : ∀ σ ∈ Icc (-ε) ε, ∀ σ' ∈ Icc (-ε) ε,
      riemannianEDistOf (I := 𝓡 n) g (γ σ) (γ σ') ≤ ENNReal.ofReal |σ - σ'| := by
    intro σ hσ σ' hσ'
    rcases le_total σ σ' with h | h
    · have hs : Icc σ σ' ⊆ Ioo (-ε₁) ε₁ := (Icc_subset_Icc hσ.1 hσ'.2).trans hIcc
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact hdist σ σ' h hs
    · have hs : Icc σ' σ ⊆ Ioo (-ε₁) ε₁ := (Icc_subset_Icc hσ'.1 hσ.2).trans hIcc
      rw [abs_of_nonneg (by linarith), DifferentialGeometry.riemannianEDistOf_comm]
      exact hdist σ' σ h hs
  have hmemU : ∀ σ ∈ Icc (-ε) ε, γ σ ∈ U := by
    intro σ hσ
    apply hrU
    change riemannianEDistOf g p₀ (γ σ) ≤ ENNReal.ofReal r
    have h1 : riemannianEDistOf (I := 𝓡 n) g q (γ σ) ≤ ENNReal.ofReal (r / 4) := by
      have h := hdist' 0 ⟨by linarith, by linarith⟩ σ hσ
      rw [hγ0] at h
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [zero_sub, abs_neg]
      exact (abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩).trans hεr
    have hq : riemannianEDistOf (I := 𝓡 n) g p₀ q < ENNReal.ofReal (r / 2) := hqb
    calc riemannianEDistOf g p₀ (γ σ)
        ≤ riemannianEDistOf g p₀ q + riemannianEDistOf g q (γ σ) :=
          DifferentialGeometry.riemannianEDistOf_triangle g _ _ _
      _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 4) := add_le_add hq.le h1
      _ = ENNReal.ofReal (r / 2 + r / 4) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
  have hfd : ∀ s ∈ Ioo (-ε₁) ε₁, HasDerivAt (f ∘ γ) 1 s := by
    intro s hs
    have h := SplitRadialCone.hasDerivAt_comp_of_smulRight (hder s hs)
      ((hf (γ s)).mdifferentiableAt (by simp))
    have h1 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ s) (gradientFun g f (γ s)) = 1 := by
      exact (inner_gradientFun g f (γ s) _).symm.trans (hunit (γ s))
    rwa [h1] at h
  have heq := isOpen_Ioo.eqOn_of_deriv_eq (𝕜 := ℝ) (f := f ∘ γ) (g := fun σ => f q + σ)
    isPreconnected_Ioo (fun s hs => (hfd s hs).differentiableAt.differentiableWithinAt)
    ((differentiable_const _).add differentiable_id).differentiableOn
    (fun s hs => by
      rw [(hfd s hs).deriv, ((hasDerivAt_id' s).const_add (f q)).deriv])
    (x := 0) ⟨by linarith, by linarith⟩ (by simp [hγ0])
  exact ⟨γ, hγ0, hmemU, hdist', fun σ hσ => heq (hIcc hσ)⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`Thm1550LocalUniformLinesStatement`**, proved. -/
theorem thm1550LocalUniformLines {k : ℕ} : Thm1550LocalUniformLinesStatement.{u} E k := by
  intro _ Y Z y hlim hy φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ yinf hconv hgram hhess htime
    htie hker t hat ht0 l p hp
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨c, hcN, ⟨p₀, s⟩, hps⟩ := hp
  have hst : (s : ℝ) = t := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hps
  have hs : (t : ℝ) ∈ c.times := hst ▸ s.2
  have hsτ : s = ⟨t, hs⟩ := Subtype.ext hst
  subst hsτ
  have hp₀ : c.slice ⟨t, hs⟩ p₀ = p := (c.eq_slice_of_toSpaceTime_eq (t := ⟨t, hs⟩) hps).2
  have hreg : ∀ q, c.toSpaceTime (q, ⟨t, hs⟩) ∈ thm1550Reg R.flow a := fun q =>
    ⟨c.isRegularPoint (q, ⟨t, hs⟩) hcN, hat, ht0⟩
  have hfN : ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
      (fun q => yinf l (c.toSpaceTime (q, ⟨t, hs⟩))) := (hconv.2 c t hs hreg).1 l
  have hunit : ∀ z, (c.metric t).inner z
      (gradientFun (c.metric t) (fun q => yinf l (c.toSpaceTime (q, ⟨t, hs⟩))) z)
      (gradientFun (c.metric t) (fun q => yinf l (c.toSpaceTime (q, ⟨t, hs⟩))) z) = 1 :=
    fun z => by simpa using hgram c t hs hreg l l z
  obtain ⟨Uiso, hUiso, hiso⟩ := c.localIsometry ⟨t, hs⟩ p₀
  obtain ⟨w, hw, ε, hε, hlines⟩ := thm1550Uniform_gradientLines (c.metric t) hfN hunit p₀ hUiso
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hT]; exact h
  have hacc : IsLeftAccumulationTime R.times t := fun δ hδ =>
    ⟨t - δ / 2, hmem _ (by linarith), by linarith, by linarith⟩
  have hemb := c.isOpenEmbedding_slice hs hacc
  refine ⟨c.slice ⟨t, hs⟩ '' w, ?_, ε, hε, ?_⟩
  · rw [← hp₀]
    exact hemb.isOpenMap.image_mem_nhds hw
  · rintro _ ⟨q₀, hq₀, rfl⟩ _
    obtain ⟨γ, hγ0, hγU, hγd, hγf⟩ := hlines q₀ hq₀
    refine ⟨fun σ => c.slice ⟨t, hs⟩ (γ σ), by simp only [hγ0],
      fun σ _ => c.isRegularPoint (γ σ, ⟨t, hs⟩) hcN, ?_, fun σ hσ => hγf σ hσ⟩
    intro σ hσ σ' hσ'
    rw [hiso _ (hγU σ hσ) _ (hγU σ' hσ'), ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
    exact hγd σ hσ σ' hσ'

end RicciFlow.Bamler.Structure
