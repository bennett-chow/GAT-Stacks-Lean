/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ParallelLevelTubeChildren
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxParallelRadial
import RicciFlow.Geometry.Metric.MapDistance
import RicciFlow.Analysis.Heat.SmoothKernelLipschitzLocal

/-! # The retraction of the parallel level tube, over the flow-box child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142
(the normal exponential map `Σ⁰∞ × B²_ρ → ℛ_{-1/2}`).

The frozen `ParallelLevelTubeRetractionStatement` (`ParallelLevelTubeChildren.lean`) is closed here
by `parallelLevelTubeRetraction_of_flowBox` over one generic child,
`ParallelLevelTubeFlowBoxStatement`: about a point `x` whose `ρ`-ball has compact closure, the
translations `Φ(p, s)` along the orthonormal gradients `∇f_a` exist for `p ∈ B(x, ρ/2)` and
`|s| < ρ/2`, jointly smoothly, with radial curves `τ ↦ Φ(p, τ s)` integral curves of
`Z_s = Σ s_a ∇f_a`.

The assembly, proved here:

* `F = (f_a)_a` is `1`-Lipschitz into `ℝᵏ` (`ofReal_norm_levelVec_sub_le`): `⟨e, F⟩` has unit
  gradient for a unit vector `e`.
* The proved `parallelRadialFlowTranslation` (Jacobi fields of parallel fields) gives
  `∂ₛΦ · σ = Σ σ_a ∇f_a` and the isometry of `Φ(·, s)`; along radial curves
  `f(Φ(p, s)) = f(p) + s`.
* For `z ∈ U`, with `x ∈ Σ` and `d(x, z) < ρ/4`, put `π(z) = Φ_x(z, -F(z))`. Uniqueness of integral
  curves makes this independent of `x`; the image of the preconnected ball `B(x, ρ/4)` under
  `p ↦ Φ_x(p, -F(p))` is a preconnected subset of `{f = 0}` through `x`, so `π(z) ∈ Σ ⊆ U`.
* `dπ(v) = A v + Σ σ_a ∇f_a` with `A = dΦ(·, s)` isometric and `σ = d(-F)(v)`; as `f ∘ π = 0`,
  `⟨∇f_b, dπ v⟩ = 0`, so `|dπ v|² = |A v|² - |σ|² ≤ |v|²`. The distance bound for the intrinsic
  distance of `U` follows from `riemannianEDistOf_map_le_of_inner_le`.

No binder is `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `hBoot` or any other
forbidden row binder.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator
  (gradientFun inner_gradientFun gradientFun_sum_smul gradientFun_contMDiffAt)
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (flow box of parallel orthonormal gradients)** (generic; Bamler III
arXiv:2009.03243v2 `RF-30-arxiv-2.tex` line 7142). Let `f_a` (`a < k`) be smooth with orthonormal
gradients, and let the `ρ`-ball about `x` have compact closure. There is a jointly smooth
`Φ : M → ℝᵏ → M` with `Φ(p, 0) = p` such that for `p ∈ B(x, ρ/2)` and `|s| < ρ/2` the radial curve
`τ ↦ Φ(p, τ s)` is an integral curve of `Z_s = Σ s_a ∇f_a` wherever `|τ| |s| < ρ/2`.

*Route.* On `M × ℝᵏ` the field `Y(q, u) = (Σ u_a ∇f_a(q), 0)` is smooth. Cut it off by
`χ₁(q) χ₂(u)`, with `χ₁ ∈ C_c^∞(M)` equal to `1` on the compact `closure B(x, ρ)` and `χ₂` a bump
equal to `1` on `closedBall(0, ρ/2)`; the compactly supported field has a smooth global flow
(`Diffeomorph.compactSupportFlow`). Put `Φ(p, s) = pr₁ Flow₁(p, s)`. The second component is
constant; the first, `c_s(t)`, has speed `≤ |s|` (orthonormality and `0 ≤ χ ≤ 1`), so
`d(p, c_s(t)) ≤ |t| |s| < ρ/2` and `c_s(t) ∈ B(x, ρ)`, where the cutoff is `1`: `c_s` is a `Z_s`
integral curve there. Uniqueness of integral curves gives `c_{τ s}(1) = c_s(τ)`, which is the
radial equation. Size: 250–350.

*Refute verdict.* Not vacuous (`ℝ⁴` with two coordinates: `Φ(p, s) = p + (s, 0)`). Not
over-strong: the time bound `|τ| |s| < ρ/2` keeps the flow line in the compact ball; without
compactness (`M` an open slab) the flow leaves `M`. `k = 0`: `Φ(p, s) = p`. -/
def ParallelLevelTubeFlowBoxStatement : Prop :=
  ∀ (d k : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (f : Fin k → M → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) →
    (∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) →
    ∀ (x : M) (ρ : ℝ), 0 < ρ → IsCompact (closure (riemannianBallOf g x ρ)) →
    ∃ Φ : M → EuclideanSpace ℝ (Fin k) → M,
      ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (𝓡 d) ∞
        (fun p : M × EuclideanSpace ℝ (Fin k) => Φ p.1 p.2) ∧
      (∀ p, Φ p 0 = p) ∧
      ∀ p ∈ riemannianBallOf g x (ρ / 2),
        ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (ρ / 2), ∀ τ : ℝ, |τ| * ‖s‖ < ρ / 2 →
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun τ : ℝ => Φ p (τ • s)) τ
          ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ a, s a • gradientFun g (f a) (Φ p (τ • s))))

namespace ParallelLevelTubeRetraction

/-- The level vector `F(p) = (f_a(p))_a ∈ ℝᵏ`. -/
def levelVec {k : ℕ} {M : Type*} (f : Fin k → M → ℝ) (p : M) : EuclideanSpace ℝ (Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm (fun a => f a p)

theorem levelVec_apply {k : ℕ} {M : Type*} (f : Fin k → M → ℝ) (p : M) (a : Fin k) :
    levelVec f p a = f a p := rfl

theorem contMDiff_levelVec {d k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {f : Fin k → M → ℝ}
    (hsm : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) :
    ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (levelVec f) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.contDiff.contMDiff.comp
    (contMDiff_pi_space.2 hsm)

variable {d k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]

/-- The pairing of `∇f_b` with a combination of orthonormal gradients. -/
theorem inner_grad_comb (g : SmoothRiemannianMetric (𝓡 d) M) {f : Fin k → M → ℝ}
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) (p : M) (b : Fin k) (c : EuclideanSpace ℝ (Fin k)) :
    g.inner p (gradientFun g (f b) p) (∑ a, c a • gradientFun g (f a) p) = c b := by
  simp only [map_sum, map_smul, smul_eq_mul, hON, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The pairing of `w` with a combination of gradients, in the second slot. -/
theorem inner_comb_right (g : SmoothRiemannianMetric (𝓡 d) M) (X : Fin k → (x : M) →
    TangentSpace (𝓡 d) x) (p : M) (w : TangentSpace (𝓡 d) p) (c : EuclideanSpace ℝ (Fin k)) :
    g.inner p w (∑ a, c a • X a p) = ∑ a, c a * g.inner p w (X a p) := by
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The square norm of a combination of orthonormal gradients. -/
theorem inner_comb_comb (g : SmoothRiemannianMetric (𝓡 d) M) {f : Fin k → M → ℝ}
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) (p : M) (c : EuclideanSpace ℝ (Fin k)) :
    g.inner p (∑ a, c a • gradientFun g (f a) p) (∑ a, c a • gradientFun g (f a) p) =
      ∑ a, c a * c a := by
  rw [inner_comb_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [g.symm, inner_grad_comb g hON]

/-- `‖c‖² = Σ c_a²`. -/
theorem norm_sq_eq_sum (c : EuclideanSpace ℝ (Fin k)) : ‖c‖ ^ 2 = ∑ a, c a * c a := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- **`F = (f_a)_a` is `1`-Lipschitz into `ℝᵏ`** for orthonormal gradients. -/
theorem ofReal_norm_levelVec_sub_le (g : SmoothRiemannianMetric (𝓡 d) M) {f : Fin k → M → ℝ}
    (hsm : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a))
    (hON : ∀ a b x, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) (x y : M) :
    ENNReal.ofReal ‖levelVec f y - levelVec f x‖ ≤ riemannianEDistOf g x y := by
  set w := levelVec f y - levelVec f x with hw
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero, ENNReal.ofReal_zero]
    exact bot_le
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set e : EuclideanSpace ℝ (Fin k) := ‖w‖⁻¹ • w with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
  set h : M → ℝ := ∑ a, e a • f a with hh
  have hhz : ∀ z, h z = ∑ a, e a * f a z := fun z => by
    simp [hh, Finset.sum_apply]
  have hgrad : ∀ z, gradientFun g h z = ∑ a, e a • gradientFun g (f a) z := fun z =>
    gradientFun_sum_smul g Finset.univ (fun a => e a)
      (fun a _ => ((hsm a) z).mdifferentiableAt (by simp))
  have hhs : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ h := by
    rw [show h = fun z => ∑ a, e a * f a z from funext hhz]
    exact contMDiff_finsetSum fun a _ => ((contDiff_const.mul contDiff_id).contMDiff).comp (hsm a)
  have hG : ∀ z, g.inner z (gradientFun g h z) (gradientFun g h z) ≤ 1 := by
    intro z
    rw [hgrad, inner_comb_comb g hON, ← norm_sq_eq_sum, hen, one_pow]
  have hbd : RicciFlow.Analysis.Heat.SmoothKernel.GradientBound g h ((1 : NNReal) : ℝ) := by
    intro z v
    rw [← inner_gradientFun g, NNReal.coe_one, one_mul]
    have hCS := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (I := 𝓡 d) g z
      (gradientFun g h z) v
    have h1 : Real.sqrt (g.inner z (gradientFun g h z) (gradientFun g h z)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact hG z
    have hS := Real.sqrt_nonneg (g.inner z v v)
    nlinarith [Real.sqrt_nonneg (g.inner z (gradientFun g h z) (gradientFun g h z))]
  have hlip := RicciFlow.Analysis.Heat.SmoothKernel.edist_le_riemannianEDistOf_of_gradientBound_one
    g (hhs.of_le (by simp)) hbd x y
  have hdiff : h y - h x = ‖w‖ := by
    rw [hhz, hhz, ← Finset.sum_sub_distrib]
    have hwa : ∀ a, w a = f a y - f a x := fun a => by
      rw [hw, PiLp.sub_apply, levelVec_apply, levelVec_apply]
    have hsq := norm_sq_eq_sum w
    calc ∑ a, (e a * f a y - e a * f a x) = ‖w‖⁻¹ * ∑ a, w a * w a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hwa, he, PiLp.smul_apply, smul_eq_mul, hwa]
          ring
      _ = ‖w‖ := by
          rw [← hsq]
          field_simp
  rw [edist_dist, Real.dist_eq, abs_sub_comm, hdiff, abs_of_pos hwpos] at hlip
  exact hlip

end ParallelLevelTubeRetraction

open ParallelLevelTubeRetraction in
/-- **The retraction of the tube, over the flow-box child.** `π(z) = Φ_x(z, -F(z))` for any
`x ∈ Σ` with `d(x, z) < ρ/4`. -/
theorem parallelLevelTubeRetraction_of_flowBox (hbox : ParallelLevelTubeFlowBoxStatement.{u}) :
    ParallelLevelTubeRetractionStatement.{u} := by
  intro d k _ M _ _ _ _ _ g f hsm hON hHess x₀ hx₀ ρ hρ hcb U hU
  have : Nonempty M := ⟨x₀⟩
  generalize hS : connectedComponentIn {x : M | ∀ a, f a x = 0} x₀ = S at hcb hU
  have hSf : ∀ x ∈ S, ∀ a, f a x = 0 := fun x hx =>
    connectedComponentIn_subset {x : M | ∀ a, f a x = 0} x₀ (by rw [hS]; exact hx)
  have hSF : ∀ x ∈ S, levelVec f x = 0 := fun x hx => by
    ext a
    simp [levelVec_apply, hSf x hx a]
  have hdf : ∀ a (p : M) (w : TangentSpace (𝓡 d) p),
      mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (f a) p w = g.inner p (gradientFun g (f a) p) w :=
    fun a p w => (inner_gradientFun g (f a) p w).symm
  have hXs : ∀ a, ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      (fun q => (⟨q, gradientFun g (f a) q⟩ : TangentBundle (𝓡 d) M)) :=
    fun a q => gradientFun_contMDiffAt g ((hsm a).contMDiffAt)
  have hZ1 : ∀ s : EuclideanSpace ℝ (Fin k), ContMDiff (𝓡 d) (𝓡 d).tangent 1
      (fun q => (⟨q, ∑ a, s a • gradientFun g (f a) q⟩ : TangentBundle (𝓡 d) M)) := fun s =>
    (ContMDiff.sum_section (t := fun a q => s a • gradientFun g (f a) q)
      (fun a _ => (hXs a).const_smul_section (a := s a))).of_le (by simp)
  have hball : ∀ (x : M) (r : ℝ), IsOpen (riemannianBallOf g x r) := fun x r =>
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g x)
      continuous_const
  -- an open time interval containing `[-1, 1]` on which the radial equation holds
  have hT : ∀ s : EuclideanSpace ℝ (Fin k), ‖s‖ < ρ / 2 → ∃ T : ℝ, 1 < T ∧
      ∀ τ ∈ Ioo (-T) T, |τ| * ‖s‖ < ρ / 2 := by
    intro s hs
    have hsn := norm_nonneg s
    refine ⟨(3 * ρ / 4) / (‖s‖ + ρ / 4), ?_, fun τ hτ => ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      linarith
    · have hτ' : |τ| < (3 * ρ / 4) / (‖s‖ + ρ / 4) := abs_lt.2 hτ
      have hT2 : (3 * ρ / 4) / (‖s‖ + ρ / 4) * ‖s‖ < ρ / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [mul_lt_mul_of_pos_left hs hρ]
      exact (mul_le_mul_of_nonneg_right hτ'.le hsn).trans_lt hT2
  -- the flow boxes about the points of `Σ`
  have hbox' := fun x (hx : x ∈ S) => hbox d k M g f hsm hON x ρ hρ (hcb x hx)
  choose! Φ hΦs hΦ0 hΦr using hbox'
  have hpar : ∀ (x : M) (a b : Fin k), hessTensorAt g (f a) x = 0 ∧
      g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) = if a = b then 1 else 0 :=
    fun x a b => ⟨hHess a x, hON a b x⟩
  have hR := fun x (hx : x ∈ S) => ParallelRadialGen.parallelRadialFlowTranslation d k M g f
    hsm hpar _ (hball x (ρ / 2)) (ρ / 2) (half_pos hρ) (Φ x) (hΦs x hx).contMDiffOn
    (fun p _ => hΦ0 x hx p) (fun p hp s hs τ hτ => hΦr x hx p hp s hs τ (by
      rw [abs_of_nonneg hτ.1]
      have := mem_ball_zero_iff.1 hs
      nlinarith [norm_nonneg s, hτ.2]))
  -- uniqueness: the boxes agree
  have hagree : ∀ x ∈ S, ∀ x' ∈ S, ∀ y ∈ riemannianBallOf g x (ρ / 2),
      y ∈ riemannianBallOf g x' (ρ / 2) →
      ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (ρ / 2), Φ x y s = Φ x' y s := by
    intro x hx x' hx' y hy hy' s hs
    obtain ⟨T, hT1, hTs⟩ := hT s (mem_ball_zero_iff.1 hs)
    have h₁ : IsMIntegralCurveOn (fun τ : ℝ => Φ x y (τ • s))
        (fun q => ∑ a, s a • gradientFun g (f a) q) (Ioo (-T) T) :=
      fun τ hτ => (hΦr x hx y hy s hs τ (hTs τ hτ)).hasMFDerivWithinAt
    have h₂ : IsMIntegralCurveOn (fun τ : ℝ => Φ x' y (τ • s))
        (fun q => ∑ a, s a • gradientFun g (f a) q) (Ioo (-T) T) :=
      fun τ hτ => (hΦr x' hx' y hy' s hs τ (hTs τ hτ)).hasMFDerivWithinAt
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨by linarith, by linarith⟩ (hZ1 s) h₁ h₂ (by simp [hΦ0 x hx, hΦ0 x' hx'])
    simpa using heq ⟨by linarith, hT1⟩
  -- `f(Φ(p, s)) = f(p) + s`
  have hshift : ∀ x ∈ S, ∀ p ∈ riemannianBallOf g x (ρ / 2),
      ∀ s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (ρ / 2), ∀ a,
      f a (Φ x p s) = f a p + s a := by
    intro x hx p hp s hs a
    obtain ⟨T, hT1, hTs⟩ := hT s (mem_ball_zero_iff.1 hs)
    have hd : ∀ τ ∈ Ioo (-T) T, HasDerivAt (fun τ : ℝ => f a (Φ x p (τ • s))) (s a) τ := by
      intro τ hτ
      have hya := (((hsm a) (Φ x p (τ • s))).mdifferentiableAt (by simp)).hasMFDerivAt
      have h := hya.comp τ (hΦr x hx p hp s hs τ (hTs τ hτ))
      refine (hasMFDerivAt_iff_hasFDerivAt.1 h).congr_fderiv (ContinuousLinearMap.ext_ring ?_)
      change mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (f a) (Φ x p (τ • s))
        ((1 : ℝ) • ∑ b, s b • gradientFun g (f b) (Φ x p (τ • s))) = (1 : ℝ) • s a
      rw [one_smul, one_smul, hdf, inner_grad_comb g hON]
    have hlin : ∀ τ, HasDerivAt (fun τ : ℝ => f a p + τ * s a) (s a) τ := fun τ => by
      simpa using ((hasDerivAt_id' τ).mul_const (s a)).const_add (f a p)
    have hmem : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, by linarith⟩
    have heq : EqOn (fun τ : ℝ => f a (Φ x p (τ • s))) (fun τ => f a p + τ * s a)
        (Ioo (-T) T) :=
      isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
        (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ _ => (hlin τ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by rw [(hd τ hτ).deriv, (hlin τ).deriv]) hmem
        (by simp [hΦ0 x hx])
    simpa using heq ⟨by linarith, hT1⟩
  -- points within `ρ/4` of `x ∈ Σ`
  have hnear : ∀ x ∈ S, ∀ y, riemannianEDistOf g x y < ENNReal.ofReal (ρ / 4) →
      y ∈ riemannianBallOf g x (ρ / 2) ∧
        -levelVec f y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (ρ / 2) := by
    intro x hx y hy
    refine ⟨(hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)) :
      riemannianEDistOf g x y < ENNReal.ofReal (ρ / 2)), ?_⟩
    have h1 := (ofReal_norm_levelVec_sub_le g hsm hON x y).trans_lt hy
    rw [hSF x hx, sub_zero, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h1
    rw [mem_ball_zero_iff, norm_neg]
    linarith
  have hGs : ∀ x ∈ S, ContMDiff (𝓡 d) (𝓡 d) ∞ (fun p => Φ x p (-levelVec f p)) := fun x hx =>
    (hΦs x hx).comp (contMDiff_id.prodMk ((contDiff_neg.contMDiff).comp (contMDiff_levelVec hsm)))
  have hGzero : ∀ x ∈ S, ∀ p, riemannianEDistOf g x p < ENNReal.ofReal (ρ / 4) →
      ∀ a, f a (Φ x p (-levelVec f p)) = 0 := by
    intro x hx p hp a
    obtain ⟨h1, h2⟩ := hnear x hx p hp
    rw [hshift x hx p h1 _ h2 a, PiLp.neg_apply, levelVec_apply]
    ring
  -- the image of `B(x, ρ/4)` is a preconnected subset of the level through `x`
  have hGS : ∀ x ∈ S, ∀ p, riemannianEDistOf g x p < ENNReal.ofReal (ρ / 4) →
      Φ x p (-levelVec f p) ∈ S := by
    intro x hx p hp
    have hC : IsPreconnected (riemannianBallOf g x (ρ / 4)) :=
      (isPathConnected_riemannianBallOf g x (by positivity)).isConnected.isPreconnected
    have hxC : x ∈ riemannianBallOf g x (ρ / 4) := by
      change riemannianEDistOf g x x < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 (by positivity)
    have himg := (hC.image _ (hGs x hx).continuous.continuousOn).subset_connectedComponentIn
      (x := x) (F := {x : M | ∀ a, f a x = 0}) ⟨x, hxC, by simp [hSF x hx, hΦ0 x hx]⟩
      (by
        rintro _ ⟨q, hq, rfl⟩
        exact hGzero x hx q hq)
    have hxS : x ∈ connectedComponentIn {x : M | ∀ a, f a x = 0} x₀ := by rw [hS]; exact hx
    rw [← hS, connectedComponentIn_eq hxS]
    exact himg ⟨p, hp, rfl⟩
  -- the pointwise contraction
  have hbound : ∀ x ∈ S, ∀ y, riemannianEDistOf g x y < ENNReal.ofReal (ρ / 4) →
      ∀ v : TangentSpace (𝓡 d) y,
      g.inner (Φ x y (-levelVec f y))
        (mfderiv (𝓡 d) (𝓡 d) (fun p => Φ x p (-levelVec f p)) y v)
        (mfderiv (𝓡 d) (𝓡 d) (fun p => Φ x p (-levelVec f p)) y v) ≤ g.inner y v v := by
    intro x hx y hy v
    obtain ⟨h1, h2⟩ := hnear x hx y hy
    have hFn : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (fun p => -levelVec f p) :=
      (contDiff_neg.contMDiff).comp (contMDiff_levelVec hsm)
    have hΦd : MDifferentiableAt ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (𝓡 d)
        (fun q : M × EuclideanSpace ℝ (Fin k) => Φ x q.1 q.2) (y, -levelVec f y) :=
      ((hΦs x hx) _).mdifferentiableAt (by simp)
    have hpd : MDifferentiableAt (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (fun p => (p, -levelVec f p)) y :=
      mdifferentiableAt_id.prodMk ((hFn y).mdifferentiableAt (by simp))
    set σ : EuclideanSpace ℝ (Fin k) :=
      mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (fun p => -levelVec f p) y v with hσ
    have hdG : mfderiv (𝓡 d) (𝓡 d) (fun p => Φ x p (-levelVec f p)) y v =
        mfderiv (𝓡 d) (𝓡 d) (fun q => Φ x q (-levelVec f y)) y v +
          ∑ a, σ a • gradientFun g (f a) (Φ x y (-levelVec f y)) := by
      have hc := mfderiv_comp_apply y hΦd hpd v
      have hpm : mfderiv (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
          (fun p => (p, -levelVec f p)) y v = (v, σ) := by
        rw [mfderiv_prodMk (f := fun p : M => p) mdifferentiableAt_id
          ((hFn y).mdifferentiableAt (by simp))]
        change ((mfderiv (𝓡 d) (𝓡 d) id y).prod _) v = _
        rw [mfderiv_id]
        rfl
      rw [hpm] at hc
      refine hc.trans ?_
      rw [← (hR x hx).1 y h1 _ h2 σ]
      exact mfderiv_prod_eq_add_apply (v := (v, σ)) hΦd
    have horth : ∀ b, g.inner (Φ x y (-levelVec f y))
        (gradientFun g (f b) (Φ x y (-levelVec f y)))
        (mfderiv (𝓡 d) (𝓡 d) (fun p => Φ x p (-levelVec f p)) y v) = 0 := by
      intro b
      have hconst : (fun p => f b (Φ x p (-levelVec f p))) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(hball x (ρ / 4)).mem_nhds hy] with p hp
        exact hGzero x hx p hp b
      have h0 := ((hasMFDerivAt_const (I := 𝓡 d) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) y)
        |>.congr_of_eventuallyEq_abuse hconst).mfderiv
      have hc := mfderiv_comp_apply y (((hsm b) (Φ x y (-levelVec f y))).mdifferentiableAt
        (by simp)) (((hGs x hx) y).mdifferentiableAt (by simp)) v
      rw [← hdf, ← hc]
      change mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (fun p => f b (Φ x p (-levelVec f p))) y v = 0
      rw [h0]
      rfl
    rw [hdG] at horth ⊢
    set p₀ := Φ x y (-levelVec f y) with hp₀
    set A := mfderiv (𝓡 d) (𝓡 d) (fun q => Φ x q (-levelVec f y)) y v with hA
    set W := ∑ a, σ a • gradientFun g (f a) p₀ with hW
    have hAA : g.inner p₀ A A = g.inner y v v := (hR x hx).2 y h1 _ h2 v v
    have hXA : ∀ b, g.inner p₀ (gradientFun g (f b) p₀) A = -σ b := by
      intro b
      have h := horth b
      rw [map_add, hW, inner_grad_comb g hON] at h
      linarith
    have hAW : g.inner p₀ A W = -∑ a, σ a * σ a := by
      rw [hW, inner_comb_right, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [g.symm, hXA]
      ring
    have hWW : g.inner p₀ W W = ∑ a, σ a * σ a := inner_comb_comb g hON p₀ σ
    have hWA : g.inner p₀ W A = g.inner p₀ A W := by rw [g.symm]
    have hsq : 0 ≤ ∑ a, σ a * σ a := Finset.sum_nonneg fun a _ => mul_self_nonneg _
    calc g.inner p₀ (A + W) (A + W)
        = g.inner p₀ A A + g.inner p₀ A W + (g.inner p₀ W A + g.inner p₀ W W) := by
          simp only [map_add, FunLike.coe_add, Pi.add_apply]
          ring
      _ ≤ g.inner y v v := by
          rw [hWA, hAA, hAW, hWW]
          linarith
  -- the retraction
  have hzU : ∀ z : U, ∃ x ∈ S, riemannianEDistOf g x z < ENNReal.ofReal (ρ / 4) := by
    intro z
    have hz : (z : M) ∈ (U : Set M) := z.2
    rw [hU] at hz
    exact hz
  choose xz hxzS hxzd using hzU
  have hπU : ∀ z : U, Φ (xz z) z (-levelVec f z) ∈ (U : Set M) := by
    intro z
    rw [hU]
    refine ⟨_, hGS (xz z) (hxzS z) z (hxzd z), ?_⟩
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by positivity)
  let π : U → U := fun z => ⟨Φ (xz z) z (-levelVec f z), hπU z⟩
  have hloc : ∀ z₀ : U, (fun z : U => (π z : M)) =ᶠ[𝓝 z₀]
      fun z : U => Φ (xz z₀) z (-levelVec f z) := by
    intro z₀
    have hO : IsOpen {z : U | riemannianEDistOf g (xz z₀) z < ENNReal.ofReal (ρ / 4)} :=
      isOpen_lt ((DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g _).comp
        continuous_subtype_val) continuous_const
    filter_upwards [hO.mem_nhds (hxzd z₀)] with z hz
    obtain ⟨h1, h2⟩ := hnear (xz z) (hxzS z) z (hxzd z)
    obtain ⟨h1', -⟩ := hnear (xz z₀) (hxzS z₀) z hz
    exact hagree (xz z) (hxzS z) (xz z₀) (hxzS z₀) z h1 h1' _ h2
  have hπs : ContMDiff (𝓡 d) (𝓡 d) 1 π := by
    intro z₀
    rw [← DifferentialGeometry.Manifold.contMDiffAt_subtypeVal_comp_iff]
    have h := contMDiffAt_subtype_iff.mpr ((hGs (xz z₀) (hxzS z₀)) (z₀ : M))
    exact (h.of_le (by simp)).congr_of_eventuallyEq (hloc z₀)
  refine ⟨π, fun z a => hGzero (xz z) (hxzS z) z (hxzd z) a, fun z hz => ?_, fun z z' => ?_⟩
  · apply Subtype.ext
    change Φ (xz z) z (-levelVec f z) = z
    have h0 : levelVec f z = 0 := by
      ext a
      simp [levelVec_apply, hz a]
    rw [h0, neg_zero, hΦ0 (xz z) (hxzS z)]
  · refine RicciFlow.Geometry.Metric.riemannianEDistOf_map_le_of_inner_le (g.restrictOpen U)
      (g.restrictOpen U) hπs (fun z₀ v => ?_) z z'
    change g.inner (π z₀ : M) (mfderiv (𝓡 d) (𝓡 d) π z₀ v) (mfderiv (𝓡 d) (𝓡 d) π z₀ v) ≤
      g.inner (z₀ : M) v v
    have hGd : MDifferentiableAt (𝓡 d) (𝓡 d) (fun z : U => Φ (xz z₀) z (-levelVec f z)) z₀ :=
      (contMDiffAt_subtype_iff.mpr ((hGs (xz z₀) (hxzS z₀)) (z₀ : M))).mdifferentiableAt
        (by simp)
    have hd1 : mfderiv (𝓡 d) (𝓡 d) π z₀ =
        mfderiv (𝓡 d) (𝓡 d) (fun p => Φ (xz z₀) p (-levelVec f p)) (z₀ : M) := by
      rw [← DifferentialGeometry.mfderiv_subtypeVal_comp,
        (hGd.hasMFDerivAt.congr_of_eventuallyEq_abuse (hloc z₀)).mfderiv]
      exact DifferentialGeometry.mfderiv_restrict_open
        (fun p => Φ (xz z₀) p (-levelVec f p)) U z₀
    have hpt : (π z₀ : M) = Φ (xz z₀) z₀ (-levelVec f z₀) := (hloc z₀).eq_of_nhds
    rw [hd1, hpt]
    exact hbound (xz z₀) (hxzS z₀) z₀ (hxzd z₀) v

end RicciFlow.Bamler.Structure
