/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.UniformRadialODE
import RicciFlow.Geometry.LieGroup.CoordinateODELimit
import RicciFlow.Geometry.LieGroup.RadialOperatorEstimate
import RicciFlow.Geometry.LieGroup.DevelopmentLimit
import RicciFlow.Geometry.LieGroup.InverseDifferential

/-! # Actual C¹ development from smooth approximations

Common coefficient bounds choose the domain before the approximating family.
The actual radial ODE, coordinate stability, and curvature-defect estimate
produce a C¹ development of the limiting coefficients. Constructing these
approximations from a distributional Maurer–Cartan equation is a separate step.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Manifold Set Metric
open scoped Topology Manifold ContDiff NNReal
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [T2Space G] [I.Boundaryless]
private local instance : CompleteSpace Q := FiniteDimensional.complete ℝ Q
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [T2Space G] [I.Boundaryless] in
private theorem endpoint_residual (γ : ℝ × P → G)
    (hγ : ContMDiff 𝓘(ℝ, ℝ × P) I ∞ γ) (omega : P → P →L[ℝ] E) (x : P) :
    radialResidualMap (I := I) γ omega 1 x =
      (show P →L[ℝ] E from leftTrivializedDifferential
        (I := I) (J := 𝓘(ℝ, P)) (fun y => γ (1, y)) x) - omega x := by
  have hs : HasFDerivAt (fun y : P => ((1 : ℝ), y))
      (ContinuousLinearMap.inr ℝ ℝ P) x :=
    (hasFDerivAt_const (1 : ℝ) x).prodMk (hasFDerivAt_id x)
  have hd := (hγ.mdifferentiableAt (by simp) (x := (1, x))).hasMFDerivAt.comp x
    hs.hasMFDerivAt
  unfold radialResidualMap
  simp only [one_smul]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  unfold leftTrivializedDifferential
  change _ = (leftTranslateTangentEquiv (I := I) (γ (1, x))).symm
    (mfderiv 𝓘(ℝ, P) I (γ ∘ (fun y : P => ((1 : ℝ), y))) x
      (show TangentSpace 𝓘(ℝ, P) x from v))
  rw [hd.mfderiv]
  rfl

/-- A common coefficient bound selects a radius before all approximating forms.
Uniform coefficient convergence and vanishing actual Maurer–Cartan defects then
produce a normalized genuine C¹ development. Neither radial solutions nor a
limiting derivative are inputs. -/
theorem exists_uniform_radius_development_of_smooth_approximation
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (hc : c 0 = 1)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ r > 0, 2 * r ≤ R ∧ ∀ (omega : P → P →L[ℝ] E)
      (a : ℕ → P → P →L[ℝ] E) (ε : ℕ → ℝ),
      (∀ n, ContDiff ℝ ∞ (a n)) →
      (∀ n, ∀ x ∈ ball (0 : P) R, ‖a n x‖ ≤ M) →
      TendstoUniformlyOn a omega atTop (ball (0 : P) R) →
      (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) →
      (∀ n, ∀ x ∈ ball (0 : P) R, ∀ v w : P,
        ‖maurerCartanDefect (I := I) (G := G) (a n) x v w‖ ≤ ε n * ‖v‖ * ‖w‖) →
      ∃ f : P → G, ContMDiffOn 𝓘(ℝ, P) I 1 f (ball (0 : P) r) ∧ f 0 = 1 ∧
        ∀ x ∈ ball (0 : P) r, (show P →L[ℝ] E from leftTrivializedDifferential
          (I := I) (J := 𝓘(ℝ, P)) f x) = omega x := by
  obtain ⟨r, hr, hrR, hsolve⟩ := exists_uniform_radial_group_ode (P := P) c hc hR hM
  refine ⟨r, hr, hrR, ?_⟩
  intro omega a ε ha habound haconv hε hεconv hdefect
  choose γ hγ hzero hode hstay using fun n => hsolve (a n) (ha n) (habound n)
  have hxnorm (x : P) (hx : x ∈ ball (0 : P) r) : ‖x‖ < r := by
    simpa only [mem_ball, dist_zero_right] using hx
  have hrR' : r ≤ R := by linarith
  have hray (x : P) (hx : x ∈ ball (0 : P) r) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t • x ∈ ball (0 : P) R := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt ((hxnorm x hx).trans_le hrR')
  have hinterval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t ∈ Ioo (-(3 / 2 : ℝ)) (3 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb (n : ℕ) (q : ℝ × P) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ ball (0 : P) r) :
      ‖radialVelocity (a n) q‖ ≤ M * r := by
    exact ((a n (q.1 • q.2)).le_opNorm q.2).trans
      (mul_le_mul (habound n _ (hray q.2 hq.2 q.1 hq.1)) (hxnorm q.2 hq.2).le
        (norm_nonneg q.2) hM)
  have hbcauchy : UniformCauchySeqOn (fun n => radialVelocity (a n)) atTop
      (Icc (0 : ℝ) 1 ×ˢ ball (0 : P) r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro δ hδ
    have hdiv : 0 < δ / (r + 1) := div_pos hδ (by positivity)
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp haconv.uniformCauchySeqOn
      (δ / (r + 1)) hdiv
    refine ⟨N, fun m hm n hn q hq => ?_⟩
    rw [dist_eq_norm]
    change ‖(a m (q.1 • q.2) - a n (q.1 • q.2)) q.2‖ < δ
    calc
      _ ≤ ‖a m (q.1 • q.2) - a n (q.1 • q.2)‖ * ‖q.2‖ :=
        (a m (q.1 • q.2) - a n (q.1 • q.2)).le_opNorm _
      _ ≤ (δ / (r + 1)) * r := mul_le_mul
        (by simpa only [dist_eq_norm] using (hN m hm n hn _ (hray q.2 hq.2 q.1 hq.1)).le)
        (hxnorm q.2 hq.2).le (norm_nonneg q.2) hdiv.le
      _ < (δ / (r + 1)) * (r + 1) := mul_lt_mul_of_pos_left (by linarith) hdiv
      _ = δ := div_mul_cancel₀ δ (by positivity)
  obtain ⟨C, D, hC, hD⟩ := exists_coordinateInvariantFrame_bounds c (0 : Q) 1
  obtain ⟨u, hu, -, -⟩ := exists_uniform_coordinate_limit_of_invariant_odes
    c (0 : Q) 1 C D ⟨M * r, mul_nonneg hM hr.le⟩ hC hD γ
      (fun n => radialVelocity (a n)) (ball (0 : P) r) 1
      (fun n x hx t ht => hode n x hx t (hinterval t ht))
      (fun n x hx t ht => hstay n x hx t ⟨(hinterval t ht).1.le, (hinterval t ht).2.le⟩)
      (fun n x _ => hzero n x) hb hbcauchy
  let fₙ : ℕ → P → G := fun n x => γ n (1, x)
  have hfn (n : ℕ) : ContMDiff 𝓘(ℝ, P) I ∞ (fₙ n) :=
    (hγ n).comp ((contDiff_const.prodMk contDiff_id).contMDiff)
  have huend : TendstoUniformlyOn (fun n x => c.symm (fₙ n x))
      (fun x => u (1, x)) atTop (ball (0 : P) r) := by
    simpa only [Function.comp_def, show (fun x : P => ((1 : ℝ), x)) ⁻¹'
      (Icc (0 : ℝ) 1 ×ˢ ball (0 : P) r) = ball (0 : P) r from by ext; simp]
      using hu.comp (fun x : P => ((1 : ℝ), x))
  let S : Set (ℝ × P) := Ioo (-(3 / 2 : ℝ)) (3 / 2) ×ˢ ball (0 : P) r
  have hres (n : ℕ) (x : P) (hx : x ∈ ball (0 : P) r) :
      ‖(show P →L[ℝ] E from leftTrivializedDifferential
        (I := I) (J := 𝓘(ℝ, P)) (fₙ n) x) - a n x‖ ≤
      gronwallBound 0 (‖tangentBracket (I := I) (G := G)‖ * (M * r)) (ε n * r) 1 := by
    rw [← endpoint_residual (γ n) (hγ n)]
    apply norm_radialResidualMap_le_gronwallBound_one (γ n) (hγ n) 1 (hzero n) (a n) (ha n)
      (S := S) (isOpen_Ioo.prod isOpen_ball)
      (fun q hq => hode n q.2 hq.2 q.1 hq.1) x
      (fun t ht => ⟨hinterval t ht, hx⟩) (mul_nonneg hM hr.le) (mul_nonneg (hε n) hr.le)
      (fun t ht => hb n (t, x) ⟨ht, hx⟩) ?_ (by simp)
    intro t ht v
    calc
      _ ≤ ε n * ‖v‖ * ‖x‖ := hdefect n _ (hray x hx t ht) v x
      _ ≤ ε n * ‖v‖ * r := mul_le_mul_of_nonneg_left (hxnorm x hx).le
        (mul_nonneg (hε n) (norm_nonneg v))
      _ = ε n * r * ‖v‖ := by ring
  have hresconv : Tendsto
      (fun n => gronwallBound 0 (‖tangentBracket (I := I) (G := G)‖ * (M * r))
        (ε n * r) 1) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, gronwallBound_ε0_δ0] using
      (gronwallBound_continuous_ε 0
        (‖tangentBracket (I := I) (G := G)‖ * (M * r)) 1).continuousAt.tendsto.comp
        (hεconv.mul_const r)
  have hAconv : TendstoUniformlyOn
      (fun n x => (show P →L[ℝ] E from leftTrivializedDifferential
        (I := I) (J := 𝓘(ℝ, P)) (fₙ n) x)) omega atTop (ball (0 : P) r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [hresconv (gt_mem_nhds (half_pos hδ)),
      Metric.tendstoUniformlyOn_iff.mp haconv (δ / 2) (half_pos hδ)] with n hn hn'
    intro x hx
    have hxR : x ∈ ball (0 : P) R := ball_subset_ball hrR' hx
    have he : dist (a n x)
        (show P →L[ℝ] E from leftTrivializedDifferential
          (I := I) (J := 𝓘(ℝ, P)) (fₙ n) x) < δ / 2 := by
      rw [dist_comm, dist_eq_norm]
      exact (hres n x hx).trans_lt hn
    calc
      _ ≤ dist (omega x) (a n x) + dist (a n x)
          (show P →L[ℝ] E from leftTrivializedDifferential
            (I := I) (J := 𝓘(ℝ, P)) (fₙ n) x) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hn' x hxR)
        he
      _ = δ := by ring
  have homega : ContinuousOn omega (ball (0 : P) r) :=
    (haconv.continuousOn (Eventually.frequently
      (Eventually.of_forall fun n => (ha n).continuous.continuousOn))).mono (ball_subset_ball hrR')
  obtain ⟨hfraw, hdfraw⟩ := development_of_coordinate_limit c isOpen_ball
    (fun n => (hfn n).mdifferentiable (by simp) |>.mdifferentiableOn)
    huend.tendstoLocallyUniformlyOn hAconv.tendstoLocallyUniformlyOn homega
  let raw : P → G := fun x => c (u (1, x))
  let f : P → G := fun x => (raw 0)⁻¹ * raw x
  refine ⟨f, contMDiffOn_const.mul hfraw, by simp [f], ?_⟩
  intro x hx
  have hd : MDifferentiableAt 𝓘(ℝ, P) I raw x :=
    (hfraw.mdifferentiableOn (by simp) x hx).mdifferentiableAt (isOpen_ball.mem_nhds hx)
  change (show P →L[ℝ] E from leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P))
    (fun y => (raw 0)⁻¹ * raw y) x) = omega x
  rw [leftTrivializedDifferential_mul mdifferentiableAt_const hd,
    leftTrivializedDifferential_const]
  simpa using hdfraw x hx

end LieGroup
