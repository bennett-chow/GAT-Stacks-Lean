/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChildrenProof
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ScalarRigidity

/-! # Box 2.18, child `hrigid` (cone rigidity at a zero of `R_X`), over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18
(`Thm_metric_soliton_limit_main`, l.746–772), the soliton identities (2.19) (l.750–752), the
last sentence (l.770) "`(X, d)` is either a metric cone or `R > 0` on `ℛ_X`", and l.7655
(`R ≥ 0` on `ℛ`).

`Box218ConeOfScalarZeroStatement` (`Box218ChildrenProof.lean`, frozen) is closed here over the
sibling `Box218ScalarNonnegStatement` (R1) and six children, two of them proved here:

* (R2) `Box218ShrinkerPotentialStatement`: a smooth `f'` on `ℛ_X` with
  `Ric + ∇²f' = g_X / 2` (the first identity of (2.19), read at `τ = 1` through (c));
* (R3) `SingularSpaceRegularPreconnectedStatement`: `ℛ_X` is preconnected (proved here,
  `singularSpaceRegularPreconnected`, from clause 3 of Definition 2.15: `d|_{ℛ_X} = d_{g_X}`);
* (R4) `ShrinkerScalarRigidityStatement`: on a connected, possibly incomplete, gradient shrinker
  with `R ≥ 0`, a zero of `R` forces `∇²f = g / 2` (strong maximum principle for
  `Δ_f R = R - 2|Ric|²`; proved here, `shrinkerScalarRigidity`);
* (R5) `Box218ConeRadialPotentialStatement`: `∇²f' = g_X / 2` on `ℛ_X` gives a vertex `x₀ ∈ X`
  with `f' = c + d(x₀, ·)² / 4` on `ℛ_X`;
* (R6a) `Box218ConeDilationStatement`: the flow of `2∇f' = r ∂_r` gives dilations `δ_λ` of `X`
  fixing `x₀`, scaling `d` by `λ`, preserving `ℛ_X` and moving points along rays;
* (R6b) `Box218ConeOfDilationStatement`: with these, `(X, d)` is the Euclidean cone over
  `{r = 1}` with vertex `x₀` (Cheeger–Colding cone rigidity on the singular space).

*Glue.* `R_X ≥ 0` (R1); take `f'` (R2); `ℛ_X` is connected (R3 and the given point `a`); so
(R4) at `a` gives `∇²f' = g_X / 2`; then (R5), (R6a), (R6b) for the same `f'`, `x₀`, `c`.

*Models checked.* `X = ℝⁿ/Γ` (`Γ ⊂ O(n)` finite), `f' = |x|²/4`, `x₀ = 0`, `δ_λ x = λ x`:
every child holds, and `X` is the cone `C(S^{n-1}/Γ)`. `n = 1`: `R ≡ 0`; the limits are `ℝ`
(cone over two points) and every child holds with `f' = x²/4`.
-/

set_option autoImplicit false
noncomputable section

/-! ## (R4) generic: scalar rigidity of a possibly incomplete gradient shrinker with `R ≥ 0`

A copy of foundation's `ScalarRigidity.lean` (l.25–226) in which the hypothesis
`normalizedGradientRicciSoliton` (completeness, soliton equation, Hamilton normalization) is
replaced by the soliton equation and `R ≥ 0`: completeness entered only through
`normalizedGradientRicciSoliton_scalar_nonneg`. -/

namespace RicciFlow.Bamler.Structure.ShrinkerLocal

open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem shrinkerLocal_scalar_eq_zero_everywhere_of_eq_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : gradientRicciSoliton (I := I) g f 1)
    (hR : ∀ z : M, 0 ≤ metricScalarAt (I := I) g z)
    {x : M} (hx : metricScalarAt (I := I) g x = 0) :
    ∀ y : M, metricScalarAt (I := I) g y = 0 := by
  let R : C^∞⟮I, M; Real⟯ :=
    ⟨(fun z : M => metricScalarAt (I := I) g z),
      metricScalar_smooth (I := I) (M := M) g⟩
  let X : Real → (z : M) → TangentSpace I z := fun _ z =>
    -gradientFun (I := I) g f z
  let u : Real → M → Real := fun t z => Real.exp t * R z
  have hX : ∀ K : Set M, IsCompact K →
      ∃ C : Real, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 1, ∀ z ∈ K,
        g.inner z (X t z) (X t z) ≤ C := by
    intro K hK
    let q : M → Real := fun z => g.inner z
      (gradientFun (I := I) g f z) (gradientFun (I := I) g f z)
    have hq : Continuous q := by
      apply continuous_iff_continuousAt.mpr
      intro z
      have hgrad : ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
          (T% fun y : M => gradientFun (I := I) g f y) z :=
        (gradientFun_smooth (I := I) g f.contMDiff).contMDiffAt
      exact (CovariantDerivative.metric_inner_contMDiffAt
        (I := I) g hgrad hgrad le_rfl).continuousAt
    obtain ⟨C, hC⟩ := hK.bddAbove_image hq.continuousOn
    refine ⟨max C 0, le_max_right C 0, ?_⟩
    intro t ht z hz
    calc
      g.inner z (X t z) (X t z) = q z := by simp [X, q]
      _ ≤ C := hC ⟨z, hz, rfl⟩
      _ ≤ max C 0 := le_max_left C 0
  have hu_cont : ContinuousOn (fun p : Real × M => u p.1 p.2)
      (spacetimeSlab (M := M) 1) := by
    apply Continuous.continuousOn
    dsimp only [u, R]
    fun_prop
  have hu_nonneg : ∀ t ∈ Set.Icc 0 1, ∀ z : M, 0 ≤ u t z := by
    intro t ht z
    exact mul_nonneg (Real.exp_pos _).le
      (hR z)
  have hu_time : ∀ t ∈ Set.Icc 0 1, 0 < t → ∀ z : M,
      DifferentiableWithinAt Real (fun s => u s z) (Set.Icc 0 1) t := by
    intro t ht htpos z
    dsimp only [u]
    exact ((Real.hasDerivAt_exp t).mul_const
      (R z)).differentiableAt.differentiableWithinAt
  have hu_space : ∀ t ∈ Set.Icc 0 1, 0 < t →
      ContMDiff I 𝓘(Real, Real) ∞ (u t) := by
    intro t ht htpos
    dsimp only [u]
    exact contMDiff_const.mul R.contMDiff
  have hu_super : ∀ (t : Real) (ht : t ∈ Set.Icc 0 1) (htpos : 0 < t)
      (z : M),
      0 ≤ derivWithin (fun s => u s z) (Set.Icc 0 1) t -
        (ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ z +
          g.inner z (X t z) (gradientFun (I := I) g (u t) z)) := by
    intro t ht htpos z
    have hderiv : derivWithin (fun s => u s z) (Set.Icc 0 1) t =
        Real.exp t * R z := by
      exact ((Real.hasDerivAt_exp t).mul_const (R z)).hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc (by norm_num : (0 : Real) < 1)).uniqueDiffWithinAt ht)
    have hlap : ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ z =
        Real.exp t * ΔG (I := I) g R z := by
      have hfun : u t = Real.exp t • (R : M → Real) := by
        funext y
        simp [u, smul_eq_mul]
      calc
        ΔG (I := I) g ⟨u t, hu_space t ht htpos⟩ z =
            laplacian (I := I) (LeviCivita (I := I) g) g (u t) z :=
          (laplacian_levi_eq (I := I) g (hu_space t ht htpos) z).symm
        _ = Real.exp t * laplacian (I := I) (LeviCivita (I := I) g) g R z := by
          rw [hfun]
          exact laplacian_const_smul (I := I) (LeviCivita (I := I) g) g
            (Real.exp t) (fun y => R.contMDiff.mdifferentiable (by simp) y)
            ((gradG (I := I) g R).mdifferentiable z)
        _ = Real.exp t * ΔG (I := I) g R z := by
          rw [laplacian_levi_eq (I := I) g R.contMDiff z]
          congr 1
    have hgrad : gradientFun (I := I) g (u t) z =
        Real.exp t • gradientFun (I := I) g R z := by
      have hfun : u t = Real.exp t • (R : M → Real) := by
        funext y
        simp [u, smul_eq_mul]
      rw [hfun]
      exact gradientFun_const_smul (I := I) g (Real.exp t)
        (R.contMDiff.mdifferentiable (by simp) z)
    have hweighted := gradientRicciSoliton_weightedLaplacian_scalar h z
    have hnorm := Tensor0SBundle.normSq0S_nonneg (I := I) g z 2
      (metricRicciAt (I := I) (M := M) g z)
    rw [hderiv, hlap, hgrad]
    change 0 ≤ Real.exp t * R z -
      (Real.exp t * ΔG (I := I) g R z +
        g.inner z (-gradientFun (I := I) g f z)
          (Real.exp t • gradientFun (I := I) g R z))
    rw [one_mul] at hweighted
    change weightedLaplacian (I := I) g f R z =
      R z - 2 * Tensor0SBundle.normSq0S (I := I) g z 2
        (metricRicciAt (I := I) (M := M) g z) at hweighted
    change ΔG (I := I) g R z -
      g.inner z (gradientFun (I := I) g f z)
        (gradientFun (I := I) g R z) =
      R z - 2 * Tensor0SBundle.normSq0S (I := I) g z 2
        (metricRicciAt (I := I) (M := M) g z) at hweighted
    have hinner : g.inner z (-gradientFun (I := I) g f z)
        (Real.exp t • gradientFun (I := I) g R z) =
        -(Real.exp t * g.inner z (gradientFun (I := I) g f z)
          (gradientFun (I := I) g R z)) := by
      simp
    rw [hinner]
    have heq : Real.exp t * R z -
        (Real.exp t * ΔG (I := I) g R z +
          -(Real.exp t * g.inner z (gradientFun (I := I) g f z)
            (gradientFun (I := I) g R z))) =
        2 * Real.exp t * Tensor0SBundle.normSq0S (I := I) g z 2
          (metricRicciAt (I := I) (M := M) g z) := by
      calc
        _ = Real.exp t * (R z -
            (ΔG (I := I) g R z -
              g.inner z (gradientFun (I := I) g f z)
                (gradientFun (I := I) g R z))) := by ring
        _ = _ := by rw [hweighted]; ring
    rw [heq]
    positivity
  intro y
  apply le_antisymm (le_of_not_gt ?_)
    (hR y)
  intro hy
  have hpos :=
    scalar_strong_maximum_principle_fixed_metric_with_locally_bounded_drift_spatial
      (I := I) g (by norm_num : (0 : Real) < 1) X hX u hu_cont hu_nonneg
        hu_time hu_space hu_super (c := y) (mul_pos (Real.exp_pos 1) hy) x
  simp [u, R, hx] at hpos

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem shrinkerLocal_metricRicciAt_eq_zero_of_scalar_eq_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : gradientRicciSoliton (I := I) g f 1)
    (hR : ∀ z : M, 0 ≤ metricScalarAt (I := I) g z)
    {x : M} (hx : metricScalarAt (I := I) g x = 0) (y : M) :
    metricRicciAt (I := I) (M := M) g y = 0 := by
  let R : C^∞⟮I, M; Real⟯ :=
    ⟨(fun z : M => metricScalarAt (I := I) g z),
      metricScalar_smooth (I := I) (M := M) g⟩
  have hR :=
    shrinkerLocal_scalar_eq_zero_everywhere_of_eq_zero
      (I := I) h hR hx
  have hRzero : R = 0 := by
    apply ContMDiffMap.ext
    intro z
    exact hR z
  have hweighted := gradientRicciSoliton_weightedLaplacian_scalar h y
  have hweighted' : weightedLaplacian (I := I) g f R y =
      1 * metricScalarAt (I := I) g y -
        2 * Tensor0SBundle.normSq0S (I := I) g y 2
          (metricRicciAt (I := I) (M := M) g y) := by
    simpa only [R] using hweighted
  have hweightedZero : weightedLaplacian (I := I) g f
      (0 : C^∞⟮I, M; Real⟯) y = 0 := by
    have hlap : ΔG (I := I) g (0 : C^∞⟮I, M; Real⟯) y = 0 := by
      have hzero : (0 : C^∞⟮I, M; Real⟯) =
          ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ)) (M := M) 0 := by
        apply ContMDiffMap.ext
        intro z
        rfl
      rw [hzero]
      exact Δ_g_const (I := I) g 0 y
    have hgrad : gradFun (I := I) g (0 : C^∞⟮I, M; Real⟯) y = 0 := by
      change gradFun (I := I) g (fun _ : M => (0 : Real)) y = 0
      exact gradFun_zero (I := I) g y
    rw [weightedLaplacian_apply, hlap, hgrad]
    simp
  rw [hR y, hRzero, hweightedZero] at hweighted'
  have hnorm : Tensor0SBundle.normSq0S (I := I) g y 2
      (metricRicciAt (I := I) (M := M) g y) = 0 := by
    linarith
  exact (Tensor0SBundle.normSq0S_eq_zero_iff (I := I) g y 2 _).mp hnorm

theorem shrinkerLocal_ricciTensor_eq_zero_of_scalar_eq_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : gradientRicciSoliton (I := I) g f 1)
    (hR : ∀ z : M, 0 ≤ metricScalarAt (I := I) g z)
    {x : M} (hx : metricScalarAt (I := I) g x = 0)
    (y : M) (v w : TangentSpace I y) :
    ricciTensor (I := I) g y v w = 0 := by
  rw [← metricRicciAt_apply_eq_ricciTensor]
  rw [shrinkerLocal_metricRicciAt_eq_zero_of_scalar_eq_zero
    (I := I) h hR hx y]
  rfl

theorem shrinkerLocal_hessFun_eq_half_metric_of_scalar_eq_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : gradientRicciSoliton (I := I) g f 1)
    (hR : ∀ z : M, 0 ≤ metricScalarAt (I := I) g z)
    {x : M} (hx : metricScalarAt (I := I) g x = 0)
    (y : M) (v w : TangentSpace I y) :
    hessFun (I := I) g f y v w = (1 / 2 : Real) * g.inner y v w := by
  have hsol := h y v w
  rw [shrinkerLocal_ricciTensor_eq_zero_of_scalar_eq_zero
    (I := I) h hR hx y v w] at hsol
  norm_num at hsol ⊢
  exact hsol

end RicciFlow.Bamler.Structure.ShrinkerLocal
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## Children -/

/-- **Child (R2): the shrinker potential on `ℛ_X`.** Under the hypothesis of Theorem 2.18, for
every soliton model and every singular space structure on `X` with 2.18(b), (c), there is a
smooth `f' : ℛ_X → ℝ` with `Ric_{g_X} + ∇²f' = g_X / 2`.
*Source:* (2.19), first identity, l.750–752; proof of 2.18 (l.7651, Theorem 15.69).
*Why true:* on `ℛ` the limit conjugate heat flow is `(4πτ)^{-n/2} e^{-f} dg` with `f` smooth
(Theorem 2.4/2.5 regular part), and constant Nash entropy (Theorem 15.69, equality case of
Perelman's monotonicity) gives `Ric + ∇²f = g/(2τ)` on `ℛ_t`. By (c), `g_t = |t| g_X` through
`φ_t`; `Ric` and `∇²` are invariant under constant rescaling, so `f' = f_t ∘ φ_t⁻¹` satisfies
`Ric_{g_X} + ∇²f' = g_X / 2` for every `t`, and all `t` give the same `f'` up to the
self-similarity (only one `t` is needed).
*Size:* large (1000+ lines; split first: the smooth density of `μ_∞` on `ℛ`, the equality case
on the rows passed to the limit, the transfer through (c)). -/
def Box218ShrinkerPotentialStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      ∃ f : C^∞⟮𝓡 n, reg.R; ℝ⟯, gradientRicciSoliton (I := 𝓡 n) reg.g f 1

/-- **Child (R3): `ℛ_X` is preconnected.** For every singular space structure.
*Source:* l.770 uses connectedness of `ℛ_X` implicitly (strong maximum principle);
Definition 2.15, clause 3 (`d|_{ℛ_X} = d_g`).
*Why true:* for `a, b ∈ ℛ_X`, `d_g(a, b) = d(ι a, ι b) < ∞`, so a `C¹` path in `ℛ_X` joins
`a` and `b`. Proved below (`singularSpaceRegularPreconnected`). -/
def SingularSpaceRegularPreconnectedStatement : Prop :=
  ∀ {n : ℕ} (X : Type) [MetricSpace X] (reg : SingularSpaceData n X), PreconnectedSpace reg.R

/-- **Child (R4): scalar rigidity of an incomplete shrinker with `R ≥ 0`.** On a connected
`n`-manifold `M` (not assumed complete), if `Ric + ∇²f = g / 2`, `R ≥ 0` and `R(x) = 0` at one
point, then `∇²f = g / 2` everywhere.
*Source:* behind l.770 ("`□R = 2|Ric|²` and the strong maximum principle").
*Why true:* the soliton identity gives `Δ_f R = R - 2|Ric|²` (foundation
`gradientRicciSoliton_weightedLaplacian_scalar`, which uses only the soliton equation). So
`u = e^t R ≥ 0` is a supersolution of the drift heat equation with the locally bounded drift
`-∇f`, vanishing at `(x, 1)`; the strong maximum principle on the connected `M` gives `R ≡ 0`,
then `|Ric|² = 0`, and the soliton equation gives `∇²f = g / 2`. This is foundation's
`normalizedGradientRicciSoliton_hessFun_eq_half_metric_of_scalar_eq_zero` with its use of
completeness (only through `R ≥ 0`, Chen) replaced by the hypothesis `R ≥ 0`.
Proved below (`shrinkerScalarRigidity`, via `ShrinkerLocal`). -/
def ShrinkerScalarRigidityStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯),
    gradientRicciSoliton (I := 𝓡 n) g f 1 → (∀ z : M, 0 ≤ scalarCurv g z) →
    ∀ x : M, scalarCurv g x = 0 →
      ∀ (y : M) (v w : TangentSpace (𝓡 n) y), hessFun (I := 𝓡 n) g f y v w = (1 / 2) * g.inner y v w

/-- **Child (R5): the potential is a squared distance.** Under the hypothesis of Theorem 2.18,
with 2.18(b), (c): if `ℛ_X` is nonempty and `∇²f' = g_X / 2` on `ℛ_X`, then there are a vertex
`x₀ ∈ X` and `c ∈ ℝ` with `f' = c + d(x₀, ·)² / 4` on `ℛ_X`.
*Source:* behind l.770 (`r = 2√(f' - min f')`).
*Why true:* `|∇f'|² - f'` is locally constant (`∇(|∇f'|²) = 2∇²f'(∇f') = ∇f'`), and constant on
the connected `ℛ_X` (R3), `= -c`; so `r = 2√(f' - c)` has `|∇r| = 1` where `r > 0`, and
`f' - c ≥ 0` (the trajectories of `-∇f'` decrease `f' - c` exponentially). They are unit-speed
`d`-geodesics in `r` (`∇²(r²/2) = g`), have length `r(a)`, and, since `d|_{ℛ_X} = d_g` and `X`
is complete, all converge to one point `x₀ ∈ X` (two such limits have distance `0`, using the
codimension-`4` singular set (box 2.18, `dim_𝓜 𝒮_X ≤ n - 4`) to join almost every pair of points
by a minimizing `ℛ_X`-geodesic). Then `d(x₀, ι a) = r(a)`. In the model `ℝⁿ/Γ`, any `f'` with
`∇²f' = g/2` on `(ℝⁿ ∖ 0)/Γ` lifts to `|x - p|²/4 + c` with `p` fixed by `Γ`, a point of `X`.
*Size:* 600–1000 lines; split next (constancy of `|∇f'|² - f'`, the gradient trajectories, the
limit point and the distance identity). -/
def Box218ConeRadialPotentialStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      Nonempty reg.R → ∀ f : C^∞⟮𝓡 n, reg.R; ℝ⟯,
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      ∃ (x₀ : X) (c : ℝ), ∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4

/-- **Dilations of `X` about `x₀`** (the data produced by (R6a)): maps `δ_λ`, `λ > 0`, scaling
`d` by `λ`, fixing `x₀`, forming a one-parameter group, preserving the regular part
`range ι`, and moving each point along a unit-speed-in-`λ` ray from `x₀`. -/
def IsConeDilationFamily {X : Type} [MetricSpace X] {R : Type} (ι : R → X) (x₀ : X)
    (δ : ℝ → X → X) : Prop :=
  (∀ lam : ℝ, 0 < lam → ∀ x y : X, dist (δ lam x) (δ lam y) = lam * dist x y) ∧
  (∀ lam : ℝ, 0 < lam → δ lam x₀ = x₀) ∧
  (∀ x : X, δ 1 x = x) ∧
  (∀ lam mu : ℝ, 0 < lam → 0 < mu → ∀ x : X, δ lam (δ mu x) = δ (lam * mu) x) ∧
  (∀ lam : ℝ, 0 < lam → ∀ a : R, δ lam (ι a) ∈ range ι) ∧
  ∀ lam mu : ℝ, 0 < lam → 0 < mu → ∀ x : X, dist (δ lam x) (δ mu x) = |lam - mu| * dist x₀ x

/-- **Child (R6a): the radial dilations.** Under the hypothesis of Theorem 2.18, with
2.18(b), (c): if `∇²f' = g_X / 2` on `ℛ_X` and `f' = c + d(x₀, ·)² / 4` on `ℛ_X`, then `X`
carries a dilation family about `x₀` (`IsConeDilationFamily`).
*Source:* behind l.770 ("`∇²(r²/2) = g_X`").
*Why true:* `V = 2∇f' = ∇(r²/2)` has `𝓛_V g_X = 4∇²f' = 2 g_X`, so its flow `Φ_s` (complete on
`ℛ_X`: along trajectories `r` scales by `e^s` and stays positive and finite, and a trajectory
cannot leave `ℛ_X` in finite time because the singular set is dilation-invariant in the limit
picture: `Φ_s` is an `e^s`-homothety of `(ℛ_X, d_g) = (ℛ_X, d|_{ℛ_X})`) satisfies
`Φ_s^* g_X = e^{2s} g_X`. With `d|_{ℛ_X} = d_g` (clause 3), `δ_λ = Φ_{log λ}` is
`λ`-Lipschitz-homothetic on the dense `ℛ_X`, and extends to the completion `X`. The ray identity
holds on trajectories (`∇r` is a unit geodesic field) and passes to `X` by density.
In the model `ℝⁿ/Γ`, `δ_λ x = λ x`.
*Size:* 500–800 lines. -/
def Box218ConeDilationStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (x₀ : X) (c : ℝ),
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      (∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4) →
      ∃ δ : ℝ → X → X, IsConeDilationFamily reg.ι x₀ δ

/-- **Child (R6b): cone rigidity on the singular space.** Under the hypothesis of Theorem 2.18,
with 2.18(b), (c): if `∇²f' = g_X / 2`, `f' = c + d(x₀, ·)² / 4` on `ℛ_X`, and `δ` is a dilation
family about `x₀`, then `(X, d)` is a metric cone with vertex `x₀`.
*Source:* behind l.770 (Cheeger–Colding: `∇²(r²/2) = g` gives a metric cone).
*Why true:* on `ℛ_X ∖ {r = 0}`, `∇²(r²/2) = g_X` gives `g_X = dr² + r² g_Σ` with
`Σ = {r = 1} ∩ ℛ_X` (the flow of `∇r` identifies the level sets homothetically, which is `δ`).
Put `Y = {x : d(x₀, x) = 1}` with the angle metric `d_Y = 2 arcsin(d / 2)` capped at `π`
(`d_Y(y, y') = π` when `d(y, y') = 2`), and `e(x) = (d(x₀, x), δ_{1/d(x₀,x)} x)`. The cone
formula `d(δ_s y, δ_t y')² = s² + t² - 2 s t cos d_Y(y, y')` holds for `y, y' ∈ ℛ_X` joined by
a minimizing `ℛ_X`-geodesic (Euclidean law of cosines in the warped product, Jacobi fields of
`dr² + r² g_Σ`), which is almost every pair by the codimension-`4` singular set, and passes to
`X` by density and continuity of `δ`. *Model:* `ℝⁿ/Γ`, `Y = S^{n-1}/Γ`.
*Size:* 800–1500 lines; split next (warped-product form on `ℛ_X`, law of cosines along
`ℛ_X`-geodesics, a.e. joinability, the isometry `X ≃ᵢ EuclideanCone Y`). -/
def Box218ConeOfDilationStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (W : ℝ),
    (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < Tinf → L.limitNash τ = W) →
    ∀ (hI : IsSolitonTimes L.limit.times) (X : Type) [MetricSpace X] [MeasurableSpace X]
      [BorelSpace X] (Sm : SolitonModel hI L.flow L.limit.conjugate X)
      (reg : SingularSpaceData n X),
      (∀ (t : L.limit.times) (y : L.flow.Slice t),
        (⟨t, y⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart ↔ Sm.phi t y ∈ range reg.ι) →
      (∀ φ ∈ L.regSpacetime.atlas, ∀ s : φ.times, ∃ ψ : φ.Carrier → reg.R,
        (∀ y, reg.ι (ψ y) = Sm.phi (φ (y, s)).val.time (φ (y, s)).val.point) ∧
        ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
          riemannianEDistOf (φ.metric s) a b =
            ENNReal.ofReal (Real.sqrt |(s : ℝ)|) * riemannianEDistOf reg.g (ψ a) (ψ b)) →
      ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (x₀ : X) (c : ℝ) (δ : ℝ → X → X),
      (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
        hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
      (∀ a : reg.R, f a = c + dist x₀ (reg.ι a) ^ 2 / 4) →
      IsConeDilationFamily reg.ι x₀ δ → IsMetricCone x₀

/-! ## Proved child (R4) -/

/-- **(R4)** Scalar rigidity of a connected, possibly incomplete, gradient shrinker with
`R ≥ 0`: a zero of `R` forces `∇²f = g / 2` (`ShrinkerLocal`, foundation's proof without
completeness). -/
theorem shrinkerScalarRigidity : ShrinkerScalarRigidityStatement := by
  intro n _ M _ _ _ _ _ _ g f hf hR x hx y v w
  have hR' : ∀ z : M, 0 ≤ metricScalarAt (I := 𝓡 n) g z := fun z => by
    rw [metricScalar_eq_scal]
    exact hR z
  have hx' : metricScalarAt (I := 𝓡 n) g x = 0 := by
    rw [metricScalar_eq_scal]
    exact hx
  exact ShrinkerLocal.shrinkerLocal_hessFun_eq_half_metric_of_scalar_eq_zero hf hR' hx' y v w

/-! ## Proved child (R3) -/

/-- **(R3)** The regular part of a singular space is preconnected: by clause 3 of
Definition 2.15, `d_g(a, b) = d(ι a, ι b) < ∞`, so a path in `ℛ_X` joins `a` and `b`. -/
theorem singularSpaceRegularPreconnected : SingularSpaceRegularPreconnectedStatement := by
  intro n X _ reg
  refine ⟨isPreconnected_of_forall_pair fun a _ b _ => ?_⟩
  have hfin : riemannianEDistOf reg.g a b < ⊤ := by
    rw [← reg.singular.edist_eq a b]
    exact edist_lt_top _ _
  unfold riemannianEDistOf at hfin
  rw [Manifold.riemannianEDist_def] at hfin
  simp only [iInf_lt_iff] at hfin
  obtain ⟨γ, -⟩ := hfin
  exact ⟨range γ, subset_univ _, ⟨0, γ.source⟩, ⟨1, γ.target⟩,
    isPreconnected_range γ.continuous⟩

/-! ## Glue -/

/-- **`Box218ConeOfScalarZeroStatement`** (l.770, `R_X(a) = 0` case) over `R_X ≥ 0` (R1, the
sibling `Box218ScalarNonnegStatement`) and the children (R2), (R4), (R5), (R6a), (R6b); (R3) is
proved. -/
theorem box218ConeOfScalarZero_of_children (hnonneg : Box218ScalarNonnegStatement)
    (hpot : Box218ShrinkerPotentialStatement) (hrig : ShrinkerScalarRigidityStatement)
    (hrad : Box218ConeRadialPotentialStatement) (hdil : Box218ConeDilationStatement)
    (hcone : Box218ConeOfDilationStatement) : Box218ConeOfScalarZeroStatement := by
  intro n _ Y₀ τ₀ Tinf L W hW hI X _ _ _ Sm reg hiff hmet a ha
  have hR0 := hnonneg L W hW hI X Sm reg hiff hmet
  obtain ⟨f, hf⟩ := hpot L W hW hI X Sm reg hiff hmet
  have : PreconnectedSpace reg.R := singularSpaceRegularPreconnected X reg
  have : ConnectedSpace reg.R := { toPreconnectedSpace := inferInstance, toNonempty := ⟨a⟩ }
  have hhess := hrig reg.R reg.g f hf hR0 a ha
  obtain ⟨x₀, c, hfc⟩ := hrad L W hW hI X Sm reg hiff hmet ⟨a⟩ f hhess
  obtain ⟨δ, hδ⟩ := hdil L W hW hI X Sm reg hiff hmet f x₀ c hhess hfc
  exact ⟨x₀, hcone L W hW hI X Sm reg hiff hmet f x₀ c δ hhess hfc hδ⟩

/-- **`Box218ConeOrPositiveStatement`** (l.770) over `R_X ≥ 0` and the children of the cone
rigidity. -/
theorem box218ConeOrPositive_of_rigidityChildren (hnonneg : Box218ScalarNonnegStatement)
    (hpot : Box218ShrinkerPotentialStatement) (hrig : ShrinkerScalarRigidityStatement)
    (hrad : Box218ConeRadialPotentialStatement) (hdil : Box218ConeDilationStatement)
    (hcone : Box218ConeOfDilationStatement) : Box218ConeOrPositiveStatement :=
  box218ConeOrPositive_of_children hnonneg
    (box218ConeOfScalarZero_of_children hnonneg hpot hrig hrad hdil hcone)

/-- **`Box218ConeOfScalarZeroStatement`** over `R_X ≥ 0` (R1) and the open children (R2), (R5),
(R6a), (R6b); (R3) and (R4) are proved. -/
theorem box218ConeOfScalarZero_of_openChildren (hnonneg : Box218ScalarNonnegStatement)
    (hpot : Box218ShrinkerPotentialStatement) (hrad : Box218ConeRadialPotentialStatement)
    (hdil : Box218ConeDilationStatement) (hcone : Box218ConeOfDilationStatement) :
    Box218ConeOfScalarZeroStatement :=
  box218ConeOfScalarZero_of_children hnonneg hpot shrinkerScalarRigidity hrad hdil hcone

end RicciFlow.Bamler.Structure
