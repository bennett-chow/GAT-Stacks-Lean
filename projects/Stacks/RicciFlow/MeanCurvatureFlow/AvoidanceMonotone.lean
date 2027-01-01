/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.HamiltonMax
import RicciFlow.MeanCurvatureFlow.PairTest

/-! # Under the closest-pair inequality, the distance between two compact flows is nondecreasing

Source: Differential Geometry Stacks Project, Mean Curvature Flow, avoidance/directions
(`/threetheorems/mean-curvature-flow/avoidance/directions.html#result`).

Two flows are given by maps `F : ℝ → K → E` and `G : ℝ → K' → E` from compact parameter spaces
into a real inner product space `E`, with velocities `V_F = ∂ₜF` and `V_G = ∂ₜG` taken at fixed
labels. Their distance at time `t` is `δ(t) = min_{(x, y) ∈ K × K'} |F(t, x) - G(t, y)|`.

* `monotoneOn_iInf_dist` (the abstract avoidance step): suppose `F`, `G`, `V_F`, `V_G` are
  jointly continuous on `[a, b) × K` (resp. `K'`), `V_F`, `V_G` are right time derivatives at
  fixed labels, and at every time `t ∈ [a, b)` and every *minimizing* pair `(x, y)` the
  closest-pair inequality `⟨F(t, x) - G(t, y), V_F(t, x) - V_G(t, y)⟩ ≥ 0` holds. Then `δ` is
  nondecreasing on `[a, b)`. In particular, flows that start disjoint stay disjoint.
* `inner_nonneg_of_pair_test` (where the closest-pair inequality comes from): in codimension
  one (`dim D = dim D' = m`, `dim E = m + 1`), at an interior local minimum `(x, y)` of
  `½ |F(x') - G(y')|²`, every pair of velocities `V_F`, `V_G` whose tangential parts are the
  only deviation from the mean curvature vectors (`V_F - H_F(x) ∈ T_x F`,
  `V_G - H_G(y) ∈ T_y G`) satisfies `⟨F x - G y, V_F - V_G⟩ ≥ 0`. This is the pointwise
  inequality a mean curvature flow `∂ₜF = H_F` (possibly up to a tangential reparametrization)
  should supply to `monotoneOn_iInf_dist`. That connection is not proved here. It goes as
  follows. Fix `t` and a pair `(x, y)` minimizing over `K × K'`. Take inverse charts `u`, `v`
  with `u(ξ) = x`, `v(η) = y`, defined on open neighborhoods of `ξ`, `η`. Global minimality
  gives `½ |F_t(u ξ) - G_t(v η)|² ≤ ½ |F_t(u p) - G_t(v q)|²` for all `(p, q)` near `(ξ, η)`,
  so `(ξ, η)` is a local minimum in charts. The lemma then applies if the composed maps
  `F_t ∘ u` and `G_t ∘ v` are `C²` immersions near `ξ` and `η`, and if the velocities
  `V_F(t, x)`, `V_G(t, y)` at the original fixed labels differ from the chart mean curvature
  vectors by tangent vectors. When `F_t x = G_t y` the pairing is zero.

Proof of `monotoneOn_iInf_dist`. Work with the squared distance
`u(t, (x, y)) = |F(t, x) - G(t, y)|²`, which has right time derivative
`u' = 2 ⟨F - G, V_F - V_G⟩` at fixed labels (the norm itself is not differentiable where the
two flows touch). The minimum `q(t) = min u(t, ·)` is controlled by Hamilton's trick for a
minimum (`RicciFlow.Analysis.HamiltonMax.le_iInf_of_ode_comparison`, with the zero right-hand
side and the constant barrier `φ = q(s)`): since `u' ≥ 0` at every minimizer, `q(s) ≤ q(t)` for
`s ≤ t`. Finally `δ = √q`, because a pair minimizing `u` also minimizes the distance.

Proof of `inner_nonneg_of_pair_test`. If `F x = G y` both sides vanish. Otherwise
`RicciFlow.MeanCurvatureFlow.PairTest.pair_test` shows that both tangent spaces equal the
hyperplane `Zᗮ`, `Z = F x - G y`, so the tangential parts of `V_F`, `V_G` are orthogonal to `Z`,
and gives `⟨Z, H_F - H_G⟩ ≥ 0`.

Codimension one is essential in the second statement. For two curves in `ℝ³` take
`F(s) = (sin s, 0, 1 - cos s)` and `G(t) = (0, sin t, d - 1 + cos t)` with `0 < d < 1`. With
`α = 1 - cos s` and `β = 1 - cos t` one has `|F - G|² - d² = 2 (1 - d)(α + β) + 2 α β ≥ 0`, so
`(0, 0)` is a global minimum with `F 0 - G 0 = -d e₃`. The curvature vectors there are `e₃`
and `-e₃`, so `⟨F 0 - G 0, H_F - H_G⟩ = -2d < 0`. The tangent lines are perpendicular and do
not fill the plane `e₃ᗮ`.

A flow remark of the same kind, with objects of different dimensions: in `ℝ³` take a round
circle of radius `a` and a concentric round sphere of radius `R`, with `0 < a < R`, both
moving by mean curvature. The circle has `r² = a² - 2t` and the sphere `ρ² = R² - 4t`. At
`t* = (R² - a²)/2` both squared radii equal `2a² - R²`. So the circle reaches the sphere while
both are smooth exactly when `R² < 2a²`; then the distance falls from `R - a` to zero. If
`R² = 2a²` both become extinct at `t*`. If `R² > 2a²`, for example `R = 2a`, the circle
disappears at `t = a²/2`, before it reaches the sphere. At a closest pair before contact, the
gap is nonzero. The circle's tangent line is a proper subspace of the plane perpendicular to the
gap, so the two hypersurface frames required in `pair_test` are unavailable. At contact the
pairing itself is zero. Neither example is formalized here.
-/

namespace RicciFlow.MeanCurvatureFlow.AvoidanceMonotone

open Set Filter Topology
open RicciFlow.Analysis.HamiltonMax RicciFlow.MeanCurvatureFlow.MeanCurvatureVector

/-- Joint continuity of the gap `F(t, x) - G(t, y)` on `[a, b) × (K × K')`, from the joint
continuity of `F` on `[a, b) × K` and of `G` on `[a, b) × K'`. -/
theorem continuousOn_gap {K K' E : Type*} [TopologicalSpace K] [TopologicalSpace K']
    [NormedAddCommGroup E] {F : ℝ → K → E} {G : ℝ → K' → E} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ico a b ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (Ico a b ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × (K × K') => F q.1 q.2.1 - G q.1 q.2.2) (Ico a b ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : ℝ × (K × K') => Function.uncurry F (q.1, q.2.1))
      (Ico a b ×ˢ univ) :=
    hF.comp (by fun_prop) fun q hq => ⟨hq.1, mem_univ _⟩
  have h2 : ContinuousOn (fun q : ℝ × (K × K') => Function.uncurry G (q.1, q.2.2))
      (Ico a b ×ˢ univ) :=
    hG.comp (by fun_prop) fun q hq => ⟨hq.1, mem_univ _⟩
  exact h1.sub h2

/-- **Under the closest-pair inequality, the distance between two compact flows is
nondecreasing.** Let `K`, `K'` be nonempty
compact spaces and `F, V_F : ℝ → K → E`, `G, V_G : ℝ → K' → E` jointly continuous on
`[a, b) × K` (resp. `[a, b) × K'`), with `V_F(t, x)` the right time derivative of `F(·, x)` and
`V_G(t, y)` that of `G(·, y)` at each `t ∈ [a, b)`. Suppose the closest-pair inequality
`⟨F(t, x) - G(t, y), V_F(t, x) - V_G(t, y)⟩ ≥ 0` holds at every `t ∈ [a, b)` and every pair
`(x, y)` minimizing `|F(t, ·) - G(t, ·)|` (hypothesis `hpair`). For codimension-one mean
curvature flows, `inner_nonneg_of_pair_test` supplies this sign once its hypotheses are
verified in charts at each minimizing pair: the composed maps are `C²` immersions near the
chart centres, and the velocities at the fixed labels differ from the chart mean curvature
vectors by tangent vectors (see the module docstring; this step is not proved here). Then the
distance `δ(t) = min_{(x, y)} |F(t, x) - G(t, y)|` is nondecreasing on `[a, b)`. The argument
uses every minimizing pair and joint continuity; it needs no smooth choice of a minimizer.

The squared distance `u = |F - G|²` has right derivative `2⟨F - G, V_F - V_G⟩` at fixed labels;
`hpair` makes it nonnegative at every minimizer, and Hamilton's trick for a minimum
(`le_iInf_of_ode_comparison` with zero right-hand side) shows that `min u` never drops below its
value at an earlier time. The continuity hypotheses are those of Hamilton's trick. -/
theorem monotoneOn_iInf_dist {K K' E : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] [TopologicalSpace K'] [CompactSpace K'] [Nonempty K'] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F VF : ℝ → K → E} {G VG : ℝ → K' → E} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Ico a b ×ˢ univ))
    (hG : ContinuousOn (Function.uncurry G) (Ico a b ×ˢ univ))
    (hVF : ContinuousOn (Function.uncurry VF) (Ico a b ×ˢ univ))
    (hVG : ContinuousOn (Function.uncurry VG) (Ico a b ×ˢ univ))
    (hFd : ∀ (x : K), ∀ t ∈ Ico a b, HasDerivWithinAt (fun s => F s x) (VF t x) (Ici t) t)
    (hGd : ∀ (y : K'), ∀ t ∈ Ico a b, HasDerivWithinAt (fun s => G s y) (VG t y) (Ici t) t)
    (hpair : ∀ t ∈ Ico a b, ∀ (x : K) (y : K'),
      (∀ (x' : K) (y' : K'), ‖F t x - G t y‖ ≤ ‖F t x' - G t y'‖) →
      0 ≤ inner ℝ (F t x - G t y) (VF t x - VG t y)) :
    MonotoneOn (fun t => ⨅ p : K × K', ‖F t p.1 - G t p.2‖) (Ico a b) := by
  -- the squared distance and its time derivative at fixed labels
  set u : ℝ → K × K' → ℝ := fun t p => ‖F t p.1 - G t p.2‖ ^ 2 with hu_def
  set u' : ℝ → K × K' → ℝ := fun t p => 2 * inner ℝ (F t p.1 - G t p.2) (VF t p.1 - VG t p.2)
    with hu'_def
  have hgap := continuousOn_gap hF hG
  have hu : ContinuousOn (Function.uncurry u) (Ico a b ×ˢ univ) := hgap.norm.pow 2
  have hu' : ContinuousOn (Function.uncurry u') (Ico a b ×ˢ univ) :=
    continuousOn_const.mul (hgap.inner (continuousOn_gap hVF hVG))
  have hbdd : ∀ t, BddBelow (range (u t)) := fun t => ⟨0, by
    rintro _ ⟨p, rfl⟩
    positivity⟩
  have hbddn : ∀ t, BddBelow (range fun p : K × K' => ‖F t p.1 - G t p.2‖) := fun t => ⟨0, by
    rintro _ ⟨p, rfl⟩
    positivity⟩
  intro s hs t ht hst
  -- `min u` is nondecreasing, by Hamilton's trick on `[s, b)`
  have hsub : Ico s b ⊆ Ico a b := Ico_subset_Ico_left hs.1
  have hq := le_iInf_of_ode_comparison (u := u) (u' := u') (F := fun _ _ => 0)
    (φ := fun _ => ⨅ p, u s p) (a := s) (b := b)
    (hu.mono (prod_mono hsub subset_rfl)) (hu'.mono (prod_mono hsub subset_rfl))
    (fun p r hr => ((hFd p.1 r (hsub hr)).sub (hGd p.2 r (hsub hr))).norm_sq)
    (fun _ _ _ => ⟨0, fun _ _ => (LipschitzWith.const 0).lipschitzOnWith⟩)
    continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun r hr p hp => by
      refine mul_nonneg zero_le_two (hpair r (hsub hr) p.1 p.2 fun x' y' => ?_)
      have h := hp.trans_le (ciInf_le (hbdd r) (x', y'))
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h)
    le_rfl t ⟨hst, ht.2⟩
  -- a pair minimizing the distance at time `s`
  have hcont : Continuous fun p : K × K' => ‖F s p.1 - G s p.2‖ :=
    continuous_slice (g := fun r (p : K × K') => ‖F r p.1 - G r p.2‖) hgap.norm hs
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  refine le_ciInf fun p => ?_
  refine (ciInf_le (hbddn s) p₀).trans ?_
  have h1 : u s p₀ ≤ ⨅ p, u s p := le_ciInf fun p =>
    pow_le_pow_left₀ (norm_nonneg _) (hp₀ (mem_univ p)) 2
  have h2 : u s p₀ ≤ u t p := (h1.trans hq).trans (ciInf_le (hbdd t) p)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- **The closest-pair inequality for codimension-one mean curvature flows.** Let
`F : D → E`, `G : D' → E` be `C²` at `x`, `y` with injective differentials, where
`dim D = dim D' = m` and `dim E = m + 1`, and let `(x, y)` be a local minimum of
`½ |F(x') - G(y')|²`. Let `V_F`, `V_G ∈ E` differ from the mean curvature vectors
`H_F(x)`, `H_G(y)` (traces of the second fundamental form, computed in any bases `b`, `b'`) by
tangent vectors. Then `⟨F x - G y, V_F - V_G⟩ ≥ 0`.

For a mean curvature flow, `V_F = ∂ₜF` is the velocity at a fixed label; the tangential
freedom allows reparametrized flows. When `F x = G y` the inner product is `0`. Otherwise
`PairTest.pair_test` (which uses `dim E = m + 1`) shows that both tangent spaces equal
`(F x - G y)ᗮ`, so the tangential parts drop out, and gives `⟨F x - G y, H_F - H_G⟩ ≥ 0`. -/
theorem inner_nonneg_of_pair_test {D D' E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [FiniteDimensional ℝ D']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} {F : D → E} {G : D' → E} {x : D}
    {y : D'} {VF VG : E} (b : Module.Basis (Fin m) ℝ D) (b' : Module.Basis (Fin m) ℝ D')
    (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G y)
    (hFi : Function.Injective (fderiv ℝ F x)) (hGi : Function.Injective (fderiv ℝ G y))
    (hD : Module.finrank ℝ D = m) (hD' : Module.finrank ℝ D' = m)
    (hE : Module.finrank ℝ E = m + 1)
    (hmin : IsLocalMin (fun p : D × D' => ‖F p.1 - G p.2‖ ^ 2 / 2) (x, y))
    (hVF : VF - meanCurvatureVector F x b ∈ tangentSpace F x)
    (hVG : VG - meanCurvatureVector G y b' ∈ tangentSpace G y) :
    0 ≤ inner ℝ (F x - G y) (VF - VG) := by
  by_cases hZ : F x - G y = 0
  · rw [hZ, inner_zero_left]
  obtain ⟨hTF, hTG, hH⟩ := PairTest.pair_test b b' hF hG hFi hGi hD hD' hE hmin hZ
  rw [hTF] at hVF
  rw [hTG] at hVG
  have h1 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hVF
  have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hVG
  have hsplit : VF - VG = (VF - meanCurvatureVector F x b) - (VG - meanCurvatureVector G y b') +
      (meanCurvatureVector F x b - meanCurvatureVector G y b') := by abel
  rw [hsplit, inner_add_right, inner_sub_right, h1, h2, sub_zero, zero_add]
  exact hH

end RicciFlow.MeanCurvatureFlow.AvoidanceMonotone
