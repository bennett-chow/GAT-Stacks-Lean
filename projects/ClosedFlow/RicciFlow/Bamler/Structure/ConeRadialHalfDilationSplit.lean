/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ConeRadialZeroUniqueSplit
import RicciFlow.Bamler.Structure.Box218RadialIntegralCurveDenseSplit

/-! # Box 2.18, (HD): half-dilation on a singular space, split over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, l.770 (the cone alternative),
with l.769 (2.16(d) for `X`). The source gives no proof of l.770; the route is ours (J457).

`ConeRadialHalfDilationStatement` (HD, `Box218ConeRadialZeroUniqueSplit.lean`, frozen) is closed
here (`coneRadialHalfDilation_of_children`) over three children, the third taken over properness
(`coneRadialHalfDilation_of_properChildren`, sharing J464's (Db-1)
`SingularSpaceProperStatement`). Write `F = f - c` and `W = -2∇f` (`coneRadialHomothetyField`).
Since `𝓛_{∇f} g = 2∇²f = g`, the local flow `Φ_t` of `W` has `Φ_t^* g = e^{-2t} g`, so
`Φ_{log 2}` halves lengths, and `F ∘ Φ_t = e^{-2t} F`.

* (HD-1) `ConeRadialFlowDisplacementStatement` (generic Riemannian, OPEN): a flow line of `W` on
  `[0, log 2]` from `p` has `d_g(p, Φ_{log 2} p) ≤ √F(p)`.
* (HD-2) `ConeRadialFlowLocalHalfStatement` (generic Riemannian, OPEN): near a point whose flow
  line of `W` lives on `[0, log 2]`, the time-`log 2` map is `1/2`-Lipschitz for `d_g`.
* (HD-3) `ConeRadialSweepAvoidanceStatement` (singular space, the hard part): near `a, b`
  there is a curve `σ` in `ℛ_X` of metric length `≤ d(σ 0, σ 1) + ε` all of whose points have a
  flow line of `W` in `ℛ_X` on `[0, log 2]`. Proved from (Db-1) properness (J464,
  `Box218RadialIntegralCurveDenseSplit.lean`) and its proper form (HD-3P)
  `ConeRadialSweepAvoidanceProperStatement` (OPEN).
* PROVED: the chain lemma `edist_le_half_eVariationOn_of_locally` (local `1/2`-contraction along a
  parameter interval gives `d(Ψ 0, Ψ 1) ≤ Var(σ)/2`) and the glue.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- The homothety field `W = -2∇f` (for `∇²f = g/2` its flow `Φ_t` has `Φ_t^* g = e^{-2t} g`). -/
def coneRadialHomothetyField {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (y : M) : TangentSpace (𝓡 n) y :=
  -(2 : ℝ) • gradientFun (I := 𝓡 n) g f y

/-! ## Children -/

/-- **Child (HD-1): displacement of a homothety flow line.** On a Riemannian `n`-manifold with
`|∇f|² = f - c`, an integral curve `γ` of `W = -2∇f` on `[0, log 2]` has
`d_g(γ 0, γ (log 2)) ≤ √(f(γ 0) - c)`.
*Source:* behind l.770 (route J457).
*Why true:* `(F ∘ γ)' = dF(W) = -2|∇f|² = -2F ∘ γ`, so `F(γ t) = e^{-2t} F(γ 0)` (linear ODE,
uniqueness on `[0, log 2]`); `|γ'| = 2|∇f| = 2√F(γ t) = 2e^{-t}√F(γ 0)`, so the length of
`γ|[0, log 2]` is `2√F(γ 0)(1 - 1/2) = √F(γ 0)`, and `d_g ≤` length. The Hessian is not used.
*Size:* 120–200 lines (chain rule along `HasMFDerivWithinAt`, linear ODE on `Icc`,
`riemannianEDist_le_pathELength`); compare (D-2a) `Box218RadialIntegralCurveDescentStatement`. -/
def ConeRadialFlowDisplacementStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯) (c : ℝ),
    (∀ y : M,
      g.inner y (gradientFun (I := 𝓡 n) g f y) (gradientFun (I := 𝓡 n) g f y) = f y - c) →
    ∀ γ : ℝ → M,
      IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField g f) (Icc 0 (Real.log 2)) →
      riemannianEDistOf (I := 𝓡 n) g (γ 0) (γ (Real.log 2)) ≤
        ENNReal.ofReal (Real.sqrt (f (γ 0) - c))

/-- **Child (HD-2): the time-`log 2` map is locally `1/2`-Lipschitz.** On a Riemannian
`n`-manifold with `∇²f = g/2`: if `γ` is an integral curve of `W = -2∇f` on `[0, log 2]`, there
is a neighbourhood `U` of `γ 0` such that any two integral curves `γ₁, γ₂` of `W` on
`[0, log 2]` starting in `U` have `d_g(γ₁(log 2), γ₂(log 2)) ≤ d_g(γ₁ 0, γ₂ 0) / 2`.
*Source:* behind l.770 (route J457).
*Why true:* `𝓛_W g = -4∇²f = -2g`, so the local flow has `Φ_t^* g = e^{-2t} g` and
`Φ_{log 2}^* g = g/4`. The flow domain is open and contains `{γ 0} × [0, log 2]`; take
`δ > 0` with the `d_g`-ball `B(γ 0, 3δ)` in the domain of `Φ_{log 2}` and `U = B(γ 0, δ)`. For
`q₁, q₂ ∈ U` a `C¹` path of length `< d_g(q₁, q₂) + η < 2δ + η` stays in `B(γ 0, 3δ)` (small
`η`), and its image under `Φ_{log 2}` has half its length. Integral curves on `[0, log 2]` from a
point are unique (`T2Space`, smooth field, forward Gronwall in charts), so
`γᵢ(log 2) = Φ_{log 2}(γᵢ 0)`. The gradient identity is not used.
*Size:* 200–300 lines (smooth local flow and its domain, `Φ_t^* g = e^{-2t} g` from the Lie
derivative, uniqueness on `Icc`, `d_g`-balls as neighbourhoods); split next. -/
def ConeRadialFlowLocalHalfStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n, M; ℝ⟯),
    (∀ (y : M) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) g f y v w = (1 / 2) * g.inner y v w) →
    ∀ γ : ℝ → M,
      IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField g f) (Icc 0 (Real.log 2)) →
      ∃ U ∈ 𝓝 (γ 0), ∀ γ₁ γ₂ : ℝ → M, γ₁ 0 ∈ U → γ₂ 0 ∈ U →
        IsMIntegralCurveOn (I := 𝓡 n) γ₁ (coneRadialHomothetyField g f)
          (Icc 0 (Real.log 2)) →
        IsMIntegralCurveOn (I := 𝓡 n) γ₂ (coneRadialHomothetyField g f)
          (Icc 0 (Real.log 2)) →
        riemannianEDistOf (I := 𝓡 n) g (γ₁ (Real.log 2)) (γ₂ (Real.log 2)) ≤
          riemannianEDistOf (I := 𝓡 n) g (γ₁ 0) (γ₂ 0) / 2

/-- **Child (HD-3): sweep avoidance.** Let `(X, d)` be a singular space of dimension `n`
(Definition 2.15) with `dim_𝓜 (X ∖ ℛ_X) ≤ d < n - 2`, and `f` smooth on `ℛ_X` with
`∇²f = g_X/2`, `|∇f|² = f - c`. For `a, b ∈ ℛ_X` and `ε > 0` there is `σ : ℝ → ℛ_X` with
`d(a, σ 0), d(b, σ 1) < ε`, metric length `Var_{[0,1]}(ι ∘ σ) ≤ d(σ 0, σ 1) + ε`, and for every
`s ∈ [0, 1]` an integral curve of `W = -2∇f` in `ℛ_X` on `[0, log 2]` from `σ s`.
*Source:* behind l.770 (route J457); bound 2.16(d), l.726, for `X` (l.769).
*Why true (sketch, J457):* clause 3 gives a `C¹` curve in `ℛ_X` from `a` to `b` of `g_X`-length
`≤ d(a, b) + ε/3`, and `Var(ι ∘ σ) ≤ length` (clause 3 again). Perturb it in charts by
`v ∈ B(0, η) ⊂ ℝⁿ`; for fixed `(s, t)`, `v ↦ Φ_t(σ_v(s))` has Jacobian `≳ e^{-nt}`, so the `v`
with `Φ_t(σ_v(s)) ∈ B(𝒮_X, ρ)` have measure `≲ |B(𝒮_X, ρ) ∩ K| ≲ ρ^{n-d'}` (Minkowski bound
and clause 4 on a compact `K`); a sweep that leaves `ℛ_X` comes `ρ`-close to `𝒮_X` at a point of
a `ρ`-grid in `(s, t)` (exit time lower semicontinuous; flow lines have speed `2√F`, bounded on
compacts), so the bad `v` have measure `≲ ρ^{-2} ρ^{n-d'} → 0` when `d' < n - 2`. A flow line
leaving `ℛ_X` before `log 2` has finite length, so (completeness) it converges to a point of
`𝒮_X`. Endpoints and length move by `O(η)`, so `d(σ_v 0, σ_v 1) ≥ d(a, b) - O(η)`.
*Compactness:* the sketch needs a compact `K` containing the exit points of the sweeps from a
compact family of start points. Definition 2.15 (l.690–700) does not assert local compactness;
J464 (ead6dcd613) derives properness generically, (Db-1) `SingularSpaceProperStatement` over
(Db-1a) local compactness from clause 4 and (Db-1b) Hopf–Rinow–Cohn-Vossen. So (HD-3) is
reduced to (HD-3P) under `[ProperSpace X]` (`coneRadialSweepAvoidance_of_proper`).
*Models:* on a metric cone with `F = r²/4`, `Φ_t` is the dilation by `e^{-t}`, which preserves
`ℛ_X`, so every near-shortest curve in `ℛ_X` (clause 3) works with no perturbation; at
`dim 𝒮_X = n - 2` (HD) fails (module docstring of `Box218ConeRadialZeroUniqueSplit`).
*Size:* reduced to (HD-3P) here. -/
def ConeRadialSweepAvoidanceStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] (reg : SingularSpaceData n X) (d : ℝ),
    d < (n : ℝ) - 2 → HasMinkowskiDimLE (range reg.ι)ᶜ d →
    ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
    ∀ (a b : reg.R) (ε : ℝ), 0 < ε → ∃ σ : ℝ → reg.R,
      ContinuousOn σ (Icc 0 1) ∧
      dist (reg.ι a) (reg.ι (σ 0)) < ε ∧ dist (reg.ι b) (reg.ι (σ 1)) < ε ∧
      eVariationOn (reg.ι ∘ σ) (Icc 0 1) ≤
        ENNReal.ofReal (dist (reg.ι (σ 0)) (reg.ι (σ 1)) + ε) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ γ : ℝ → reg.R, γ 0 = σ s ∧
        IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f) (Icc 0 (Real.log 2))

/-- **Child (HD-3P): sweep avoidance on a proper singular space.** (HD-3) with `X` proper.
*Source, why true, size:* as (HD-3); properness supplies the compact `K` (closed balls are
compact, and the sweeps of a compact family of start points are bounded: flow lines of `W` from
`p` have length `≤ √F(p)` by (HD-1)). Split next: (HD-3a) Jacobian / measure bound,
(HD-3b) grid capture of exits, (HD-3c) near-shortest `C¹` curves from clause 3. -/
def ConeRadialSweepAvoidanceProperStatement : Prop :=
  ∀ {n : ℕ} {X : Type} [MetricSpace X] [ProperSpace X] (reg : SingularSpaceData n X) (d : ℝ),
    d < (n : ℝ) - 2 → HasMinkowskiDimLE (range reg.ι)ᶜ d →
    ∀ (f : C^∞⟮𝓡 n, reg.R; ℝ⟯) (c : ℝ),
    (∀ (y : reg.R) (v w : TangentSpace (𝓡 n) y),
      hessFun (I := 𝓡 n) reg.g f y v w = (1 / 2) * reg.g.inner y v w) →
    (∀ y : reg.R, reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) = f y - c) →
    ∀ (a b : reg.R) (ε : ℝ), 0 < ε → ∃ σ : ℝ → reg.R,
      ContinuousOn σ (Icc 0 1) ∧
      dist (reg.ι a) (reg.ι (σ 0)) < ε ∧ dist (reg.ι b) (reg.ι (σ 1)) < ε ∧
      eVariationOn (reg.ι ∘ σ) (Icc 0 1) ≤
        ENNReal.ofReal (dist (reg.ι (σ 0)) (reg.ι (σ 1)) + ε) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ γ : ℝ → reg.R, γ 0 = σ s ∧
        IsMIntegralCurveOn (I := 𝓡 n) γ (coneRadialHomothetyField reg.g f) (Icc 0 (Real.log 2))

/-! ## Proved pieces -/

/-- **Chain lemma.** If `Ψ` is locally (in the parameter `s ∈ [0, 1]`) a `1/2`-contraction of
`σ`, then `d(Ψ 0, Ψ 1) ≤ Var_{[0,1]}(σ) / 2` (Lebesgue number, uniform partition). -/
theorem edist_le_half_eVariationOn_of_locally {Y Z : Type*} [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] (σ : ℝ → Y) (Ψ : ℝ → Z)
    (hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ V ∈ 𝓝[Icc 0 1] s, ∀ s₁ ∈ V, ∀ s₂ ∈ V,
      s₁ ∈ Icc (0 : ℝ) 1 → s₂ ∈ Icc (0 : ℝ) 1 → edist (Ψ s₁) (Ψ s₂) ≤ edist (σ s₁) (σ s₂) / 2) :
    edist (Ψ 0) (Ψ 1) ≤ eVariationOn σ (Icc 0 1) / 2 := by
  choose! V hV hVc using hloc
  have hδ : ∀ s ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ball s δ ∩ Icc 0 1 ⊆ V s := fun s hs =>
    Metric.mem_nhdsWithin_iff.1 (hV s hs)
  choose! δ hδpos hδV using hδ
  obtain ⟨η, hη, hcov⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun i : Icc (0 : ℝ) 1 => ball (i : ℝ) (δ i)) isCompact_Icc (fun _ => isOpen_ball)
    (fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, mem_ball_self (hδpos s hs)⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN0 : N ≠ 0 := by rintro rfl; simp at hNpos
  set u : ℕ → ℝ := fun k => min ((k : ℝ) / N) 1 with hu_def
  have hu : Monotone u := fun i j hij =>
    min_le_min_right _ (div_le_div_of_nonneg_right (by exact_mod_cast hij) hNpos.le)
  have huI : ∀ k, u k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hu0 : u 0 = 0 := by simp [u]
  have huN : u N = 1 := by simp [u, div_self hNpos.ne']
  have hstep : ∀ k, edist (Ψ (u k)) (Ψ (u (k + 1))) ≤ edist (σ (u k)) (σ (u (k + 1))) / 2 := by
    intro k
    obtain ⟨i, hi⟩ := hcov (u k) (huI k)
    have hle : u k ≤ u (k + 1) := hu (Nat.le_succ k)
    have hle2 : u (k + 1) ≤ u k + 1 / N := by
      simp only [u]
      rw [← min_add_add_right]
      refine min_le_min (le_of_eq ?_) (by linarith [one_div_pos.2 hNpos])
      push_cast
      rw [add_div]
    have hk1 : u (k + 1) ∈ ball (u k) η := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      have : 1 / (N : ℝ) < η := (one_div_lt hNpos hη).2 hN
      linarith
    have h1 : u k ∈ V i := hδV i i.2 ⟨hi (mem_ball_self hη), huI k⟩
    have h2 : u (k + 1) ∈ V i := hδV i i.2 ⟨hi hk1, huI (k + 1)⟩
    exact hVc i i.2 _ h1 _ h2 (huI k) (huI (k + 1))
  calc edist (Ψ 0) (Ψ 1) = edist (Ψ (u 0)) (Ψ (u N)) := by rw [hu0, huN]
    _ ≤ ∑ k ∈ Finset.range N, edist (Ψ (u k)) (Ψ (u (k + 1))) :=
        edist_le_range_sum_edist (fun k => Ψ (u k)) N
    _ ≤ ∑ k ∈ Finset.range N, edist (σ (u k)) (σ (u (k + 1))) / 2 :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = (∑ k ∈ Finset.range N, edist (σ (u (k + 1))) (σ (u k))) / 2 := by
        rw [ENNReal.sum_div]
        simp_rw [edist_comm]
    _ ≤ eVariationOn σ (Icc 0 1) / 2 := by
        gcongr
        exact eVariationOn.sum_le hu huI

/-! ## Glue -/

/-- **(HD) `ConeRadialHalfDilationStatement`** over (HD-1), (HD-2), (HD-3). With `σ` from (HD-3)
and `γ_s` the flow line from `σ s`: `a' = σ 0`, `b' = σ 1`, `a'' = γ_0(log 2)`,
`b'' = γ_1(log 2)`; (HD-1) bounds the displacements, (HD-2) and the chain lemma give
`d(a'', b'') ≤ Var(ι ∘ σ)/2 ≤ (d(a', b') + ε)/2` (clause 3: `d = d_g` on `ℛ_X`). -/
theorem coneRadialHalfDilation_of_children (hHD1 : ConeRadialFlowDisplacementStatement)
    (hHD2 : ConeRadialFlowLocalHalfStatement) (hHD3 : ConeRadialSweepAvoidanceStatement) :
    ConeRadialHalfDilationStatement := by
  intro n X _ reg d hd hmink f c hhess hgrad a b ε hε
  obtain ⟨σ, hσ, ha, hb, hvar, hflow⟩ := hHD3 reg d hd hmink f c hhess hgrad a b ε hε
  have : Nonempty reg.R := ⟨a⟩
  choose! γ hγ0 hγ using hflow
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdisp : ∀ s ∈ Icc (0 : ℝ) 1,
      dist (reg.ι (σ s)) (reg.ι (γ s (Real.log 2))) ≤ Real.sqrt (f (σ s) - c) := by
    intro s hs
    have h := hHD1 reg.R reg.g f c hgrad (γ s) (hγ s hs)
    rw [hγ0 s hs, ← reg.singular.edist_eq, edist_dist,
      ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at h
    exact h
  have hchain : edist (reg.ι (γ 0 (Real.log 2))) (reg.ι (γ 1 (Real.log 2))) ≤
      eVariationOn (reg.ι ∘ σ) (Icc 0 1) / 2 := by
    refine edist_le_half_eVariationOn_of_locally (reg.ι ∘ σ)
      (fun s => reg.ι (γ s (Real.log 2))) fun s hs => ?_
    obtain ⟨U, hU, hUc⟩ := hHD2 reg.R reg.g f hhess (γ s) (hγ s hs)
    rw [hγ0 s hs] at hU
    refine ⟨σ ⁻¹' U, hσ.continuousWithinAt hs hU, fun s₁ hs₁ s₂ hs₂ hs₁I hs₂I => ?_⟩
    have h := hUc (γ s₁) (γ s₂) (by rw [hγ0 s₁ hs₁I]; exact hs₁)
      (by rw [hγ0 s₂ hs₂I]; exact hs₂) (hγ s₁ hs₁I) (hγ s₂ hs₂I)
    rw [hγ0 s₁ hs₁I, hγ0 s₂ hs₂I, ← reg.singular.edist_eq, ← reg.singular.edist_eq] at h
    exact h
  refine ⟨σ 0, σ 1, γ 0 (Real.log 2), γ 1 (Real.log 2), ha, hb, hdisp 0 h0, hdisp 1 h1, ?_⟩
  have hfin : edist (reg.ι (γ 0 (Real.log 2))) (reg.ι (γ 1 (Real.log 2))) ≤
      ENNReal.ofReal ((dist (reg.ι (σ 0)) (reg.ι (σ 1)) + ε) / 2) := by
    calc _ ≤ eVariationOn (reg.ι ∘ σ) (Icc 0 1) / 2 := hchain
      _ ≤ ENNReal.ofReal (dist (reg.ι (σ 0)) (reg.ι (σ 1)) + ε) / 2 := by gcongr
      _ = ENNReal.ofReal ((dist (reg.ι (σ 0)) (reg.ι (σ 1)) + ε) / 2) := by
          rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  exact hfin

/-- **(C5-4′) `Box218ConeRadialZeroUniqueStatement'`** over (HD-1), (HD-2), (HD-3). -/
theorem box218ConeRadialZeroUnique'_of_halfDilationChildren
    (hHD1 : ConeRadialFlowDisplacementStatement) (hHD2 : ConeRadialFlowLocalHalfStatement)
    (hHD3 : ConeRadialSweepAvoidanceStatement) : Box218ConeRadialZeroUniqueStatement' :=
  box218ConeRadialZeroUnique'_of_halfDilation (coneRadialHalfDilation_of_children hHD1 hHD2 hHD3)

/-- **(HD-3)** from properness (Db-1) and (HD-3P). -/
theorem coneRadialSweepAvoidance_of_proper (hproper : SingularSpaceProperStatement)
    (hP : ConeRadialSweepAvoidanceProperStatement) : ConeRadialSweepAvoidanceStatement := by
  intro n X _ reg
  have : ProperSpace X := hproper reg
  exact hP reg

/-- **(HD) `ConeRadialHalfDilationStatement`** over (HD-1), (HD-2), (HD-3P) and J464's (Db-1). -/
theorem coneRadialHalfDilation_of_properChildren (hHD1 : ConeRadialFlowDisplacementStatement)
    (hHD2 : ConeRadialFlowLocalHalfStatement) (hproper : SingularSpaceProperStatement)
    (hP : ConeRadialSweepAvoidanceProperStatement) : ConeRadialHalfDilationStatement :=
  coneRadialHalfDilation_of_children hHD1 hHD2 (coneRadialSweepAvoidance_of_proper hproper hP)

end RicciFlow.Bamler.Structure
