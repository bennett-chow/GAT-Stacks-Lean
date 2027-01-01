/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSliceConeLimitAtAgeProof

/-! # The regular slice cone data at one age over the Claim and gradient-flow completeness

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(the Claim `eq_tdrrm_q_bound`, lines 5803–5836, and line 5838), with `k = n - 1`, `Δ = 1`;
Paper II, Theorems 9.31 and 9.58.

The child `CodimTwoRegularSliceConeDataAtAgeStatementGen E n` of
`CodimTwoSliceConeLimitAtAgeProof.lean` is closed here (`codimTwoRegularSliceConeDataAtAge_of_
children`) over two named children:

* `CodimTwoRegularSliceTdrrmAtAgeStatementGen E n` (analytic): the regular slice `ℛ_{-a}`
  along a further subsequence, nonempty, with the capture clause, and, for any limits
  `y∞`, `q∞`, the Claim `eq_tdrrm_q_bound` in the form "the `g`-ball of radius `c √q∞(z)`
  about each `z ∈ {q∞ > 0}` is relatively compact", and the finite Gaussian volume;
* `GradientFlowCompleteOfBallBoundStatement n` (pure Riemannian geometry, an ODE escape
  argument): under `eq_y_infty_identities`, `eq_q_infty_idenitities` and that ball bound,
  the integral curves of `∇q∞` and of each `∇y∞_j` through `{q∞ > 0}` are complete.

Proved here: the uniqueness of chart-wise limits (`SliceConvergence.FunctionLimit.eq`,
`SliceConvergence.CoordinateLimit.eq`), so that any limits `y∞`, `q∞` along any subsequence
satisfy the identities of Theorem 15.50 and of the almost-cone theorem (proved:
`limitFromStrongSplitting`, `codimTwoAlmostConeSliceAlong`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Uniqueness of chart-wise limits -/

section Unique

variable {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type u}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  {g : SmoothRiemannianMetric (𝓡 d) N}

/-- A function limit along `ψ` is a function limit along `ψ ∘ ψ'`. -/
theorem SliceConvergence.FunctionLimit.comp {L : SliceConvergence X φ t g}
    {Q : ∀ i, (X i).M → ℝ} {ψ : ℕ → ℕ} {q : N → ℝ} (h : L.FunctionLimit Q ψ q)
    {ψ' : ℕ → ℕ} (hψ' : StrictMono ψ') : L.FunctionLimit Q (ψ ∘ ψ') q :=
  ⟨h.1, fun c hc => (h.2 c hc).comp_subseq hψ'⟩

/-- Function limits along one sequence are unique. -/
theorem SliceConvergence.FunctionLimit.eq {L : SliceConvergence X φ t g}
    {Q : ∀ i, (X i).M → ℝ} {ψ : ℕ → ℕ} {q q' : N → ℝ} (h : L.FunctionLimit Q ψ q)
    (h' : L.FunctionLimit Q ψ q') : q = q' := by
  funext z
  by_contra hne
  have hpos : 0 < |q z - q' z| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨i, hi, hi'⟩ := ((h.eventually_abs_sub_le isCompact_singleton (by positivity :
    (0 : ℝ) < |q z - q' z| / 3)).and (h'.eventually_abs_sub_le isCompact_singleton
    (by positivity : (0 : ℝ) < |q z - q' z| / 3))).exists
  have h1 := hi z rfl
  have h2 := hi' z rfl
  have h3 : |q z - q' z| ≤ |Q (φ (ψ i)) (L.chart (ψ i) z) - q z| +
      |Q (φ (ψ i)) (L.chart (ψ i) z) - q' z| := by
    rw [abs_sub_comm (Q _ _) (q z)]
    exact abs_sub_le _ _ _
  linarith

/-- Coordinate limits along one sequence are unique. -/
theorem SliceConvergence.CoordinateLimit.eq {L : SliceConvergence X φ t g} {k : ℕ}
    {y : ∀ i, Fin k → ℝ → (X i).M → ℝ} {ψ : ℕ → ℕ} {yinf yinf' : Fin k → N → ℝ}
    (h : L.CoordinateLimit y ψ yinf) (h' : L.CoordinateLimit y ψ yinf') : yinf = yinf' := by
  funext j
  have hf : L.FunctionLimit (fun i => y i j ((X i).T + t)) ψ (yinf j) := ⟨h.1 j, h.2 j⟩
  have hf' : L.FunctionLimit (fun i => y i j ((X i).T + t)) ψ (yinf' j) := ⟨h'.1 j, h'.2 j⟩
  exact hf.eq hf'

end Unique

/-! ## The children -/

variable (E) in
/-- **Child (the regular slice with the Claim `eq_tdrrm_q_bound`; Paper II, Theorems 9.31
and 9.58; lines 5803–5836).** Under the hypotheses of
`CodimTwoRegularSliceConeDataAtAgeStatementGen`, along any subsequence `s` and at any age
`a ∈ (1, 2)`, after a further subsequence `ψ` there is a slice convergence `L` at time `-a`
onto a nonempty Hausdorff σ-compact `n`-manifold `(N, g)` with the capture clause, such that
for any `C^∞` limits `y∞`, `q∞` of the coordinates and of the radial functions along a
further subsequence:

* (the Claim) there is `c > 0` such that for every `z` with `q∞(z) > 0` the `g`-ball
  `{w | d_g(z, w) < c √q∞(z)}` has compact closure in `N`;
* (finite volume) `∫ e^{-(q∞ + |y∞|²)/(4a)} dg < ∞`.

Why true. Take `N = ℛ_{-a}` with `g = g∞_{-a}` (Paper II, Theorems 9.31, 9.58); nonemptiness
and capture as in `CodimTwoRegularSliceConeDataAtAgeStatementGen`. The Claim
`eq_tdrrm_q_bound` (Assumption `Aspt_working_ass` holds for `Δ = 1`) gives
`r̃_Rm ≥ c(Y) √q∞` on `ℛ_{-a}`, i.e. the balls of that radius are relatively compact in
`ℛ_{-a}`; any limits `y∞`, `q∞` agree with those of Theorem 15.50 and of the almost-cone
theorem along a common further subsequence, so the Claim applies to them. Volume:
`q∞ + |y∞|² = 4a(f∞ - W∞)`, so the integral is `e^{W∞} (4πa)^{n/2} ν^∞_{-a}(ℛ_{-a})`, finite
by Fatou from the chart images of compacta. -/
def CodimTwoRegularSliceTdrrmAtAgeStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ a ∈ Ioo (1 : ℝ) 2,
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ (N : Type u) (_ : TopologicalSpace N)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N)
          (_ : T2Space N) (_ : SigmaCompactSpace N) (g : SmoothRiemannianMetric (𝓡 n) N)
          (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (s (ψ i))) (-a) g),
          Nonempty N ∧
          (∀ ρ : ℝ, 0 < ρ → ∃ K : Set N, IsCompact K ∧ ∀ᶠ i in atTop,
            {x | ENNReal.ofReal ρ ≤
                curvatureRadius (X (φ (s (ψ i)))).S x ((X (φ (s (ψ i)))).T - a) ∧
              (X (φ (s (ψ i)))).potential ((X (φ (s (ψ i)))).T - a) x ≤ ρ⁻¹} ⊆
              L.chart i '' K) ∧
          ∀ χ : ℕ → ℕ, StrictMono χ →
          ∀ (yinf : Fin (codimTwoSplitDim n) → N → ℝ) (q : N → ℝ),
            L.CoordinateLimit y χ yinf →
            L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
            (∃ c : ℝ, 0 < c ∧ ∀ z, 0 < q z →
              IsCompact (closure {w | riemannianEDistOf (I := 𝓡 n) g z w <
                ENNReal.ofReal (c * Real.sqrt (q z))})) ∧
            (∫⁻ z, ENNReal.ofReal (Real.exp (-((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2))))
              ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g) ≠ ⊤

/-- **Child (completeness of the gradient flows from the ball bound; line 5838; pure
Riemannian geometry).** Let `(N, g)` be a Hausdorff σ-compact `n`-manifold with smooth
`y∞ : N → ℝ^{n-1}` and `q∞ : N → ℝ` such that the `∇y∞_j` are orthonormal, `∇²y∞_j = 0`,
`|∇q∞|² = 4q∞` and `∇²q∞ = 2g - 2 Σ dy∞_j ⊗ dy∞_j`, and suppose there is `c > 0` such that
the `g`-ball of radius `c √q∞(z)` about every `z ∈ {q∞ > 0}` has compact closure. Then the
integral curves of `∇q∞` and of each `∇y∞_j` through every point of `{q∞ > 0}` are defined
on all of `ℝ`.

Why true. `⟨∇q∞, ∇y∞_j⟩` is locally constant (its derivative is
`∇²q∞(∇y∞_j, ·) + ∇²y∞_j(∇q∞, ·) = 0` by the identities and orthonormality), and the
derivative of `|∇q∞|² = 4q∞` along `∇y∞_j` is `2∇²q∞(∇q∞, ∇y∞_j) = 0`, so
`⟨∇q∞, ∇y∞_j⟩ = 0`: `q∞` is constant along the unit field `∇y∞_j`. Along `∇q∞`,
`(q∞ ∘ γ)' = |∇q∞|² = 4 q∞ ∘ γ`, so `q∞(γ(t)) = q₀ e^{4t}` and the speed is `2√q₀ e^{2t}`.
In both cases the ratio of the speed to the radius `c √q∞` of the relatively compact ball
is bounded, so for a uniform `τ > 0` the curve from any `z ∈ {q∞ > 0}` stays for time
`|t| ≤ τ` in a compact set; by the escape lemma it exists on `[-τ, τ]`, it stays in
`{q∞ > 0}`, and gluing gives a curve defined on `ℝ`. -/
def GradientFlowCompleteOfBallBoundStatement (n : ℕ) : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N] (g : SmoothRiemannianMetric (𝓡 n) N)
    (yinf : Fin (codimTwoSplitDim n) → N → ℝ) (q : N → ℝ),
    (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (yinf j)) → ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q →
    (∀ j j' z, g.inner z (gradientFun g (yinf j) z) (gradientFun g (yinf j') z) =
      if j = j' then 1 else 0) →
    (∀ j z, hessTensorAt g (yinf j) z = 0) →
    (∀ z, g.inner z (gradientFun g q z) (gradientFun g q z) = 4 * q z) →
    (∀ z (v w : TangentSpace (𝓡 n) z), hessTensorAt g q z (vec2 v w) =
      2 * g.inner z v w - 2 * ∑ j, g.inner z (gradientFun g (yinf j) z) v *
        g.inner z (gradientFun g (yinf j) z) w) →
    (∃ c : ℝ, 0 < c ∧ ∀ z, 0 < q z →
      IsCompact (closure {w | riemannianEDistOf (I := 𝓡 n) g z w <
        ENNReal.ofReal (c * Real.sqrt (q z))})) →
    ∀ z, 0 < q z →
      (∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g q)) ∧
      ∀ j, ∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g (yinf j))

/-! ## The glue -/

/-- **The regular slice cone data at one age over the Claim and gradient-flow
completeness.** -/
theorem codimTwoRegularSliceConeDataAtAge_of_children {n : ℕ}
    (hA : CodimTwoRegularSliceTdrrmAtAgeStatementGen.{u} E n)
    (hB : GradientFlowCompleteOfBallBoundStatement.{u} n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  obtain ⟨ψ₁, hψ₁, N, _, _, _, _, _, g, L, hNe, hcap, hdata⟩ :=
    hA hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs a ha
  refine ⟨ψ₁, hψ₁, N, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, g, L, hNe, hcap, fun χ hχ yinf q hy hq => ?_⟩
  obtain ⟨hball, hvol⟩ := hdata χ hχ yinf q hy hq
  refine ⟨?_, hvol⟩
  by_cases hn : n ≤ 1
  · exact ((X 0).not_finrank_le_one hE hn).elim
  have h2 : 2 ≤ n := by omega
  have hφ' : StrictMono fun i => φ (s (ψ₁ i)) := (hRC.1.comp hs).comp hψ₁
  have ht : -a < 0 := by linarith [ha.1]
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  -- the identities of Theorem 15.50 for `y∞`
  obtain ⟨ψ₂, hψ₂, y₂, hy₂, hgram, hhess, -⟩ :=
    limitFromStrongSplitting (k := codimTwoSplitDim n) (by rw [hE]; exact h2) Y
      (fun i => (X i).toLimitRow) y htol hsplit _ (hφ'.comp hχ) (-a) ht n N g hE.symm
      (L.subseq hχ)
  have hy₂' : L.CoordinateLimit y (χ ∘ ψ₂) y₂ := hy₂
  have hyeq : yinf = y₂ := (hy.comp hψ₂).eq hy₂'
  subst hyeq
  -- the identities of the almost-cone theorem for `q∞`
  obtain ⟨ψ₃, hψ₃, q₃, hq₃, henergy, hqhess⟩ :=
    codimTwoAlmostConeSliceAlong hE htol hδ hsplit hst hss hφ' ha L hχ hy
  have hqeq : q = q₃ := (hq.comp hψ₃).eq hq₃
  subst hqeq
  exact hB N g yinf q hy.1 hq.1 hgram hhess henergy hqhess hball

end RicciFlow.Bamler.Structure
