/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceTdrrmInputs
import RicciFlow.Bamler.Structure.CodimTwoSliceConeLimitAtAgeProof
import RicciFlow.Analysis.Heat.SmoothKernelLipschitzLocal

/-! # The Claim `eq_tdrrm_q_bound` on `ℛ_{-a}`, closed over two named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
the Claim `eq_tdrrm_q_bound` (lines 5803–5836), with `k = n - 1`, `Δ = 1`.

`CodimTwoTdrrmQBoundStatementGen E n` is closed here (`codimTwoTdrrmQBoundGen_of_children`)
over the two real steps of the source's proof:

* `CodimTwoTdrrmRowRadiusStatementGen E n` (**the curvature bound**, lines 5806–5830): under
  the working assumption at `Δ = 1`, there is `c₀ > 0` such that at every `z ∈ ℛ_{-a}` with
  `q∞(z) > 0` the row curvature radii at the chart points are eventually `≥ c₀ √q∞(z)`;
* `CodimTwoTdrrmBallCompactStatementGen E n` (**the relative compactness**, `Lem_tdrrm` (g)
  and Paper II, Theorem 9.31): a `g`-ball of `ℛ_{-a}` on whose points the row curvature
  radii at the chart points are eventually `≥ ρ > 0`, one `ρ` for the whole ball, is
  relatively compact in `ℛ_{-a}`.

Proved here: the limit energy identity `|∇q∞|² = 4q∞` for the given limit `q∞`
(`codimTwoTdrrm_energy_identity`, from the proved almost-cone slice pieces), the `1`-Lipschitz
bound of `√q∞` for the Riemannian distance (`ofReal_sqrt_le_add_riemannianEDistOf`), and the
assembly with `c = 1/2`: on the ball of radius `√q∞(z)/2`, `√q∞ ≥ √q∞(z)/2`, so the curvature
bound gives the common floor `ρ = c₀ √q∞(z) / 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (the curvature bound of the Claim `eq_tdrrm_q_bound`, lines 5806–5830).** In the
situation of `CodimTwoTdrrmQBoundConclusionGen` and under `Aspt_working_ass` at `Δ = 1`,
there is `c₀ > 0` such that for every `z ∈ ℛ_{-a}` with `q∞(z) > 0`, eventually
`r_Rm(ψ_{χ i}(z), Tᵢ - a) ≥ c₀ √q∞(z)` on the rows `φ (σ (χ i))`.

Why true (the source's proof). The chart points `x'ᵢ = ψᵢ(z)` converge to `z` within `C`;
`Lem_nu_Pstar_bound` puts them in `P*(xᵢ, Tᵢ; r)` for one `r`, and almost selfsimilarity gives
`𝒩_{xᵢ}(r²) ≥ -Y - 1`. The splitting, staticity and selfsimilarity at scale `1` with
tolerances tending to zero hold at the fixed scale `r` with tolerances tending to zero. For
`λ r < √q∞(z)`, the smooth convergence `qᵢ ∘ ψᵢ → q∞` and the `H_n`-concentration of
`ν_{x'ᵢ}` give the radial mass bound `eq_intint_bigger_la2` for small `τ'`, so
`Prop_extending_splitting_maps_almost_radial` makes `(x'ᵢ, Tᵢ - a)` strongly
`(n, βλr, ε)`-split; staticity propagates to `(x'ᵢ, Tᵢ - a)` at that scale (the scale-normalized
form, from `R → 0` on `ℛ` and the pole staticity), and `Aspt_working_ass` at `Δ = 1`,
alternative (ii) (`n + 1 - 1 = n`), gives `r_Rm(x'ᵢ) ≥ ε' β λ r`. The constant
`c₀ = ε'(Y + 1) β̄(Y + 1, ε') / 2` depends only on `Y`. -/
def CodimTwoTdrrmRowRadiusStatementGen (n : ℕ) : Prop :=
  WorkingAssumptionStatement.{u} E 1 →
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z, 0 < q z → ∀ᶠ i in atTop,
          ENNReal.ofReal (c₀ * Real.sqrt (q z)) ≤
            curvatureRadius (X (φ (σ (χ i)))).S (L.chart (χ i) z)
              ((X (φ (σ (χ i)))).T + -a)

variable (E) in
/-- **Child (relative compactness of balls with a curvature floor; `Lem_tdrrm` (g), Paper II,
Theorem 9.31).** In the situation of `CodimTwoTdrrmQBoundConclusionGen`, if for some `ρ > 0`
every point `w` of the `g`-ball `B(z, r)` of `ℛ_{-a}` has eventually `r_Rm ≥ ρ` at the chart
points `ψ_{χ i}(w)`, then `B(z, r)` has compact closure in `ℛ_{-a}`.

Why true. On the ball, `√q∞` and the `y∞_j` are `1`-Lipschitz (`|∇q∞|² = 4q∞`,
`|∇y∞_j| = 1`), so `f∞ = W∞ + (q∞ + |y∞|²)/(4a)` is bounded there and the row potentials at
the chart points are eventually bounded by one `G`. Row points with `r_Rm ≥ ρ` and
`f ≤ G` at time `Tᵢ - a` subconverge within `C` to points of one compact
`K ⊆ ℛ_{-a}` (`CodimTwoBadRowRegularScaleCompactnessStatement`: bounded `H_n`-distance to the
centres, the curvature floor and noncollapsing make the limit a point of smooth convergence,
hence regular, of dimension `n`). The chart points of `w` converge within `C` to `w` (the point
identification), and limits within `C` at regular points are unique, so `w ∈ K`. Hence
`B(z, r) ⊆ K`, and its closure is compact. (Only `ℛ* ⊆ ℛ` is used, not `ℛ ⊆ ℛ*`.) -/
def CodimTwoTdrrmBallCompactStatementGen (n : ℕ) : Prop :=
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∀ (z : MetricFlow.SliceManifold R.flow (-a) n) (r ρ : ℝ), 0 < ρ →
          (∀ w, riemannianEDistOf (I := 𝓡 n) (MetricFlow.SliceManifold.metric R.flow (-a) n)
              z w < ENNReal.ofReal r → ∀ᶠ i in atTop,
            ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (σ (χ i)))).S (L.chart (χ i) w)
              ((X (φ (σ (χ i)))).T + -a)) →
          IsCompact (closure {w | riemannianEDistOf (I := 𝓡 n)
            (MetricFlow.SliceManifold.metric R.flow (-a) n) z w < ENNReal.ofReal r})

/-! ## The square root of a radial function is `1`-Lipschitz -/

/-- The metric is nonnegative on the diagonal. -/
theorem tdrrm_inner_self_nonneg {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (x : N) (v : TangentSpace (𝓡 d) x) :
    0 ≤ g.inner x v v := by
  rcases eq_or_ne v 0 with hv | hv
  · simp [hv]
  · exact (g.pos x v hv).le

/-- **`√q` is `1`-Lipschitz when `|∇q|² = 4q`**, for the Riemannian length distance (no
connectedness or completeness is needed; distances between components are `∞`). -/
theorem ofReal_sqrt_le_add_riemannianEDistOf {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) {q : N → ℝ} (hq : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ q)
    (hE : ∀ z, g.inner z (gradientFun g q z) (gradientFun g q z) = 4 * q z) (z w : N) :
    ENNReal.ofReal (Real.sqrt (q z)) ≤
      ENNReal.ofReal (Real.sqrt (q w)) + riemannianEDistOf (I := 𝓡 d) g z w := by
  have hq0 : ∀ x, 0 ≤ q x := fun x => by
    have := tdrrm_inner_self_nonneg g x (gradientFun g q x)
    rw [hE x] at this
    linarith
  set D := riemannianEDistOf (I := 𝓡 d) g z w
  rcases eq_or_ne D ⊤ with htop | htop
  · rw [htop, add_top]
    exact le_top
  -- the smoothed square roots `√(q + ε)` are `1`-Lipschitz along paths
  have key : ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, D < ENNReal.ofReal r →
      Real.sqrt (q z) ≤ Real.sqrt (q w) + Real.sqrt ε + r := by
    intro ε hε r hr
    have hpos : ∀ x, 0 < q x + ε := fun x => by linarith [hq0 x]
    have hqε : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => q x + ε) := hq.add contMDiff_const
    have hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) 1 (fun x => Real.sqrt (q x + ε)) := fun x =>
      ((Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (hqε x)).of_le (by simp)
    have hgrad : RicciFlow.Analysis.Heat.SmoothKernel.GradientBound g
        (fun x => Real.sqrt (q x + ε)) ((1 : NNReal) : ℝ) := by
      intro x v
      have hcomp := (Real.hasDerivAt_sqrt (hpos x).ne').comp (q x)
        ((hasDerivAt_id (q x)).add_const ε)
      have hφ : HasDerivAt (fun t => Real.sqrt (t + ε)) (1 / (2 * Real.sqrt (q x + ε)))
          (q x) := by
        simpa [Function.comp_def] using hcomp
      have hs : 0 < Real.sqrt (q x + ε) := Real.sqrt_pos.mpr (hpos x)
      rw [← inner_gradientFun g,
        gradientFun_comp g hφ.differentiableAt (hq.mdifferentiable (by simp) x), hφ.deriv,
        (g.inner x).map_smul]
      change |1 / (2 * Real.sqrt (q x + ε)) * g.inner x (gradientFun g q x) v| ≤ _
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt (q x + ε)))]
      have hCS := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (I := 𝓡 d) g x
        (gradientFun g q x) v
      rw [hE x, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
        at hCS
      have hle : Real.sqrt (q x) ≤ Real.sqrt (q x + ε) := Real.sqrt_le_sqrt (by linarith)
      have hS := Real.sqrt_nonneg (g.inner x v v)
      calc 1 / (2 * Real.sqrt (q x + ε)) * |g.inner x (gradientFun g q x) v|
          ≤ 1 / (2 * Real.sqrt (q x + ε)) * (2 * Real.sqrt (q x) * Real.sqrt (g.inner x v v)) :=
            mul_le_mul_of_nonneg_left hCS (by positivity)
        _ = Real.sqrt (q x) * Real.sqrt (g.inner x v v) / Real.sqrt (q x + ε) := by
            field_simp
        _ ≤ ((1 : NNReal) : ℝ) * Real.sqrt (g.inner x v v) := by
            rw [div_le_iff₀ hs, NNReal.coe_one, one_mul]
            nlinarith
    have h := (RicciFlow.Analysis.Heat.SmoothKernel.edist_le_riemannianEDistOf_of_gradientBound_one
      g hf hgrad z w).trans_lt hr
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff'] at h
    have hd := h.1
    rw [Real.dist_eq] at hd
    have h1 : Real.sqrt (q z) ≤ Real.sqrt (q z + ε) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (q w + ε) ≤ Real.sqrt (q w) + Real.sqrt ε := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (hq0 w), Real.sq_sqrt hε.le, Real.sqrt_nonneg (q w),
        Real.sqrt_nonneg ε]
    have h3 := le_abs_self (Real.sqrt (q z + ε) - Real.sqrt (q w + ε))
    linarith
  have hreal : Real.sqrt (q z) ≤ Real.sqrt (q w) + D.toReal := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hr : D < ENNReal.ofReal (D.toReal + η / 2) := by
      calc D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal htop).symm
        _ < ENNReal.ofReal (D.toReal + η / 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    have h := key ((η / 2) ^ 2) (by positivity) _ hr
    rw [Real.sqrt_sq (by positivity)] at h
    linarith
  calc ENNReal.ofReal (Real.sqrt (q z)) ≤ ENNReal.ofReal (Real.sqrt (q w) + D.toReal) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (Real.sqrt (q w)) + D := by
        rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal htop]

/-! ## The limit energy identity -/

/-- **The energy identity `|∇q∞|² = 4q∞` for a limit of the radial functions** along the
regular slice, from the proved chart convergence and single-time smallness of the energy
defect. -/
theorem codimTwoTdrrm_energy_identity [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {δ : ℕ → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i))
    (hstat : ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (hself : ∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2)
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    {g : SmoothRiemannianMetric (𝓡 n) N}
    (L : SliceConvergence (fun i => (X i).toLimitRow) φ (-a) g) {χ : ℕ → ℕ}
    (hχ : StrictMono χ) {q : N → ℝ}
    (hq : L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q)
    (z : N) : g.inner z (gradientFun g q z) (gradientFun g q z) = 4 * q z := by
  have hT : AlmostConeSliceDefectTransferStatement.{u} E (codimTwoSplitDim n) :=
    almostConeSliceDefectTransfer_of_equicontinuity _
      (almostConeSliceDefectSliceEquicontinuity _)
  have hEc : AlmostConeSliceEnergyDefectChartStatement.{u} E (codimTwoSplitDim n) :=
    almostConeSliceEnergyDefectChart _
  have hEs := almostConeSliceEnergyDefectSmall_of_transfer _ hT
  have ht : -a < 0 := by linarith [ha.1]
  have h0 : sliceRadialEnergyDefect g q z = 0 :=
    sliceDefect_eq_zero_of_chart_small (D := sliceRadialEnergyDefect g q z) ht hdim.symm L hχ
      (fun i => (X (φ i)).toLimitRow.radialEnergyDefect (y (φ i))
        ((X (φ i)).toLimitRow.T + -a))
      (abs_nonneg _) z
      (hEc Y (fun i => (X i).toLimitRow) y hlim hsplit φ hφ (-a) ht n N g hdim.symm L
        χ hχ q hq z)
      (hEs Y (fun i => (X i).toLimitRow) y δ hlim hδ hsplit hstat hself φ hφ (-a) ht n N g
        hdim.symm L)
  rwa [sliceRadialEnergyDefect, abs_eq_zero, sub_eq_zero] at h0

/-! ## The assembly -/

/-- **The Claim `eq_tdrrm_q_bound` over the curvature bound and the relative compactness.** -/
theorem codimTwoTdrrmQBoundGen_of_children {n : ℕ}
    (hA : CodimTwoTdrrmRowRadiusStatementGen.{u} E n)
    (hB : CodimTwoTdrrmBallCompactStatementGen.{u} E n) :
    CodimTwoTdrrmQBoundStatementGen.{u} E n := by
  intro _hTd hWA _hAR _ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha σ hσ L hpt χ hχ
    yinf q hy hq
  have hσc := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
  obtain ⟨c₀, hc₀, hrad⟩ := hA hWA hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq
  have hE := codimTwoTdrrm_energy_identity hdim htol hδ hsplit hst hss (hRC.1.comp hσ) ha L hχ hq
  have hlip := ofReal_sqrt_le_add_riemannianEDistOf
    (MetricFlow.SliceManifold.metric R.flow (-a) n) hq.1 hE
  refine ⟨1 / 2, by norm_num, fun z hz => ?_⟩
  set s := Real.sqrt (q z)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hz
  refine hB hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    z (1 / 2 * s) (c₀ * s / 2) (by positivity) fun w hw => ?_
  -- on the ball, `√q w > s / 2`
  have hw' : s / 2 < Real.sqrt (q w) := by
    have h1 := hlip z w
    have h2 : ENNReal.ofReal s < ENNReal.ofReal (Real.sqrt (q w)) + ENNReal.ofReal (1 / 2 * s) :=
      h1.trans_lt (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hw)
    rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0.le] at h2
    linarith
  have hqw : 0 < q w := Real.sqrt_pos.mp (lt_trans (by positivity) hw')
  filter_upwards [hrad w hqw] with i hi
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hi
  nlinarith

end RicciFlow.Bamler.Structure
