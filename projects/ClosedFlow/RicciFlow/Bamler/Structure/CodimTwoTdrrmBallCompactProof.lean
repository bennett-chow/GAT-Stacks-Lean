/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmQBoundProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergence
import RicciFlow.Bamler.Structure.CodimTwoConeFamily
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingGramProof
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal

/-! # Relative compactness of balls with a curvature floor in `ℛ_{-a}`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(lines 5803–5836): the step "the parabolic neighbourhood of radius `c λ r` is relatively compact
in `ℛ`" (`Lem_tdrrm` (g)), read on the slice `ℛ_{-a}`.

The child `CodimTwoTdrrmBallCompactStatementGen E n` of `CodimTwoTdrrmQBoundProof.lean` is
closed here (`codimTwoTdrrmBallCompact_of_children`) over

* `CodimTwoBadRowRegularScaleCompactnessStatement E n` (the frozen compactness child of
  `CodimTwoBadRowSliceConvergence.lean`: row points with `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` subconverge
  within `C` into one compact subset of `ℛ_{-a}`), and
* `CodimTwoBadRowSliceLimitUniqueStatementGen E n` (new): limits within `C` at points of
  `ℛ_{-a}` are unique.

Proved here: convergence within `C` passes to subsequences
(`LimitRowPointsConvergeWithin.comp`), `y∞_j` and `√q∞` are `1`-Lipschitz, the row potentials
at chart points of a ball are eventually bounded by one constant, and the assembly.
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

/-! ## The uniqueness child -/

variable (E) in
/-- **Child (uniqueness of limits within `C` at regular points; Paper II, Theorem 9.31 and the
regular charts of Definition 9.11).** For a bad-row slab limit and an age `a ∈ (1, 2)`, if row
points `x_k` of a subsequence `κ` at time `T - a` converge within `C` to `z ∈ ℛ_{-a}` and to
`z' ∈ ℛ_{-a}`, then `z = z'`.

Why true. Both limits have the same conjugate heat kernels `ν_{z; s} = ν_{z'; s}` at the times
`s < -a` (they are limits in the same metric spaces of the correspondence of the same
`ν_{x_k; s}`). At a regular point the flow is smooth on a regular-chart neighbourhood, so
`ν_{z; s}` concentrates on the trajectory point `z(s)` as `s ↗ -a`, and likewise at `z'`; if
`z ≠ z'`, disjoint chart neighbourhoods keep `z(s)`, `z'(s)` a fixed `d_s`-distance apart for
`s` near `-a`, contradicting the equality of the kernels. -/
def CodimTwoBadRowSliceLimitUniqueStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (x : ∀ k, (X (φ (κ k))).M)
        (z z' : MetricFlow.SliceManifold R.flow (-a) n),
        LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C κ (fun _ => -a) x
          (sliceManifoldInclusion R.flow (-a) n z) →
        LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C κ (fun _ => -a) x
          (sliceManifoldInclusion R.flow (-a) n z') →
        z = z'

/-! ## Subsequences -/

/-- **Convergence within a limit-row correspondence passes to subsequences.** -/
theorem LimitRowPointsConvergeWithin.comp [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {x : ∀ n, (Z (φ (σ n))).M} {p : R.flow.SpaceTime}
    (h : LimitRowPointsConvergeWithin C σ s x p) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    LimitRowPointsConvergeWithin C (σ ∘ κ) (s ∘ κ) (fun k => x (κ k)) p := by
  obtain ⟨xs, hxs, hc⟩ := h
  exact ⟨fun k => xs (κ k), fun k => hxs (κ k),
    MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hκ hc⟩

/-! ## Unit gradients are `1`-Lipschitz -/

/-- **A function with `|∇y|² ≤ 1` is `1`-Lipschitz** for the Riemannian length distance. -/
theorem edist_le_riemannianEDistOf_of_gradSq_le_one {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) {y : N → ℝ} (hy : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ y)
    (hG : ∀ z, g.inner z (gradientFun g y z) (gradientFun g y z) ≤ 1) (z w : N) :
    edist (y z) (y w) ≤ riemannianEDistOf (I := 𝓡 d) g z w := by
  have hgrad : RicciFlow.Analysis.Heat.SmoothKernel.GradientBound g y ((1 : NNReal) : ℝ) := by
    intro x v
    rw [← inner_gradientFun g, NNReal.coe_one, one_mul]
    have hCS := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (I := 𝓡 d) g x
      (gradientFun g y x) v
    have h1 : Real.sqrt (g.inner x (gradientFun g y x) (gradientFun g y x)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact hG x
    have hS := Real.sqrt_nonneg (g.inner x v v)
    nlinarith [Real.sqrt_nonneg (g.inner x (gradientFun g y x) (gradientFun g y x))]
  exact RicciFlow.Analysis.Heat.SmoothKernel.edist_le_riemannianEDistOf_of_gradientBound_one g
    (hy.of_le (by simp)) hgrad z w

/-! ## The assembly -/

/-- **The relative compactness of balls with a curvature floor, over the compactness and
uniqueness children.** -/
theorem codimTwoTdrrmBallCompact_of_children {n : ℕ}
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n)
    (huniq : CodimTwoBadRowSliceLimitUniqueStatementGen.{u} E n) :
    CodimTwoTdrrmBallCompactStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    z r ρ hρ hfloor
  have hσc := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
  let g := MetricFlow.SliceManifold.metric R.flow (-a) n
  have ha0 : 0 < a := zero_lt_one.trans ha.1
  have ht : -a < 0 := by linarith
  have hφσ : StrictMono (fun i => φ (σ i)) := hRC.1.comp hσ
  -- the radial identity and the Lipschitz bounds
  have hE := codimTwoTdrrm_energy_identity hdim htol hδ hsplit hst hss hφσ ha L hχ hq
  have hq0 : ∀ w, 0 ≤ q w := fun w => by
    have := tdrrm_inner_self_nonneg g w (gradientFun g q w)
    rw [hE w] at this
    linarith
  have hlip := ofReal_sqrt_le_add_riemannianEDistOf g hq.1 hE
  have hGram := strongSplittingSliceGram (E := E) (codimTwoSplitDim n) Y
    (fun i => (X i).toLimitRow) y htol hsplit (fun i => φ (σ i)) hφσ (-a) ht n
    (MetricFlow.SliceManifold R.flow (-a) n) g hdim.symm L χ hχ yinf hy
  have hylip : ∀ j w w', edist (yinf j w) (yinf j w') ≤ riemannianEDistOf (I := 𝓡 n) g w w' :=
    fun j => edist_le_riemannianEDistOf_of_gradSq_le_one g (hy.1 j)
      fun w => (hGram j j w).le.trans (by simp)
  -- bounds on the ball
  have hball : ∀ w, riemannianEDistOf (I := 𝓡 n) g z w < ENNReal.ofReal r →
      q w ≤ (Real.sqrt (q z) + r) ^ 2 ∧
        ∀ j, yinf j w ^ 2 ≤ (|yinf j z| + r) ^ 2 := by
    intro w hw
    have hw' : riemannianEDistOf (I := 𝓡 n) g w z < ENNReal.ofReal r := by
      rwa [RicciFlow.Analysis.Heat.SmoothKernel.riemannianEDistOf_comm_local]
    have hr : 0 < r := by
      by_contra hr
      rw [ENNReal.ofReal_of_nonpos (not_lt.mp hr)] at hw
      exact ENNReal.not_lt_zero hw
    constructor
    · have h1 := (hlip w z).trans_lt (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hw')
      rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) hr.le,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h1
      rw [← Real.sq_sqrt (hq0 w)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1.le 2
    · intro j
      have h1 := (hylip j w z).trans_lt hw'
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr, Real.dist_eq] at h1
      have h2 : |yinf j w| ≤ |yinf j z| + r := by
        have := abs_sub_abs_le_abs_sub (yinf j w) (yinf j z)
        linarith
      rw [← sq_abs (yinf j w)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  set G : ℝ := ((Real.sqrt (q z) + r) ^ 2 + 1 +
    ∑ j : Fin (codimTwoSplitDim n), ((|yinf j z| + r) ^ 2 + 1)) / (4 * a) + 1 with hGdef
  have hG1 : 1 ≤ G := by
    have : 0 ≤ ((Real.sqrt (q z) + r) ^ 2 + 1 +
        ∑ j : Fin (codimTwoSplitDim n), ((|yinf j z| + r) ^ 2 + 1)) / (4 * a) := by
      apply div_nonneg _ (by positivity)
      have := Finset.sum_nonneg (s := Finset.univ)
        (f := fun j : Fin (codimTwoSplitDim n) => (|yinf j z| + r) ^ 2 + 1)
        fun j _ => by positivity
      positivity
    linarith
  set ρ' : ℝ := min ρ G⁻¹
  have hρ'pos : 0 < ρ' := lt_min hρ (inv_pos.mpr (by linarith))
  have hρ'G : G ≤ ρ'⁻¹ := by
    have h := inv_anti₀ hρ'pos (min_le_right ρ G⁻¹)
    rwa [inv_inv] at h
  obtain ⟨K₀, hK₀, hK₀c⟩ := hcpt hdim Y X htol φ R C hRC a ha ρ' hρ'pos
  have hsub : {w | riemannianEDistOf (I := 𝓡 n) g z w < ENNReal.ofReal r} ⊆ K₀ := by
    intro w hw
    obtain ⟨hqb, hyb⟩ := hball w hw
    -- eventual bounds at the chart points of `w`
    have hR := hq.tendsto_apply w
    have hYc : ∀ j, Tendsto (fun i => y (φ (σ (χ i))) j ((X (φ (σ (χ i)))).T + -a)
        (L.chart (χ i) w)) atTop (𝓝 (yinf j w)) := fun j =>
      (show L.FunctionLimit (fun i => y i j ((X i).T + -a)) χ (yinf j) from
        ⟨hy.1 j, hy.2 j⟩).tendsto_apply w
    have hev : ∀ᶠ i in atTop,
        ENNReal.ofReal ρ' ≤ curvatureRadius (X (φ (σ (χ i)))).S (L.chart (χ i) w)
            ((X (φ (σ (χ i)))).T - a) ∧
          (X (φ (σ (χ i)))).potential ((X (φ (σ (χ i)))).T - a) (L.chart (χ i) w) ≤ ρ'⁻¹ := by
      have hY2 : ∀ᶠ i in atTop, ∀ j, y (φ (σ (χ i))) j ((X (φ (σ (χ i)))).T + -a)
          (L.chart (χ i) w) ^ 2 ≤ yinf j w ^ 2 + 1 :=
        eventually_all.mpr fun j => ((hYc j).pow 2).eventually (ge_mem_nhds (by linarith))
      filter_upwards [hfloor w hw, hR.eventually (ge_mem_nhds (by linarith : q w < q w + 1)),
        hY2] with i h1 h2 h3
      refine ⟨?_, ?_⟩
      · rw [sub_eq_add_neg]
        exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans h1
      · set Z := X (φ (σ (χ i)))
        have hrad := CodimTwoBadRowGen.toLimitRow_radial_neg Z (y (φ (σ (χ i)))) a
          (L.chart (χ i) w)
        have hW := (CodimTwoBadRowGen.unitEntropy_mem Z).2
        have hsum : ∑ j, y (φ (σ (χ i))) j (Z.T + -a) (L.chart (χ i) w) ^ 2 ≤
            ∑ j : Fin (codimTwoSplitDim n), ((|yinf j z| + r) ^ 2 + 1) :=
          Finset.sum_le_sum fun j _ => (h3 j).trans (by linarith [hyb j])
        have hpot : Z.potential (Z.T - a) (L.chart (χ i) w) ≤ G := by
          have hkey : Z.potential (Z.T - a) (L.chart (χ i) w) = Z.unitEntropy +
              (Z.toLimitRow.radial (y (φ (σ (χ i)))) (Z.T + -a) (L.chart (χ i) w) +
                ∑ j, y (φ (σ (χ i))) j (Z.T + -a) (L.chart (χ i) w) ^ 2) / (4 * a) := by
            rw [hrad]
            field_simp
            ring
          rw [hkey, hGdef]
          have hnum : Z.toLimitRow.radial (y (φ (σ (χ i)))) (Z.T + -a) (L.chart (χ i) w) +
              ∑ j, y (φ (σ (χ i))) j (Z.T + -a) (L.chart (χ i) w) ^ 2 ≤
              (Real.sqrt (q z) + r) ^ 2 + 1 +
                ∑ j : Fin (codimTwoSplitDim n), ((|yinf j z| + r) ^ 2 + 1) := by
            linarith
          have := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 4 * a)
          linarith
        exact hpot.trans hρ'G
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hκ : StrictMono (fun k => σ (χ (k + N))) :=
      hσ.comp (hχ.comp fun _ _ h => Nat.add_lt_add_right h N)
    obtain ⟨κ', hκ', z', hz'K, hconv'⟩ := hK₀c (fun k => σ (χ (k + N))) hκ
      (fun k => L.chart (χ (k + N)) w) fun k => hN (k + N) (Nat.le_add_left N k)
    have hsh : StrictMono (fun k => χ (κ' k + N)) :=
      hχ.comp (StrictMono.comp (g := fun k => k + N) (fun _ _ h => Nat.add_lt_add_right h N) hκ')
    have hconv := LimitRowPointsConvergeWithin.comp (hpt w) hsh
    have heq := huniq hdim Y X htol φ R C hRC a ha (fun k => σ (χ (κ' k + N)))
      (hσ.comp hsh) (fun k => L.chart (χ (κ' k + N)) w) w z' hconv hconv'
    exact heq ▸ hz'K
  exact hK₀.of_isClosed_subset isClosed_closure (closure_minimal hsub hK₀.isClosed)

end RicciFlow.Bamler.Structure
