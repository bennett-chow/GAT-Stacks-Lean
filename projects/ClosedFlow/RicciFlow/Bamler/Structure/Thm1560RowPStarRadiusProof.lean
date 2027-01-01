/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560BallFloorProof
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSupport
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistanceComparison
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # The row `P*`-radius floor over `Cor_P_sub_Pvar`(b)

Bamler, HK paper arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b), l.1916–1925
(proof l.2054–2107), applied as in Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Lem_tdrrm`, l.4848–4859.

* `HKCorPSubPvarBStatement` — the child: `Cor_P_sub_Pvar`(b) with `A = 2`, `T^± = 2`, for a
  Ricci flow on a compact connected manifold over a closed slab `[α, β]`, with its heat-kernel
  metric flow `metricFlowOfRicciFlowOn`.
* `isCurvatureRadius_of_near` — proved: if `r_Rm(x₀, t₀) ≥ ε`, `d_{t₀}(x₀, x₁) < A' r`,
  `|t₁ - t₀| ≤ 2r²` and `r` is small against `ε`, then `r` is an admissible curvature radius at
  `(x₁, t₁)`. This is the distance-distortion step (`edist_le_exp_of_local_ricci_norm`,
  `ball_subset_of_local_ricci_norm`, with `|Ric| ≤ n² |Rm|`).
* `thm1560RowPStarRadius_of_corPSubPvarB` — `Thm1560RowPStarRadiusStatement` over the child:
  the window row's `P*` is the `P*` of the slab heat-kernel flow of the same metric
  `(Z i).shiftMetric` that defines `selbrSlabRadius` (restriction and support inclusion
  preserve `P*`), the child puts `q` in `P(p; A' r, -2r², 2r²)`, and the distortion step gives
  `r_Rm(q) ≥ r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature RicciFlow.Analysis.Heat.Evolving
open scoped ENNReal Topology NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child: `Cor_P_sub_Pvar`(b) with `A = 2`, `T^± = 2`** (Bamler, HK paper arXiv:2008.07093v3,
`HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b), l.1916–1925; proof l.2054–2107 from
`Prop_Var_location_Ric_bound`, l.1907–1913). For every `K ≥ 0` there is `A' > 0` such that for
every Ricci flow `g` on a compact connected manifold over a slab `[α, β]` with its heat kernel,
every `(x₀, t₀)` and `r > 0` with `t₀ - 2r² ∈ [α, β]`: if `|Ric| ≤ K r⁻²` on the conventional
cylinder `P(x₀, t₀; A' r, -2r², 2r²)` (ball of `g_{t₀}`, times intersected with `[α, β]`), then
`P*(x₀, t₀; 2r, -2r², 2r²) ⊆ P(x₀, t₀; A' r, -2r², 2r²)`; the time part of the inclusion is the
definition of `P*`, so only the spatial part `d_{t₀}(x₀, x) < A' r` is stated.

*Why true.* This is the paper's statement (b) with `A = 2`, `T^- = T^+ = 2` and the given `K`
(`A'` depends on `n, K`, and any larger `A'` also works). The `P*` neighbourhood of
`metricFlowOfRicciFlowOn` is the paper's: its kernels are the conjugate heat kernels
`ν_{x,t; s}` (`metricFlowOfRicciFlowOn_kernel`), its slices are `(M, d_{g_t})`
(`metricFlowOfRicciFlowOn_edist`), and the `W₁` distance is the primal one. The paper works on
any time interval `I`, and the cylinder is intersected with `I`: the proof (l.2063–2107) uses
`Prop_Var_location_Ric_bound` only on backward cylinders `P(x, t; 1, -(t - t₀ + T^-))` inside
`P(x₀, t₀; A', -T^-, T^+)` and below `t`, so it only uses times of `[α, β]`. -/
def HKCorPSubPvarBStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ K : ℝ, 0 ≤ K → ∃ A' : ℝ, 0 < A' ∧
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (α β : ℝ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc α β)) (k : KernelFunction M)
    (hk : IsEvolvingHeatKernelOn g (Icc α β) k)
    (t₀ : Icc α β) (x₀ : M) (r : ℝ≥0), 0 < r →
    ∀ hb : (t₀ : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ∈ Icc α β,
    (∀ s ∈ Icc α β, |s - t₀| ≤ 2 * (r : ℝ) ^ 2 → ∀ y : M,
      riemannianEDistOf (g t₀) x₀ y < ENNReal.ofReal (A' * r) →
        Real.sqrt (normSq0S (g s) y 2 (metricRicciAt (g s) y)) ≤ K / (r : ℝ) ^ 2) →
    ∀ y ∈ (metricFlowOfRicciFlowOn ordConnected_Icc hg hk).parabolicNeighborhood ⟨t₀, x₀⟩
        (2 * r) (2 * r ^ 2) (2 * r ^ 2) hb,
      riemannianEDistOf (g t₀) x₀ (show M from y.point) < ENNReal.ofReal (A' * r)

/-! ## The distance-distortion step -/

section Core

variable [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace N] in
/-- An admissible curvature radius `ε/2` bounds `|Ric| ≤ n² |Rm| ≤ 4 n² ε⁻²` on its own
cylinder. -/
theorem sqrt_ricci_le_of_isCurvatureRadius {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) {x₀ : N} {t₀ ε : ℝ}
    (hrad : IsCurvatureRadius S x₀ t₀ (ε / 2)) {s : ℝ} (hs : s ∈ D.carrier)
    (hst : |s - t₀| ≤ (ε / 2) ^ 2) {y : N}
    (hy : riemannianEDistOf (S.base.metric t₀) x₀ y < ENNReal.ofReal (ε / 2)) :
    Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤
      4 * (Module.finrank ℝ E : ℝ) ^ 2 / ε ^ 2 := by
  have h := hrad.2 s hs hst y hy
  have h3 : Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.base.metric s) y 4 (S.base.rm04 s y)) :=
    RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm S.base.metric D s y
  have he : (ε / 2)⁻¹ ^ 2 = 4 / ε ^ 2 := by
    rw [inv_pow, div_pow]
    field_simp
    norm_num
  rw [he] at h
  calc
    _ ≤ _ := h3
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (4 / ε ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- **The distance-distortion step.** If `ε/2` is an admissible curvature radius at `(x₀, t₀)`,
`d_{t₀}(x₀, x₁) < A' r`, `|t₁ - t₀| ≤ 2r²` and `r` is small against `ε`, then `r` is an
admissible curvature radius at `(x₁, t₁)`: on `B_{t₀}(x₀, ε/2)` over the times within `ε²/4`
of `t₀`, `|Ric| ≤ 4n²ε⁻²`, so the metrics are `exp(n²)`-comparable there, and the cylinder
`P(x₁, t₁; r)` lies in `P(x₀, t₀; ε/2)`, where `|Rm| ≤ 4ε⁻² ≤ r⁻²`. -/
theorem isCurvatureRadius_of_near {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) (hS : IsSolutionOn S) {α β : ℝ}
    (hD : D.carrier = Icc α β) (hreg : Ioo α β ⊆ D.regular)
    {x₀ x₁ : N} {t₀ t₁ ε r A' : ℝ} (hε : 0 < ε) (hr : 0 < r) (hA' : 0 < A')
    (hrad2 : IsCurvatureRadius S x₀ t₀ (ε / 2))
    (ht₀ : t₀ ∈ Icc α β) (ht₁ : t₁ ∈ Icc α β) (ht : |t₁ - t₀| ≤ 2 * r ^ 2)
    (hx : riemannianEDistOf (S.base.metric t₀) x₀ x₁ < ENNReal.ofReal (A' * r))
    (hA'r : A' * r ≤ ε / 2) (h3 : 3 * r ^ 2 ≤ (ε / 2) ^ 2) (hrε : r ≤ ε / 2)
    (hsum : Real.exp ((Module.finrank ℝ E : ℝ) ^ 2) * (A' * r) + r ≤
      Real.exp (-(Module.finrank ℝ E : ℝ) ^ 2) * (ε / 2)) :
    IsCurvatureRadius S x₁ t₁ r := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hε2 : 0 < ε / 2 := half_pos hε
  set Kd : ℝ := 4 * n ^ 2 / ε ^ 2 with hKd_def
  have hKd : 0 ≤ Kd := by positivity
  set a : ℝ := max α (t₀ - (ε / 2) ^ 2) with ha
  set b : ℝ := min β (t₀ + (ε / 2) ^ 2) with hb
  have hslab : Icc a b ⊆ D.carrier := by
    rw [hD]
    exact fun s hs => ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩
  have hreg' : Ioo a b ⊆ D.regular := fun s hs =>
    hreg ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hnear : ∀ s ∈ Icc a b, |s - t₀| ≤ (ε / 2) ^ 2 := by
    intro s hs
    have h1 := le_trans (le_max_right _ _) hs.1
    have h2 := le_trans hs.2 (min_le_right _ _)
    rw [abs_le]
    constructor <;> linarith
  have hRic : ∀ s ∈ Icc a b, ∀ x,
      riemannianEDistOf (S.base.metric t₀) x₀ x < ENNReal.ofReal (ε / 2) →
        Real.sqrt (normSq0S (S.base.metric s) x 2 (S.ricciAt s x)) ≤ Kd :=
    fun s hs x hx => sqrt_ricci_le_of_isCurvatureRadius S hrad2 (hslab hs) (hnear s hs) hx
  have hmem : ∀ s ∈ Icc α β, |s - t₀| ≤ (ε / 2) ^ 2 → s ∈ Icc a b := by
    intro s hs hst
    rw [abs_le] at hst
    exact ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have ht₀' : t₀ ∈ Icc a b := hmem t₀ ht₀ (by rw [sub_self, abs_zero]; positivity)
  have ht₁' : t₁ ∈ Icc a b := hmem t₁ ht₁ (by linarith)
  have hab : a ≤ b := ht₀'.1.trans ht₀'.2
  have hsup : Real.timeDisplacementSup a b t₀ ≤ (ε / 2) ^ 2 := by
    rw [Real.timeDisplacementSup_eq_max hab]
    exact max_le (hnear a (left_mem_Icc.mpr hab)) (hnear b (right_mem_Icc.mpr hab))
  have hKdq : Kd * (ε / 2) ^ 2 = n ^ 2 := by
    rw [hKd_def]
    field_simp
    ring
  have hKsup : Kd * Real.timeDisplacementSup a b t₀ ≤ n ^ 2 :=
    hKdq ▸ mul_le_mul_of_nonneg_left hsup hKd
  have hKt : Kd * |t₁ - t₀| ≤ n ^ 2 :=
    hKdq ▸ mul_le_mul_of_nonneg_left (by linarith) hKd
  -- forward distortion of the centre distance
  have hx' : riemannianEDistOf (S.base.metric t₀) x₀ x₁ ≤ ENNReal.ofReal (ε / 2) :=
    hx.le.trans (ENNReal.ofReal_le_ofReal hA'r)
  have hfw := edist_le_exp_of_local_ricci_norm S hS hε2 x₀ x₁ hslab hreg' hRic ht₁' ht₀' hx'
  have hd01 : riemannianEDistOf (S.base.metric t₁) x₀ x₁ ≤
      ENNReal.ofReal (Real.exp (n ^ 2) * (A' * r)) := by
    calc
      _ ≤ _ := hfw
      _ ≤ ENNReal.ofReal (Real.exp (n ^ 2)) * ENNReal.ofReal (A' * r) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hKt)) hx.le
      _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  -- ball containment
  have hball := ball_subset_of_local_ricci_norm S hS hKd x₀ hslab hreg' hRic ht₁' ht₀'
  refine ⟨hr, fun s hs hst y hy => ?_⟩
  have hy1 : riemannianEDistOf (S.base.metric t₁) x₀ y <
      ENNReal.ofReal (Real.exp (-(Kd * Real.timeDisplacementSup a b t₀)) * (ε / 2)) := by
    have hpos : 0 ≤ Real.exp (n ^ 2) * (A' * r) := by positivity
    calc
      riemannianEDistOf (S.base.metric t₁) x₀ y ≤ riemannianEDistOf (S.base.metric t₁) x₀ x₁ +
          riemannianEDistOf (S.base.metric t₁) x₁ y := riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (Real.exp (n ^ 2) * (A' * r)) + ENNReal.ofReal r :=
        ENNReal.add_lt_add_of_le_of_lt (hd01.trans_lt ENNReal.ofReal_lt_top).ne hd01 hy
      _ = ENNReal.ofReal (Real.exp (n ^ 2) * (A' * r) + r) :=
        (ENNReal.ofReal_add hpos hr.le).symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        refine hsum.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hε2.le)
        linarith
  have hy0 : riemannianEDistOf (S.base.metric t₀) x₀ y < ENNReal.ofReal (ε / 2) := hball hy1
  have hst0 : |s - t₀| ≤ (ε / 2) ^ 2 := by
    have := abs_sub_le s t₁ t₀
    linarith
  refine (hrad2.2 s hs hst0 y hy0).trans ?_
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr hrε) 2

end Core

/-! ## The row statement -/

/-- **`Thm1560RowPStarRadiusStatement` over `Cor_P_sub_Pvar`(b).** With `n = dim E`,
`K = 4n²`, the child's `A'`, `L = e^{n²} A' + 1` and `c = e^{-n²} / (4L)`: the window row's
`P*` is the `P*` of the heat-kernel flow of the slab metric `(Z i).shiftMetric` (restriction
to the window and the support inclusion preserve `P*`); `r_Rm(p) ≥ ε` gives `|Ric| ≤ 4n²ε⁻²
≤ K r⁻²` on `P(p; ε/2) ⊇ P(p; A' r, -2r², 2r²)`, so the child gives `d_{t(p)}(p, q) < A' r`;
and `isCurvatureRadius_of_near` gives `r_Rm(q) ≥ r`. -/
theorem thm1560RowPStarRadius_of_corPSubPvarB (hcor : HKCorPSubPvarBStatement.{u} E) :
    Thm1560RowPStarRadiusStatement.{u} E := by
  intro _
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  obtain ⟨A', hA', hcorA⟩ := @hcor inferInstance (4 * n ^ 2) (by positivity)
  set L : ℝ := Real.exp (n ^ 2) * A' + 1 with hL
  have hA'L : A' ≤ Real.exp (n ^ 2) * A' :=
    le_mul_of_one_le_left hA'.le (Real.one_le_exp (sq_nonneg n))
  have hL1 : 1 ≤ L := by linarith
  have hLA : A' ≤ L := by linarith
  set cr : ℝ := Real.exp (-n ^ 2) / (4 * L) with hcr
  have hcr0 : 0 < cr := by positivity
  have hexp1 : Real.exp (-n ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg n])
  have hLc : L * cr = Real.exp (-n ^ 2) / 4 := by
    rw [hcr]
    field_simp
  refine ⟨Real.toNNReal cr, Real.toNNReal_pos.mpr hcr0, ?_⟩
  intro Y Z κ R M a k p q ε r hε hrc hp hb hq
  rcases eq_or_ne r 0 with hr0 | hr0
  · rw [hr0]
    simp
  replace hr0 : 0 < r := pos_iff_ne_zero.mpr hr0
  have hεr : (0 : ℝ) < ε := hε
  have hrr : (0 : ℝ) < r := hr0
  have hrc' : (r : ℝ) ≤ cr * ε := by
    have h := NNReal.coe_le_coe.mpr hrc
    rwa [NNReal.coe_mul, Real.coe_toNNReal _ hcr0.le] at h
  -- the numerics
  have hLr : L * r ≤ Real.exp (-n ^ 2) * ε / 4 := by
    calc
      L * r ≤ L * (cr * ε) := mul_le_mul_of_nonneg_left hrc' (by linarith)
      _ = (L * cr) * ε := by ring
      _ = _ := by rw [hLc]; ring
  have hexp0 : 0 < Real.exp (-n ^ 2) := Real.exp_pos _
  have hr4 : (r : ℝ) ≤ ε / 4 := by nlinarith
  have hA'r : A' * r ≤ ε / 2 := by nlinarith
  have hrε : (r : ℝ) ≤ ε / 2 := by linarith
  have h3 : 3 * (r : ℝ) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
  have hsum : Real.exp (n ^ 2) * (A' * r) + r ≤ Real.exp (-n ^ 2) * (ε / 2) := by
    have : Real.exp (n ^ 2) * (A' * r) + r = L * r := by rw [hL]; ring
    rw [this]
    nlinarith
  -- the slab solution of the row
  set i : ℕ := κ (k + M) with hi
  set S := (limitRowWindowNashSupportRow' Z id R 0 0 i).toNashSupportRow.solution with hS_def
  have hS : IsSolutionOn S :=
    RicciFlow.Geometry.Flow.IsRicciFlowOn.isSolutionOn_of_ordConnected (S := S)
      (Z i).shift_isRicciFlowOn ordConnected_Icc (Z i).shiftStart_lt subset_rfl
  have hreg : Ioo (Z i).shiftStart 0 ⊆ (limitRowWindowNashSupportRow' Z id R 0 0
      i).toNashSupportRow.timeInterval.regular := by
    intro s hs
    change s ∈ interior (Icc _ _)
    rw [interior_Icc]
    exact hs
  have ht₀ : (p.time : ℝ) ∈ Icc (Z i).shiftStart 0 := p.time.2.2
  have ht₁ : (q.time : ℝ) ∈ Icc (Z i).shiftStart 0 := q.time.2.2
  -- the curvature radius at `p`
  have hp' : ENNReal.ofReal (ε / 2) < curvatureRadius S p.point.val p.time := by
    refine lt_of_lt_of_le ?_ hp
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hεr).mpr (half_lt_self hεr)
  have hrad2 : IsCurvatureRadius S p.point.val p.time (ε / 2) :=
    isCurvatureRadius_of_lt S (half_pos hεr) hp'
  -- `P*` of the window row is `P*` of the slab heat-kernel flow
  have hm2 : ((2 * r ^ 2 : ℝ≥0) : ℝ) = 2 * (r : ℝ) ^ 2 := by push_cast; ring
  have hq1 : (⟨⟨q.time, q.time.2.2⟩, q.point⟩ : (Z i).slabPair.flow.SpaceTime) ∈
      (Z i).slabPair.flow.parabolicNeighborhood ⟨⟨p.time, p.time.2.2⟩, p.point⟩ (2 * r)
        (2 * r ^ 2) (2 * r ^ 2) hb.2 := by
    obtain ⟨h1, h2, h3⟩ := hq
    exact ⟨h1, h2, h3⟩
  have hq2 := (mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff (Z i).slabConjugate
    ⟨⟨p.time, p.time.2.2⟩, p.point⟩ ⟨⟨q.time, q.time.2.2⟩, q.point⟩ (2 * r) (2 * r ^ 2)
    (2 * r ^ 2) hb.2).mp hq1
  have htq : |(q.time : ℝ) - p.time| ≤ 2 * (r : ℝ) ^ 2 := by
    obtain ⟨h1, h2, -⟩ := hq
    have h1' : (p.time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ≤ q.time := h1
    rw [hm2] at h1' h2
    rw [abs_le]
    constructor <;> linarith
  -- the child
  have hdist := hcorA (Z i).M (Z i).shiftStart 0 (Z i).shiftMetric (Z i).shift_isRicciFlowOn
    (Z i).shiftKernel (Z i).shift_isEvolvingHeatKernelOn ⟨p.time, ht₀⟩ p.point.val r hr0 hb.2
    (fun s hs hst y hy => by
      have hst' : |s - p.time| ≤ (ε / 2) ^ 2 := by linarith
      have hy' : riemannianEDistOf (S.base.metric p.time) p.point.val y <
          ENNReal.ofReal (ε / 2) := hy.trans_le (ENNReal.ofReal_le_ofReal hA'r)
      refine (sqrt_ricci_le_of_isCurvatureRadius S hrad2 hs hst' hy').trans ?_
      rw [hn]
      gcongr
      exact_mod_cast (show (r : ℝ) ≤ ε by linarith))
    _ hq2
  -- the distortion step
  have hfin := isCurvatureRadius_of_near S hS rfl hreg hεr hrr hA' hrad2 ht₀ ht₁ htq hdist hA'r
    h3 hrε hsum
  rw [← ENNReal.ofReal_coe_nnreal]
  exact DifferentialGeometry.Analysis.Parabolic.IsParabolicBoundRadius.le_radius hfin

end RicciFlow.Bamler.Structure
