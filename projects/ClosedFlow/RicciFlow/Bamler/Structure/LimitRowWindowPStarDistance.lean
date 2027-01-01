/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HKCorPSubPvarBProof

/-! # `P* ⊆ P` on a limit row, with the distance read at the time of the second point

Bamler, HK paper arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b), l.1916–1925
(proof l.2054–2102), with `A = 2`, `T^± = 2`; applied as in Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, l.7285.

* `LimitRowWindowPStarDistanceStatement` — for a limit row `Z` (translated so that the pole is at
  time `0`, on its slab `[shiftStart, 0]`): if `r_Rm(p) ≥ ε` for the original row flow at the
  untranslated time `T + t(p)` (the floor of `LimitRow.RegularScaleFloor'`), `r ≤ c ε`, the base
  time `t(p) - 2r²` is a slab time, and `q ∈ P*(p; 2r, -2r², 2r²)` in the slab pair, then
  `d_{g(T + t(q))}(q, p) < Λ r`.
* `limitRowWindowPStarDistance` — proved, from `hkCorPSubPvarB` (`Cor_P_sub_Pvar`(b), closed),
  with the distortion from the base time `t(p)` to the time `t(q)` inside the proof.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Analysis.Parabolic
open scoped ENNReal NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`P* ⊆ P` on a limit row, distance at the time of `q`** (Bamler, HK paper
arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b), l.1916–1925). There are
dimensional `c, Λ > 0` such that for every limit row `Z`, points `p, q` of its slab pair, `ε > 0`
and `r ≤ c ε`: if `r_Rm(p) ≥ ε` for the original flow `Z.S` at the untranslated time
`Z.T + t(p)`, `t(p) - 2r²` is a slab time and `q ∈ P*(p; 2r, -2r², 2r²)`, then
`d_{g(Z.T + t(q))}(q, p) < Λ r`.

*Why true.* The slab radius dominates the row radius (smaller time domain), so `|Rm| ≤ 4ε⁻²`
on `P(p; ε/2)` and `|Ric| ≤ 4n² ε⁻² ≤ 4n² r⁻²` there. `Cor_P_sub_Pvar`(b) with
`K = 4n²` gives `A'` and `d_{t(p)}(p, q) < A' r ≤ ε/4`. Since `|t(q) - t(p)| ≤ 2r² ≤ ε²/4`,
distance distortion on `B_{t(p)}(p, ε/2)` gives `d_{t(q)}(p, q) ≤ e^{n²} d_{t(p)}(p, q)`; take
`Λ = e^{n²} A'` and `c = 1/(4(A' + 1))`. -/
def LimitRowWindowPStarDistanceStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ c Λ : ℝ, 0 < c ∧ 0 < Λ ∧
  ∀ (Y : ℝ) (Z : LimitRow.{u} E Y) (p q : Z.slabPair.flow.SpaceTime) (ε : ℝ) (r : ℝ≥0),
    0 < ε → (r : ℝ) ≤ c * ε →
    ENNReal.ofReal ε ≤ curvatureRadius Z.S (show Z.M from p.point.val) (Z.T + p.time) →
    ∀ hb : (p.time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ∈ Icc Z.shiftStart 0,
      q ∈ Z.slabPair.flow.parabolicNeighborhood p (2 * r) (2 * r ^ 2) (2 * r ^ 2) hb →
      riemannianEDistOf (Z.S.base.metric (Z.T + q.time)) (show Z.M from q.point.val)
        (show Z.M from p.point.val) < ENNReal.ofReal (Λ * r)

namespace LimitRow

variable {Y : ℝ}

/-- The slab `[shiftStart, 0]` of a limit row as a real time interval. -/
def pstarInterval (Z : LimitRow.{u} E Y) : RealTimeInterval where
  carrier := Icc Z.shiftStart 0
  regular := interior (Icc Z.shiftStart 0)
  initial := 0
  initial_mem := ⟨Z.shiftStart_lt.le, le_rfl⟩
  regular_subset := interior_subset
  regular_isOpen := isOpen_interior
  regular_mem_nhds := fun ht => mem_interior_iff_mem_nhds.mp ht

/-- The translated row metric on its slab. -/
def pstarSolution (Z : LimitRow.{u} E Y) :
    SolutionOn (I := 𝓘(ℝ, E)) (M := Z.M) Z.pstarInterval :=
  ⟨⟨Z.shiftMetric⟩⟩

theorem pstarSolution_isSolutionOn (Z : LimitRow.{u} E Y) : IsSolutionOn Z.pstarSolution :=
  RicciFlow.Geometry.Flow.IsRicciFlowOn.isSolutionOn_of_ordConnected (S := Z.pstarSolution)
    Z.shift_isRicciFlowOn ordConnected_Icc Z.shiftStart_lt subset_rfl

/-- The translated metric at `t` is the row metric at `T + t`. -/
theorem pstarSolution_metric (Z : LimitRow.{u} E Y) (t : ℝ) :
    Z.pstarSolution.base.metric t = Z.S.base.metric (Z.T + t) := by
  refine SmoothRiemannianMetric.ext_inner fun x v w => ?_
  change (scaleMetric 1 one_pos (Z.S.base.metric (Z.T + t / 1))).inner x v w = _
  rw [scaleMetric_one, div_one]

/-- The slab radius dominates the row radius: the slab is a smaller time domain. -/
theorem curvatureRadius_le_pstarSolution (Z : LimitRow.{u} E Y) (x : Z.M) (t : ℝ) :
    curvatureRadius Z.S x (Z.T + t) ≤ curvatureRadius Z.pstarSolution x t := by
  have hT : Z.T ∈ Z.D.carrier := Z.window ⟨Z.start_lt.le, le_rfl⟩
  have h := curvatureRadius_parabolicSolution Z.S Z.T 1 one_pos hT t x
  have hp : parabolicTime Z.T 1 t = Z.T + t := by simp [parabolicTime]
  rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul, hp] at h
  rw [← h]
  unfold curvatureRadius parabolicBoundRadius
  refine iSup₂_le fun r hr => le_iSup₂_of_le (f := fun r (_ : IsParabolicBoundRadius _ _ _ _ _ r)
    => ENNReal.ofReal r) r ⟨hr.1, fun s hs => hr.2 s (Z.shift_slab_subset hs)⟩ le_rfl

end LimitRow

/-- **`LimitRowWindowPStarDistanceStatement`**, from `hkCorPSubPvarB` with `K = 4n²`, its `A'`,
`c = 1/(4(A' + 1))`, `Λ = e^{n²} A'`: `Cor_P_sub_Pvar`(b) gives `d_{t(p)}(p, q) < A' r`, and the
distortion on `B_{t(p)}(p, ε/2)` over `|t - t(p)| ≤ ε²/4`, where `|Ric| ≤ 4n²ε⁻²`, multiplies it
by at most `e^{n²}` at the time `t(q)`. -/
theorem limitRowWindowPStarDistance : LimitRowWindowPStarDistanceStatement.{u} E := by
  intro _
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hcor := hkCorPSubPvarB.{u} (E := E)
  obtain ⟨A', hA', hcorA⟩ := hcor (4 * n ^ 2) (by positivity)
  set c : ℝ := 1 / (4 * (A' + 1)) with hc
  set Λ : ℝ := Real.exp (n ^ 2) * A' with hΛ
  refine ⟨c, Λ, by positivity, by positivity, ?_⟩
  intro Y Z p q ε r hε hrc hp hb hq
  rcases eq_or_ne r 0 with hr0 | hr0
  · subst hr0
    have h0 := Bamler.MetricFlow.parabolicNeighborhood_zero Z.slabPair.flow p
      (2 * 0 ^ 2) (2 * 0 ^ 2) hb
    have hq' : q ∈ Z.slabPair.flow.parabolicNeighborhood p 0 (2 * 0 ^ 2) (2 * 0 ^ 2) hb := by
      convert hq using 2; simp
    rw [h0] at hq'
    exact hq'.elim
  have hr0' : 0 < r := pos_iff_ne_zero.mpr hr0
  have hrr : (0 : ℝ) < r := hr0'
  -- the numerics
  have h4 : 4 * (A' + 1) * (r : ℝ) ≤ ε := by
    calc 4 * (A' + 1) * (r : ℝ) ≤ 4 * (A' + 1) * (c * ε) :=
          mul_le_mul_of_nonneg_left hrc (by positivity)
      _ = ε := by rw [hc]; field_simp
  have hAr0 : 0 ≤ A' * r := mul_nonneg hA'.le hrr.le
  have hr4 : (r : ℝ) ≤ ε / 4 := by nlinarith
  have hA'r : A' * r ≤ ε / 4 := by nlinarith
  have h2r : 2 * (r : ℝ) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
  have hm2 : ((2 * r ^ 2 : ℝ≥0) : ℝ) = 2 * (r : ℝ) ^ 2 := by push_cast; ring
  -- the slab solution and the radius at `p`
  set S := Z.pstarSolution with hS_def
  have hS : IsSolutionOn S := Z.pstarSolution_isSolutionOn
  set tp : ℝ := (p.time : ℝ) with htp
  set tq : ℝ := (q.time : ℝ) with htq
  set xp : Z.M := p.point.val with hxp
  set xq : Z.M := q.point.val with hxq
  have hp' : ENNReal.ofReal (ε / 2) < curvatureRadius S xp tp := by
    refine lt_of_lt_of_le ?_ (hp.trans (Z.curvatureRadius_le_pstarSolution xp tp))
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)
  have hrad2 : IsCurvatureRadius S xp tp (ε / 2) := isCurvatureRadius_of_lt S (half_pos hε) hp'
  -- `P*` of the slab pair is `P*` of the slab heat-kernel flow
  have hq2 := (mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff Z.slabConjugate p q
    (2 * r) (2 * r ^ 2) (2 * r ^ 2) hb).mp hq
  have hqt : |tq - tp| ≤ 2 * (r : ℝ) ^ 2 := by
    obtain ⟨h1, h2, -⟩ := hq
    have h1' : tp - ((2 * r ^ 2 : ℝ≥0) : ℝ) ≤ tq := h1
    have h2' : tq ≤ tp + ((2 * r ^ 2 : ℝ≥0) : ℝ) := h2
    rw [hm2] at h1' h2'
    rw [abs_le]
    constructor <;> linarith
  -- `Cor_P_sub_Pvar`(b): the distance at the time of `p`
  have hdist : riemannianEDistOf (S.base.metric tp) xp xq < ENNReal.ofReal (A' * r) :=
    hcorA Z.M Z.shiftStart 0 Z.shiftMetric Z.shift_isRicciFlowOn Z.shiftKernel
      Z.shift_isEvolvingHeatKernelOn p.time xp r hr0' hb
      (fun s hs hst y hy => by
        have hst' : |s - tp| ≤ (ε / 2) ^ 2 := by linarith
        have hy' : riemannianEDistOf (S.base.metric tp) xp y < ENNReal.ofReal (ε / 2) :=
          hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
        refine (sqrt_ricci_le_of_isCurvatureRadius S hrad2 hs hst' hy').trans ?_
        rw [hn]
        gcongr
        exact_mod_cast (show (r : ℝ) ≤ ε by linarith))
      _ hq2
  -- the distortion from the time of `p` to the time of `q`
  set Kd : ℝ := 4 * n ^ 2 / ε ^ 2 with hKd_def
  set a : ℝ := max Z.shiftStart (tp - (ε / 2) ^ 2) with ha
  set b : ℝ := min 0 (tp + (ε / 2) ^ 2) with hb'
  have hslab : Icc a b ⊆ Z.pstarInterval.carrier := fun s hs =>
    show s ∈ Icc Z.shiftStart 0 from
      ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩
  have hreg' : Ioo a b ⊆ Z.pstarInterval.regular := fun s hs => by
    change s ∈ interior (Icc Z.shiftStart 0)
    rw [interior_Icc]
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have hnear : ∀ s ∈ Icc a b, |s - tp| ≤ (ε / 2) ^ 2 := by
    intro s hs
    have h1 := le_trans (le_max_right _ _) hs.1
    have h2 := le_trans hs.2 (min_le_right _ _)
    rw [abs_le]
    constructor <;> linarith
  have hRic : ∀ s ∈ Icc a b, ∀ x,
      riemannianEDistOf (S.base.metric tp) xp x < ENNReal.ofReal (ε / 2) →
        Real.sqrt (normSq0S (S.base.metric s) x 2 (S.ricciAt s x)) ≤ Kd :=
    fun s hs x hx => sqrt_ricci_le_of_isCurvatureRadius S hrad2 (hslab hs) (hnear s hs) hx
  have hmem : ∀ s ∈ Icc Z.shiftStart 0, |s - tp| ≤ (ε / 2) ^ 2 → s ∈ Icc a b := by
    intro s hs hst
    rw [abs_le] at hst
    exact ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
  have htp' : tp ∈ Icc a b := hmem tp p.time.2 (by rw [sub_self, abs_zero]; positivity)
  have htq' : tq ∈ Icc a b := hmem tq q.time.2 (by linarith)
  have hKdq : Kd * (ε / 2) ^ 2 = n ^ 2 := by
    rw [hKd_def]
    field_simp
    ring
  have hKt : Kd * |tq - tp| ≤ n ^ 2 :=
    hKdq ▸ mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hx' : riemannianEDistOf (S.base.metric tp) xp xq ≤ ENNReal.ofReal (ε / 2) :=
    hdist.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hfw := edist_le_exp_of_local_ricci_norm S hS (half_pos hε) xp xq hslab hreg' hRic htq'
    htp' hx'
  have hE0 : ENNReal.ofReal (Real.exp (n ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [← Z.pstarSolution_metric, riemannianEDistOf_comm]
  calc
    riemannianEDistOf (S.base.metric tq) xp xq ≤
        ENNReal.ofReal (Real.exp (Kd * |tq - tp|)) * riemannianEDistOf (S.base.metric tp) xp xq :=
      hfw
    _ ≤ ENNReal.ofReal (Real.exp (n ^ 2)) * riemannianEDistOf (S.base.metric tp) xp xq :=
      by gcongr
    _ < ENNReal.ofReal (Real.exp (n ^ 2)) * ENNReal.ofReal (A' * r) :=
      (ENNReal.mul_lt_mul_iff_right hE0 ENNReal.ofReal_ne_top).mpr hdist
    _ = ENNReal.ofReal (Λ * r) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hΛ, mul_assoc]

end RicciFlow.Bamler.Structure
