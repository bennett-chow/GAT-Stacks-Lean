/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Category.ImmortalDecay
public import GenericTypeI.Criterion.Part1Close
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.InitialConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.CompactFlowExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialLocalCurvatureDerivativeBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeBridge
public import DifferentialGeometry.Geometry.Curvature.Bounds.MetricPerturbation
public import DifferentialGeometry.Analysis.Calculus.Derivative.LeftEndpoint

/-!
# Unconditional proof of `SmoothDependenceRegularSlab`, `AllHorizonCategoryStatement`, and
`ThmCriterionStatement`

This file proves unconditionally (`paper/generic-type-i.tex`, Section 3, lines 498--579):
1. `GenericTypeI.smoothDependenceRegularSlab : SmoothDependenceRegularSlab M`, using ONLY the
   standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
2. `GenericTypeI.allHorizonCategory : AllHorizonCategoryStatement M`.
3. `GenericTypeI.thmCriterion : ThmCriterionStatement`.
4. `GenericTypeI.thmMainEquivNowhereDense : ThmMainEquivNowhereDenseStatement M`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Filter Set
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Tensor
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics

universe u

namespace SmoothDepAux
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev I3 : ModelWithCorners ℝ E3 E3 := 𝓘(ℝ, E3)
end SmoothDepAux

open SmoothDepAux

section Helpers

private lemma e3_finrank : Module.finrank ℝ E3 = 3 := by simp

private lemma one_le_omega_enat : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by decide

private lemma two_le_omega_enat : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by decide

/-- In a first-countable space, if every sequence converging to any `x ∈ S` eventually lies in
`S`, then `S` is open. -/
private theorem isOpen_of_seq_eventually_mem {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {S : Set X}
    (hseq : ∀ x ∈ S, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, u n ∈ S) :
    IsOpen S := by
  rw [← isClosed_compl_iff]
  refine IsSeqClosed.isClosed ?_
  intro u x hu hux
  by_contra hxS
  rw [Set.notMem_compl_iff] at hxS
  obtain ⟨n, hn⟩ := (hseq x hxS u hux).exists
  exact hu n hn

/-- In a first-countable space, sequential continuity of `f` at `x` implies `ContinuousAt f x`. -/
private theorem continuousAt_of_seq {X Y : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [TopologicalSpace Y] {f : X → Y} {x : X}
    (hseq : ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) :
    ContinuousAt f x :=
  tendsto_iff_seq_tendsto.2 hseq

/-- Urysohn subsequence principle for convergence in `Met I3 M`: if every subsequence of `u`
admits a further subsequence converging to `g₀` in `Met I3 M`, then `u` converges to `g₀`. -/
private theorem met_tendsto_of_subseq {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]
    {u : ℕ → Met I3 M} {g₀ : Met I3 M}
    (hsub : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ Tendsto (fun i => u (σ (ρ i))) atTop (𝓝 g₀)) :
    Tendsto u atTop (𝓝 g₀) := by
  rw [Met.tendsto_iff_metricDerivNormSupOn_univ g₀.toMetric]
  intro p
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  simp only [Real.dist_eq, sub_zero,
    abs_of_nonneg (metricDerivNormSupOn_nonneg Set.univ p _ g₀.toMetric g₀.toMetric)] at hnot
  choose φ hφge hφ using hnot
  have hstrict : ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, ε ≤
      metricDerivNormSupOn (I := I3) Set.univ p (u (σ k)).toMetric g₀.toMetric g₀.toMetric := by
    let s : ℕ → ℕ := Nat.rec (φ 0) (fun _ a => φ (a + 1))
    refine ⟨s, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hφge (s k + 1))
    · cases k with
      | zero => exact hφ 0
      | succ k => exact hφ (s k + 1)
  obtain ⟨σ, hσ, hbad⟩ := hstrict
  obtain ⟨ρ, _hρ, hconv⟩ := hsub σ hσ
  have hp := (Met.tendsto_iff_metricDerivNormSupOn_univ g₀.toMetric).mp hconv p
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hp ε hε
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (metricDerivNormSupOn_nonneg Set.univ p _ g₀.toMetric g₀.toMetric)] at hlt
  exact not_lt_of_ge (hbad (ρ N)) hlt

end Helpers

section CurvMaxContinuity

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]

/-- The spatial maximum `max_M |Rm_g|` of the `(0,4)` Riemann curvature norm of a metric
`g : Met I3 M`. -/
private def curvMaxMetric (g : Met I3 M) : ℝ :=
  sSup (Set.range fun x : M =>
    Real.sqrt (normSq0S (I := I3) g.toMetric x 4 (metricRm04 (I := I3) g.toMetric x)))

omit [CompactSpace M] in
private lemma curvatureMax_eq_curvMaxMetric
    (g : Met I3 M) {t : ℝ} (_ht0 : 0 ≤ t)
    (_htT : ENNReal.ofReal t < maximalTime (I := I3) (M := M) g.toMetric) :
    letI : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) one_le_omega_enat
    curvatureMax (I := I3) (M := M) g.toMetric t =
      curvMaxMetric ⟨maximalFlowMetric (I := I3) (M := M) g.toMetric t⟩ :=
  rfl

private theorem curvMaxMetric_continuous [Nonempty M] :
    Continuous (curvMaxMetric (M := M)) := by
  have : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) one_le_omega_enat
  have : SigmaCompactSpace M := inferInstance
  have : BoundarylessManifold I3 M := inferInstance
  rw [continuous_iff_seqContinuous]
  intro gSeq g₀ hg
  have hconv : MetricCInfConvergenceOn (I := I3) Set.univ (fun n => (gSeq n).toMetric)
      g₀.toMetric g₀.toMetric :=
    (Met.tendsto_atTop_iff_metricCInfConvergenceOn_univ g₀.toMetric).mp hg
  let f₀ : M → ℝ := fun x => Real.sqrt (normSq0S (I := I3) g₀.toMetric x 4
    (metricRm04 (I := I3) g₀.toMetric x))
  have hcont₀ : Continuous f₀ :=
    Real.continuous_sqrt.comp (normSq0S_cont (I := I3) g₀.toMetric
      (metricRm04 (I := I3) g₀.toMetric))
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcont₀.continuousOn
  let B : ℝ := max B₀ 0
  have hBnn : 0 ≤ B := le_max_right _ _
  have hBpt : ∀ x : M,
      Real.sqrt (normSq0S (I := I3) g₀.toMetric x 4 (metricRm04At (I := I3) g₀.toMetric x)) ≤
        B := by
    intro x
    have hx := hB₀ x (Set.mem_univ x)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hx
    have hx' : Real.sqrt (normSq0S (I := I3) g₀.toMetric x 4
        (metricRm04At (I := I3) g₀.toMetric x)) ≤ B₀ := by
      simpa [f₀, metricRm04_apply] using hx
    exact hx'.trans (le_max_left B₀ 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_const : ℝ := 9 * (B + 360)
  have hMpos : 0 < M_const := by positivity
  let η : ℝ := min (1 / 6 : ℝ) (ε / (26 * (B + M_const + 1)))
  have hηpos : 0 < η := by dsimp [η]; positivity
  have hη16 : η ≤ 1 / 6 := min_le_left _ _
  have hη12 : η ≤ 1 / 2 := hη16.trans (by norm_num)
  let L : ℝ := (1 - 3 * η)⁻¹
  have h13η : 0 < 1 - 3 * η := by linarith
  have hL1 : 1 ≤ L := by
    rw [show L = (1 - 3 * η)⁻¹ from rfl, one_le_inv₀ h13η]
    linarith
  have hL2_sub : L ^ 2 - 1 ≤ 24 * η := by
    have h1 : 1 - 3 * η ≥ 1 / 2 := by linarith
    have h2 : L ≤ 2 := by
      rw [show L = (1 - 3 * η)⁻¹ from rfl]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hL_sub : L - 1 = 3 * η * L := by
      dsimp [L]
      field_simp [h13η.ne']
      ring
    calc L ^ 2 - 1 = (L + 1) * (L - 1) := by ring
      _ = (L + 1) * (3 * η * L) := by rw [hL_sub]
      _ ≤ (2 + 1) * (3 * η * 2) := by gcongr
      _ = 18 * η := by ring
      _ ≤ 24 * η := by linarith
  have hL2_inv : 1 - L⁻¹ ^ 2 ≤ 24 * η := by
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    have hL_ge : L⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hLpos.le) (inv_le_one_of_one_le₀ hL1)
    calc 1 - L⁻¹ ^ 2 = L⁻¹ ^ 2 * (L ^ 2 - 1) := by field_simp [hLpos.ne']
      _ ≤ 1 * (24 * η) := mul_le_mul hL_ge hL2_sub (by nlinarith [hL1]) zero_le_one
      _ = 24 * η := one_mul _
  obtain ⟨N, hN⟩ := hconv 2 η hηpos
  refine ⟨N, fun n hn => ?_⟩
  have hsup := hN n hn
  have hjet : ∀ x : M, ∀ a ≤ 2,
      metricDerivNorm (I := I3) a (gSeq n).toMetric g₀.toMetric g₀.toMetric x ≤ η := by
    intro x a ha
    exact (derivNorm_le_sup isCompact_univ ha _ g₀.toMetric g₀.toMetric (Set.mem_univ x)).trans
      hsup.le
  have hequiv : MetricUniformEquivalentOn (I := I3) Set.univ g₀.toMetric (gSeq n).toMetric L := by
    have h := metricUniformEquivalentOn_of_metricDerivNorm (I := I3)
      (K := Set.univ) (gSeq n).toMetric g₀.toMetric (δ := 3 * η) (by positivity)
      (by linarith) (fun x _ => by
        rw [show (Module.finrank ℝ (TangentSpace I3 x) : ℝ) = 3 by
          change (Module.finrank ℝ E3 : ℝ) = 3; rw [e3_finrank]; norm_num]
        exact mul_le_mul_of_nonneg_left (hjet x 0 (Nat.zero_le 2)) (by norm_num))
    exact h
  have hpt : ∀ x : M,
      |Real.sqrt (normSq0S (I := I3) (gSeq n).toMetric x 4
          (metricRm04 (I := I3) (gSeq n).toMetric x)) -
        Real.sqrt (normSq0S (I := I3) g₀.toMetric x 4
          (metricRm04 (I := I3) g₀.toMetric x))| < ε := by
    intro x
    let Nx := Real.sqrt (normSq0S (I := I3) g₀.toMetric x 4
      (metricRm04At (I := I3) g₀.toMetric x))
    let Mx := Real.sqrt (normSq0S (I := I3) g₀.toMetric x 4
      (metricRm04At (I := I3) (gSeq n).toMetric x))
    let Hx := Real.sqrt (normSq0S (I := I3) (gSeq n).toMetric x 4
      (metricRm04At (I := I3) (gSeq n).toMetric x))
    have hNx0 : 0 ≤ Nx := Real.sqrt_nonneg _
    have hMx0 : 0 ≤ Mx := Real.sqrt_nonneg _
    have hHx0 : 0 ≤ Hx := Real.sqrt_nonneg _
    have hNx_le_B : Nx ≤ B := hBpt x
    have hdiff_rm : Real.sqrt (normSq0S (I := I3) g₀.toMetric x 4
        (metricRm04At (I := I3) (gSeq n).toMetric x - metricRm04At (I := I3) g₀.toMetric x)) ≤
        M_const * η := by
      have hd := metricRm04_difference_norm_le_of_metricDerivNorm_le
        g₀.toMetric (gSeq n).toMetric x hη12 (hjet x)
      rw [e3_finrank] at hd
      calc _ ≤ (3 : ℝ) ^ 2 * η * (Nx + 360) := hd
        _ ≤ (3 : ℝ) ^ 2 * η * (B + 360) := by gcongr
        _ = M_const * η := by dsimp [M_const]; ring
    have hMx_upper : Mx ≤ Nx + M_const * η := by
      have htri := sqrt_normSq0S_add_le g₀.toMetric x 4
        (metricRm04At (I := I3) (gSeq n).toMetric x - metricRm04At (I := I3) g₀.toMetric x)
        (metricRm04At (I := I3) g₀.toMetric x)
      rw [sub_add_cancel] at htri
      exact htri.trans (add_le_add hdiff_rm le_rfl |>.trans_eq (add_comm _ _))
    have hMx_lower : Nx - M_const * η ≤ Mx := by
      have htri := sqrt_normSq0S_add_le g₀.toMetric x 4
        (metricRm04At (I := I3) g₀.toMetric x - metricRm04At (I := I3) (gSeq n).toMetric x)
        (metricRm04At (I := I3) (gSeq n).toMetric x)
      rw [sub_add_cancel] at htri
      have hneg : Real.sqrt (normSq0S (I := I3) g₀.toMetric x 4
          (metricRm04At (I := I3) g₀.toMetric x - metricRm04At (I := I3) (gSeq n).toMetric x)) =
          Real.sqrt (normSq0S (I := I3) g₀.toMetric x 4
          (metricRm04At (I := I3) (gSeq n).toMetric x - metricRm04At (I := I3) g₀.toMetric x)) := by
        rw [← neg_sub, normSq0S_neg]
      rw [hneg] at htri
      linarith
    have hL2_sq : Real.sqrt (L ^ 4) = L ^ 2 := by
      rw [show (L : ℝ) ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    have hHx_upper : Hx ≤ L ^ 2 * Mx := by
      have h := sqrt_normSq0S_le_of_metric_equiv g₀.toMetric (gSeq n).toMetric x 4 hL1
        (hequiv.2 x (Set.mem_univ x)) (metricRm04At (I := I3) (gSeq n).toMetric x)
      rwa [hL2_sq] at h
    have hHx_lower : L⁻¹ ^ 2 * Mx ≤ Hx := by
      have heq_symm := (metricUniformEquivalentOn_symm hequiv).2 x (Set.mem_univ x)
      have h := sqrt_normSq0S_le_of_metric_equiv (gSeq n).toMetric g₀.toMetric x 4 hL1
        heq_symm (metricRm04At (I := I3) (gSeq n).toMetric x)
      rw [hL2_sq] at h
      have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
      rw [inv_pow, inv_mul_le_iff₀ (pow_pos hLpos 2)]
      exact h
    have hMx_le_B : Mx ≤ B + M_const := by
      have : M_const * η ≤ M_const := mul_le_of_le_one_right hMpos.le (by linarith)
      linarith
    have h1 : Hx - Nx ≤ (L ^ 2 - 1) * (B + M_const) + M_const * η := by
      have hL2nn : 0 ≤ L ^ 2 - 1 := by nlinarith [hL1]
      calc Hx - Nx ≤ L ^ 2 * Mx - Nx := by linarith
        _ = (L ^ 2 - 1) * Mx + (Mx - Nx) := by ring
        _ ≤ (L ^ 2 - 1) * (B + M_const) + M_const * η :=
            add_le_add (mul_le_mul_of_nonneg_left hMx_le_B hL2nn) (by linarith)
    have h2 : Nx - Hx ≤ (1 - L⁻¹ ^ 2) * (B + M_const) + M_const * η := by
      have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
      have hL2inv_nn : 0 ≤ 1 - L⁻¹ ^ 2 := by
        have := pow_le_one₀ (n := 2) (inv_nonneg.mpr hLpos.le) (inv_le_one_of_one_le₀ hL1)
        linarith
      calc Nx - Hx ≤ Nx - L⁻¹ ^ 2 * Mx := by linarith
        _ = (1 - L⁻¹ ^ 2) * Mx + (Nx - Mx) := by ring
        _ ≤ (1 - L⁻¹ ^ 2) * (B + M_const) + M_const * η :=
            add_le_add (mul_le_mul_of_nonneg_left hMx_le_B hL2inv_nn) (by linarith)
    have hsum_small : 24 * η * (B + M_const) + M_const * η < ε := by
      have hle : η ≤ ε / (26 * (B + M_const + 1)) := min_le_right _ _
      have hpos : 0 < 26 * (B + M_const + 1) := by positivity
      have hmul : η * (26 * (B + M_const + 1)) ≤ ε := (le_div_iff₀ hpos).mp hle
      nlinarith [hBnn, hMpos, hηpos]
    have hBM_nn : 0 ≤ B + M_const := by linarith
    have hl : -ε < Hx - Nx := by
      have hm := mul_le_mul_of_nonneg_right hL2_inv hBM_nn
      linarith
    have hr : Hx - Nx < ε := by
      have hm := mul_le_mul_of_nonneg_right hL2_sub hBM_nn
      linarith
    have habs : |Hx - Nx| < ε := abs_lt.mpr ⟨hl, hr⟩
    simpa only [Hx, Nx, metricRm04_apply] using habs
  let fₙ : M → ℝ := fun x => Real.sqrt (normSq0S (I := I3) (gSeq n).toMetric x 4
    (metricRm04 (I := I3) (gSeq n).toMetric x))
  have hcontₙ : Continuous fₙ :=
    Real.continuous_sqrt.comp (normSq0S_cont (I := I3) (gSeq n).toMetric
      (metricRm04 (I := I3) (gSeq n).toMetric))
  obtain ⟨xₙ, -, hsupₙ, _⟩ :=
    isCompact_univ.exists_sSup_image_eq_and_ge Set.univ_nonempty hcontₙ.continuousOn
  obtain ⟨x₀, -, hsup₀, _⟩ :=
    isCompact_univ.exists_sSup_image_eq_and_ge Set.univ_nonempty hcont₀.continuousOn
  have hsn : curvMaxMetric (gSeq n) = fₙ xₙ := by simpa [curvMaxMetric, fₙ] using hsupₙ
  have hs0 : curvMaxMetric g₀ = f₀ x₀ := by simpa [curvMaxMetric, f₀] using hsup₀
  have hbddₙ : BddAbove (Set.range fₙ) := by
    simpa [Set.image_univ] using isCompact_univ.bddAbove_image hcontₙ.continuousOn
  have hbdd₀ : BddAbove (Set.range f₀) := by
    simpa [Set.image_univ] using isCompact_univ.bddAbove_image hcont₀.continuousOn
  have h1 : fₙ xₙ < f₀ x₀ + ε := by
    have hx := (abs_lt.mp (hpt xₙ)).2
    have hle : f₀ xₙ ≤ f₀ x₀ := by
      rw [← hsup₀, Set.image_univ]
      exact le_csSup hbdd₀ (Set.mem_range_self xₙ)
    linarith
  have h2 : f₀ x₀ < fₙ xₙ + ε := by
    have hx := (abs_lt.mp (hpt x₀)).1
    have hle : fₙ x₀ ≤ fₙ xₙ := by
      rw [← hsupₙ, Set.image_univ]
      exact le_csSup hbddₙ (Set.mem_range_self x₀)
    linarith
  change |curvMaxMetric (gSeq n) - curvMaxMetric g₀| < ε
  rw [hsn, hs0, abs_lt]
  exact ⟨by linarith, by linarith⟩

end CurvMaxContinuity

section ShortTimeDependence

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]

/-- Uniform curvature derivative bounds along a sequence of metrics converging to `g₀` in
`Met I3 M`. -/
private theorem initial_curvDerivNorm_bounds_of_tendsto [Nonempty M]
    {gSeq : ℕ → Met I3 M} {g₀ : Met I3 M}
    (hg : Tendsto gSeq atTop (𝓝 g₀)) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ x : M,
      curvDerivNorm (I := I3) j (gSeq n).toMetric x ≤ C := by
  have : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) one_le_omega_enat
  have : SigmaCompactSpace M := inferInstance
  have : BoundarylessManifold I3 M := inferInstance
  have hconv : MetricCInfConvergenceOn (I := I3) Set.univ (fun n => (gSeq n).toMetric)
      g₀.toMetric g₀.toMetric :=
    (Met.tendsto_atTop_iff_metricCInfConvergenceOn_univ g₀.toMetric).mp hg
  choose P _hPpos hPb using fun s : ℕ =>
    exists_pos_bound_iterCov_on_compact (I := I3) g₀.toMetric (metricRm04 (I := I3) g₀.toMetric)
      s isCompact_univ
  let A : ℝ := (Finset.range (j + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos j)⟩ P
  obtain ⟨C, hCpos, hbound⟩ :=
    exists_pos_bound_intrinsic_curvature_derivative_of_metric_error (I := I3) (M := M)
      j (1 / 2) A (by norm_num)
  obtain ⟨N, hN⟩ := hconv (j + 2) (1 / 2) (by norm_num)
  refine ⟨C, hCpos, eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩⟩
  have hjet : ∀ s ≤ j + 2,
      metricDerivNorm (I := I3) s (gSeq n).toMetric g₀.toMetric g₀.toMetric x ≤ 1 / 2 := by
    intro s hs
    exact (derivNorm_le_sup isCompact_univ hs _ g₀.toMetric g₀.toMetric (Set.mem_univ x)).trans
      (hN n hn).le
  have href : ∀ s ≤ j,
      Real.sqrt (normSq0S (I := I3) g₀.toMetric x (4 + s)
        (iterCov (I := I3) g₀.toMetric 4 (metricRm04 (I := I3) g₀.toMetric) s x)) ≤ A := by
    intro s hs
    exact (hPb s x (Set.mem_univ x)).trans
      (Finset.le_sup' P (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  have hres := hbound g₀.toMetric (gSeq n).toMetric x hjet href
  have hcov : curvDerivNorm (I := I3) j (gSeq n).toMetric x =
      Real.sqrt (normSq0S (I := I3) (gSeq n).toMetric x (4 + j)
        (iterCov (I := I3) (gSeq n).toMetric 4
          (metricRm04 (I := I3) (gSeq n).toMetric) j x)) := by
    have hD : RealTimeInterval := RealTimeInterval.closed 0 1 zero_le_one
    let S : SolutionOn (I := I3) (M := M) hD :=
      { base := { metric := fun _ => (gSeq n).toMetric } }
    have h1 := sqrt_nablaKRm04NormSqIntrinsic_eq_curvDerivNorm (I := I3) S j 0 x
    have h2 : nablaKRm04NormSqIntrinsic (I := I3) S j 0 x =
        normSq0S (I := I3) (gSeq n).toMetric x (4 + j)
          (iterCov (I := I3) (gSeq n).toMetric 4
            (metricRm04 (I := I3) (gSeq n).toMetric) j x) := by
      unfold nablaKRm04NormSqIntrinsic
      rw [nablaKRm_eq_iterCov (I := I3) S 0 j]
      rfl
    rw [← h1, h2]
  rw [hcov]
  exact hres

/-- A limit metric family `g` solving `IsSolutionOn` on `RealTimeInterval.closed 0 T` with
`ContMDiffOn` chart Gram matrix on `Icc 0 T` agrees with any `FlowTo` starting at `g 0`. -/
private theorem closed_limit_eq_flowTo
    {g₀ : SmoothRiemannianMetric I3 M} {T τ₀ : ℝ} (hT : 0 < T) (hTτ₀ : T ≤ τ₀)
    (g : ℝ → SmoothRiemannianMetric I3 M)
    (hg0 : g 0 = g₀)
    (hsol : IsSolutionOn (I := I3)
      ({ base := { metric := g } } :
        SolutionOn (I := I3) (M := M) (RealTimeInterval.closed 0 T hT.le)))
    (hgram : ∀ (x : M) (i j : Fin (Module.finrank ℝ E3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I3) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I3) (g p.1) x p.2 i j)
        (Set.Icc 0 T ×ˢ (trivializationAt E3 (TangentSpace I3) x).baseSet))
    (F₀ : FlowTo (I := I3) (M := M) g₀ τ₀) :
    ∀ t ∈ Set.Ico 0 T, g t = F₀.S.base.metric t := by
  have : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) one_le_omega_enat
  have : SigmaCompactSpace M := inferInstance
  have : BoundarylessManifold I3 M := inferInstance
  let S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closed 0 T hT.le) :=
    { base := { metric := g } }
  have hinterior : ∀ t ∈ Set.Ioo 0 T, ∀ (x : M) (v w : TangentSpace I3 x),
      HasDerivWithinAt (fun s : ℝ => (g s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I3) (g t) x v w) (Set.Ici 0) t := by
    intro t ht x v w
    have hval : S.ricciAt t x (vec2 v w) = ricciTensor (I := I3) (g t) x v w :=
      metricRicciAt_apply_eq_ricciTensor (g t) x v w
    have h := metricDerivAt (I := I3) S hsol ⟨t, ht⟩ x v w
    rw [hval] at h
    exact h.hasDerivWithinAt
  have hpde : ∀ t ∈ Set.Ico 0 T, ∀ (x : M) (v w : TangentSpace I3 x),
      HasDerivWithinAt (fun s : ℝ => (g s).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := I3) (g t) x v w) (Set.Ici 0) t := by
    intro t ht x v w
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · have hcont : ContinuousWithinAt (fun s : ℝ => (g s).inner x v w) (Set.Ici 0) 0 := by
        have hc := hsol.smoothMetric.coeff_cont x v w
        have hIco : Set.Icc 0 T ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
          Icc_mem_nhdsGE hT
        exact (hc.continuousWithinAt ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin hIco
      have hric_cont : ContinuousWithinAt
          (fun s : ℝ => (-2 : ℝ) * ricciTensor (I := I3) (g s) x v w) (Set.Ici 0) 0 := by
        have hrc : ContinuousOn (fun s : ℝ => ricciTensor (I := I3) (g s) x v w)
            (Set.Icc 0 T) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hev := hsol.ricciCont.eval_continuous
            (P := {s : ℝ // s ∈ Set.Icc 0 T}) (τ := Subtype.val)
            (b := fun _ => x) continuous_subtype_val (fun p => p.2) continuous_const
            (v := fun i _ => vec2 v w i) (fun _ => continuous_const)
          refine hev.congr fun p => ?_
          change metricRicciAt (g p.1) x (vec2 v w) = ricciTensor (I := I3) (g p.1) x v w
          exact metricRicciAt_apply_eq_ricciTensor (g p.1) x v w
        have hIco : Set.Icc 0 T ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
          Icc_mem_nhdsGE hT
        exact ((hrc.continuousWithinAt ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin hIco).const_mul (-2)
      exact DifferentialGeometry.Analysis.hasDerivWithinAt_Ici_of_continuousWithinAt hT
        hcont hric_cont (fun s hs => (hinterior s hs x v w).mono fun _ hy => hy.1.le)
    · exact hinterior t ⟨hlt, ht.2⟩ x v w
  refine ricci_flow_forward_unique (I := I3) g F₀.S.base.metric hT ?_ ?_ hpde ?_
    (hg0.trans F₀.start.symm)
  · intro x₀ i j
    exact (hgram x₀ i j).mono (Set.prod_mono Set.Ico_subset_Icc_self Subset.rfl)
  · intro x₀ i j
    exact (F₀.joint x₀ i j).mono (Set.prod_mono (Set.Ico_subset_Ico_right hTτ₀) Subset.rfl)
  · intro t ht x v w
    exact F₀.pde t ⟨ht.1, lt_of_lt_of_le ht.2 hTτ₀⟩ x v w

/-- **Short-time continuous dependence in `Met I3 M`**: for every `g₀ : Met I3 M` on a nonempty
compact closed 3-manifold `M`, there exists `δ > 0` depending only on a `C^0` curvature bound
`B` near `g₀` such that whenever `gSeq → g₀` in `Met I3 M`, eventually `δ < maximalTime (gSeq n)`
and `maximalFlowMetric (gSeq n).toMetric t → maximalFlowMetric g₀.toMetric t` in `Met I3 M`
for every `t ∈ [0, δ]`. -/
private theorem short_time_continuous_dependence_seq [Nonempty M]
    (g₀ : Met I3 M) {B : ℝ} (hB : 0 ≤ B)
    (hB₀ : ∀ x : M,
      Real.sqrt (normSq0S (I := I3) g₀.toMetric x 4 (metricRm04 (I := I3) g₀.toMetric x)) ≤ B) :
    let δ : ℝ := compactCurvatureControlTime 3 (B + 1) / 2
    ENNReal.ofReal δ < maximalTime (I := I3) (M := M) g₀.toMetric ∧
      ∀ gSeq : ℕ → Met I3 M, Tendsto gSeq atTop (𝓝 g₀) →
        (∀ᶠ n in atTop, ENNReal.ofReal δ < maximalTime (I := I3) (M := M) (gSeq n).toMetric) ∧
        ∀ t ∈ Set.Icc 0 δ,
          Tendsto (fun n => (⟨maximalFlowMetric (I := I3) (M := M) (gSeq n).toMetric t⟩ :
              Met I3 M))
            atTop (𝓝 ⟨maximalFlowMetric (I := I3) (M := M) g₀.toMetric t⟩) := by
  intro δ
  have : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) one_le_omega_enat
  have : SigmaCompactSpace M := inferInstance
  have : BoundarylessManifold I3 M := inferInstance
  let B₁ : ℝ := B + 1
  have hB₁ : 0 < B₁ := by dsimp [B₁]; positivity
  let T₀ : ℝ := compactCurvatureControlTime 3 B₁
  have hT₀ : 0 < T₀ := compactCurvatureControlTime_pos 3 B₁
  obtain ⟨τ₀, hτ₀_gt, F₀, _⟩ :=
    exists_flowTo_beyond_compactCurvatureControlTime (I := I3) g₀.toMetric e3_finrank B₁
      (fun x => (hB₀ x).trans (by dsimp [B₁]; linarith))
  have hδ : 0 < δ := half_pos hT₀
  have hδT₀ : δ < T₀ := half_lt_self hT₀
  have hflow_of_bound : ∀ g : Met I3 M,
      (∀ x : M, Real.sqrt (normSq0S (I := I3) g.toMetric x 4
        (metricRm04 (I := I3) g.toMetric x)) ≤ B₁) →
      ∃ τ : ℝ, T₀ < τ ∧ ∃ F : FlowTo (I := I3) (M := M) g.toMetric τ,
        ∀ t ∈ Set.Icc 0 T₀, ∀ x : M,
          Real.sqrt (normSq0S (I := I3) (F.S.base.metric t) x 4
            (metricRm04 (I := I3) (F.S.base.metric t) x)) ≤ Real.sqrt (2 * B₁ ^ 2 + 1) :=
    fun g hg => exists_flowTo_beyond_compactCurvatureControlTime (I := I3) g.toMetric
      e3_finrank B₁ hg
  have hT_lt_max : ∀ g : Met I3 M,
      (∀ x : M, Real.sqrt (normSq0S (I := I3) g.toMetric x 4
        (metricRm04 (I := I3) g.toMetric x)) ≤ B₁) →
      ENNReal.ofReal δ < maximalTime (I := I3) (M := M) g.toMetric := by
    intro g hg
    obtain ⟨τ, hτ, F, -⟩ := hflow_of_bound g hg
    have hmem : τ ∈ maximalTimeEnds (I := I3) (M := M) g.toMetric := ⟨F⟩
    have hle : ENNReal.ofReal τ ≤ maximalTime (I := I3) (M := M) g.toMetric :=
      le_sSup (Set.mem_image_of_mem ENNReal.ofReal hmem)
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff F.time_pos).mpr (hδT₀.trans hτ)) hle
  refine ⟨hT_lt_max g₀ (fun x => (hB₀ x).trans (by dsimp [B₁]; linarith)), ?_⟩
  intro gSeq hgSeq
  have hconv : MetricCInfConvergenceOn (I := I3) Set.univ (fun n => (gSeq n).toMetric)
      g₀.toMetric g₀.toMetric :=
    (Met.tendsto_atTop_iff_metricCInfConvergenceOn_univ g₀.toMetric).mp hgSeq
  have hcurv0_ev : ∀ᶠ n in atTop, ∀ x : M,
      Real.sqrt (normSq0S (I := I3) (gSeq n).toMetric x 4
        (metricRm04 (I := I3) (gSeq n).toMetric x)) ≤ B₁ := by
    have hlim_max := (curvMaxMetric_continuous.tendsto g₀).comp hgSeq
    filter_upwards [hlim_max.eventually (Iio_mem_nhds (by
      have hle : curvMaxMetric g₀ ≤ B := by
        rw [curvMaxMetric]
        refine Real.sSup_le ?_ hB
        rintro r ⟨x, rfl⟩
        exact hB₀ x
      change curvMaxMetric g₀ < B + 1
      linarith))] with n hn x
    have hcontₙ : Continuous fun y : M =>
        Real.sqrt (normSq0S (I := I3) (gSeq n).toMetric y 4
          (metricRm04 (I := I3) (gSeq n).toMetric y)) :=
      Real.continuous_sqrt.comp (normSq0S_cont (I := I3) (gSeq n).toMetric
        (metricRm04 (I := I3) (gSeq n).toMetric))
    have hbdd : BddAbove (Set.range fun y : M =>
        Real.sqrt (normSq0S (I := I3) (gSeq n).toMetric y 4
          (metricRm04 (I := I3) (gSeq n).toMetric y))) := by
      simpa [Set.image_univ] using isCompact_univ.bddAbove_image hcontₙ.continuousOn
    exact (le_csSup hbdd (Set.mem_range_self x)).trans hn.le
  have hmax_ev : ∀ᶠ n in atTop,
      ENNReal.ofReal δ < maximalTime (I := I3) (M := M) (gSeq n).toMetric :=
    hcurv0_ev.mono fun n hn => hT_lt_max (gSeq n) hn
  refine ⟨hmax_ev, fun t ht => ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hcurv0_ev
  let gTail : ℕ → Met I3 M := fun k => gSeq (k + N₀)
  have hgTail : Tendsto gTail atTop (𝓝 g₀) :=
    hgSeq.comp (tendsto_add_atTop_nat N₀)
  have hflowTail := fun k : ℕ => hflow_of_bound (gTail k) (hN₀ (k + N₀) (Nat.le_add_left N₀ k))
  choose τTail hτTail FTail hcurvTail using hflowTail
  let D : RealTimeInterval := RealTimeInterval.closed 0 T₀ hT₀.le
  let STail : ℕ → SolutionOn (I := I3) (M := M) D := fun k =>
    (FTail k).S.timeRestrict D
  have hSTail : ∀ k, IsSolutionOn (I := I3) (STail k) := fun k =>
    isSolutionOn_timeRestrict (FTail k).isSolution
      (fun s hs => ⟨hs.1, hs.2.trans_lt (hτTail k)⟩)
      (fun s hs => ⟨hs.1, hs.2.trans (hτTail k)⟩)
  have hgramTail : ∀ k (x : M) (i j : Fin (Module.finrank ℝ E3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I3) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I3) ((STail k).base.metric p.1) x p.2 i j)
        (Set.Icc 0 T₀ ×ˢ (trivializationAt E3 (TangentSpace I3) x).baseSet) := by
    intro k x i j
    exact ((FTail k).joint x i j).mono
      (Set.prod_mono (Set.Icc_subset_Ico_right (hτTail k)) Subset.rfl)
  have hcurv_all : ∀ K : Set M, IsCompact K → ∀ q : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ s ∈ Set.Icc 0 T₀, ∀ x ∈ K,
        curvDerivNorm (I := I3) q ((STail k).base.metric s) x ≤ C := by
    intro _K _hK q
    choose C0 hC0pos hC0_ev using fun j : ℕ => initial_curvDerivNorm_bounds_of_tendsto hgTail j
    have hev_init : ∀ᶠ k in atTop, ∀ j, 1 ≤ j → j ≤ q → ∀ x : M,
        nablaKRm04NormSqIntrinsic (I := I3) (STail k) j 0 x ≤ C0 j ^ 2 := by
      have hfin : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (q + 1), ∀ x : M,
          curvDerivNorm (I := I3) j (gTail k).toMetric x ≤ C0 j := by
        rw [eventually_all_finset]
        exact fun j _ => hC0_ev j
      filter_upwards [hfin] with k hk j _ hjq x
      have hkj := hk j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjq)) x
      have hstart : (STail k).base.metric 0 = (gTail k).toMetric := (FTail k).start
      rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNorm_sq]
      change curvDerivNorm (I := I3) j ((STail k).base.metric 0) x ^ 2 ≤ C0 j ^ 2
      rw [hstart]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hkj 2
    obtain ⟨B_shi, hB_shi, hshi_bound⟩ :=
      exists_uniform_initial_curvature_derivative_bound_on_compact_ball_of_open_regular_interval
        (I := I3) q T₀ 1 (2 * B₁ ^ 2 + 1) one_pos (fun j => C0 j ^ 2) (fun j _ _ => sq_nonneg _)
    refine ⟨Real.sqrt B_shi, Real.sqrt_nonneg _, ?_⟩
    filter_upwards [hev_init] with k hk s hs x _hx
    have hcomp : IsCompact {y : M |
        riemannianEDistOf (I := I3) ((STail k).base.metric 0) x y ≤ ENNReal.ofReal 1} :=
      (isClosed_le (Geometry.Riemannian.continuous_riemannianEDist _ x) continuous_const).isCompact
    have hu : ∀ u ∈ Set.Icc 0 T₀, ∀ y : M,
        riemannianEDistOf (I := I3) ((STail k).base.metric 0) x y ≤ ENNReal.ofReal 1 →
        nablaKRm04NormSqIntrinsic (I := I3) (STail k) 0 u y ≤ 2 * B₁ ^ 2 + 1 := by
      intro u hu y _hy
      rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNorm_sq]
      have hcu := hcurvTail k u hu y
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcu 2
      have hB1nn : 0 ≤ 2 * B₁ ^ 2 + 1 := by dsimp [B₁]; positivity
      rw [Real.sq_sqrt (normSq0S_nonneg _ y 4 _), Real.sq_sqrt hB1nn] at hsq
      change Real.sqrt (normSq0S (I := I3) ((STail k).base.metric u) y 4
        (metricRm04 (I := I3) ((STail k).base.metric u) y)) ^ 2 ≤ 2 * B₁ ^ 2 + 1
      rw [Real.sq_sqrt (normSq0S_nonneg _ y 4 _)]
      exact hsq
    have hinit_k : ∀ j, 1 ≤ j → j ≤ q → ∀ y : M,
        riemannianEDistOf (I := I3) ((STail k).base.metric 0) x y ≤ ENNReal.ofReal 1 →
        nablaKRm04NormSqIntrinsic (I := I3) (STail k) j 0 y ≤ C0 j ^ 2 :=
      fun j hj1 hjq y _ => hk j hj1 hjq y
    have hres := hshi_bound M D (STail k) T₀ hT₀ le_rfl (hSTail k) Subset.rfl Subset.rfl
      (hgramTail k) x hcomp hu hinit_k q le_rfl s hs x
      (by rw [riemannianEDistOf_self]; exact zero_le)
    rw [← sqrt_nablaKRm04NormSqIntrinsic_eq_curvDerivNorm (I := I3) (STail k) q s x]
    exact Real.sqrt_le_sqrt hres
  have hTail_conv :
      Tendsto (fun k => (⟨maximalFlowMetric (I := I3) (M := M) (gTail k).toMetric t⟩ :
          Met I3 M))
        atTop (𝓝 ⟨maximalFlowMetric (I := I3) (M := M) g₀.toMetric t⟩) := by
    refine met_tendsto_of_subseq fun σ hσ => ?_
    have hinit_sub : MetricCInfConvergenceOnCompacts (I := I3)
        (fun i => (STail (σ i)).base.metric 0) g₀.toMetric g₀.toMetric := by
      intro K _hK p ε hε
      have hp := (Met.tendsto_iff_metricDerivNormSupOn g₀.toMetric).mp hgTail K _hK p
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hp ε hε
      refine ⟨N₁, fun i hi => ?_⟩
      have h := hN₁ (σ i) (hi.trans (hσ.id_le i))
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (metricDerivNormSupOn_nonneg K p _ g₀.toMetric g₀.toMetric)] at h
      have hst : (STail (σ i)).base.metric 0 = (gTail (σ i)).toMetric := (FTail (σ i)).start
      dsimp only
      rw [hst]
      exact h
    have hcurv_sub : ∀ K : Set M, IsCompact K → ∀ q : ℕ,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ s ∈ Set.Icc 0 T₀, ∀ x ∈ K,
          curvDerivNorm (I := I3) q ((STail (σ i)).base.metric s) x ≤ C := by
      intro K hK q
      obtain ⟨C, hC, hev⟩ := hcurv_all K hK q
      exact ⟨C, hC, hσ.tendsto_atTop.eventually hev⟩
    obtain ⟨ρ, hρ, gLim, hgLim0, hLimSol, hLimGram, hLimConv⟩ :=
      exists_solution_subsequence_on_closed_interval_of_initial_convergence
        (fun i => STail (σ i)) (fun i => hSTail (σ i)) g₀.toMetric hT₀
        Subset.rfl Subset.rfl (fun i => hgramTail (σ i)) hinit_sub hcurv_sub
    have hagree := closed_limit_eq_flowTo hT₀ hτ₀_gt.le gLim hgLim0 hLimSol hLimGram F₀
    have ht_eq : gLim t = maximalFlowMetric (I := I3) (M := M) g₀.toMetric t := by
      have htIco : t ∈ Set.Ico 0 T₀ := ⟨ht.1, ht.2.trans_lt hδT₀⟩
      rw [hagree t htIco,
        maximalFlowMetric_eq_flow g₀.toMetric F₀ ht.1 (ht.2.trans_lt (hδT₀.trans hτ₀_gt))]
      rfl
    refine ⟨ρ, hρ, ?_⟩
    rw [Met.tendsto_iff_metricDerivNormSupOn_univ g₀.toMetric]
    intro p
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hLimConv Set.univ isCompact_univ p ε hε
    refine ⟨N₁, fun i hi => ?_⟩
    have hstep := hN₁ i hi t ⟨ht.1, ht.2.trans hδT₀.le⟩
    have hmeq : maximalFlowMetric (I := I3) (M := M) (gTail (σ (ρ i))).toMetric t =
        (STail (σ (ρ i))).base.metric t :=
      maximalFlowMetric_eq_flow (gTail (σ (ρ i))).toMetric (FTail (σ (ρ i)))
        ht.1 (ht.2.trans_lt (hδT₀.trans (hτTail (σ (ρ i)))))
    dsimp only
    rw [hmeq, ← ht_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (metricDerivNormSupOn_nonneg Set.univ p _ (gLim t) g₀.toMetric)]
    exact hstep
  exact (tendsto_add_atTop_iff_nat N₀).mp hTail_conv

end ShortTimeDependence

section Concatenation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]

/-- Shifted forward uniqueness: a `FlowTo` starting at `maximalFlowMetric g₀ t₁` agrees with any
`FlowTo` starting at `g₀` after time `t₁`. -/
private theorem flowTo_shift_agree
    {g₀ : SmoothRiemannianMetric I3 M} {T₁ T₂ t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁T₁ : t₁ < T₁)
    (F₁ : FlowTo (I := I3) (M := M) g₀ T₁)
    (F₂ : FlowTo (I := I3) (M := M) (F₁.S.base.metric t₁) T₂) :
    ∀ s ∈ Set.Ico 0 (min (T₁ - t₁) T₂),
      F₁.S.base.metric (t₁ + s) = F₂.S.base.metric s := by
  have : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) one_le_omega_enat
  have hb : 0 < min (T₁ - t₁) T₂ := lt_min (sub_pos.mpr ht₁T₁) F₂.time_pos
  have hshift : ContMDiff (𝓘(ℝ, ℝ).prod I3) (𝓘(ℝ, ℝ).prod I3) ∞
      (fun p : ℝ × M => ((t₁ + p.1, p.2) : ℝ × M)) :=
    (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
  refine ricci_flow_forward_unique (I := I3) (fun s => F₁.S.base.metric (t₁ + s))
    F₂.S.base.metric hb ?_ ?_ ?_ ?_ ((congrArg F₁.S.base.metric (add_zero t₁)).trans F₂.start.symm)
  · intro x₀ i j
    have hmaps : Set.MapsTo (fun p : ℝ × M => ((t₁ + p.1, p.2) : ℝ × M))
        (Set.Ico 0 (min (T₁ - t₁) T₂) ×ˢ (trivializationAt E3 (TangentSpace I3) x₀).baseSet)
        (Set.Ico 0 T₁ ×ˢ (trivializationAt E3 (TangentSpace I3) x₀).baseSet) := by
      intro p hp
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2, min_le_left (T₁ - t₁) T₂]⟩, hp.2⟩
    exact (F₁.joint x₀ i j).comp hshift.contMDiffOn hmaps
  · intro x₀ i j
    exact (F₂.joint x₀ i j).mono (Set.prod_mono (Set.Ico_subset_Ico_right (min_le_right _ _))
      Subset.rfl)
  · intro s hs x v w
    have hs1 : t₁ + s ∈ Set.Ico 0 T₁ :=
      ⟨by linarith [hs.1], by linarith [hs.2, min_le_left (T₁ - t₁) T₂]⟩
    have hd := F₁.pde (t₁ + s) hs1 x v w
    have haff : HasDerivWithinAt (fun u : ℝ => t₁ + u) 1 (Set.Ici 0) s :=
      (hasDerivWithinAt_id s (Set.Ici 0)).const_add t₁
    have hmaps : Set.MapsTo (fun u : ℝ => t₁ + u) (Set.Ici 0) (Set.Ici 0) :=
      fun u hu => add_nonneg ht₁ hu
    simpa [Function.comp_def, mul_one] using hd.comp s haff hmaps
  · intro s hs x v w
    exact F₂.pde s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩ x v w

/-- Semigroup property for `maximalTime`: if `0 ≤ t₁ < maximalTime g₀` and
`ENNReal.ofReal δ < maximalTime (maximalFlowMetric g₀ t₁)`, then
`ENNReal.ofReal (t₁ + δ) < maximalTime g₀` and `maximalFlowMetric` satisfies the semigroup law
on `[0, δ]`. -/
private theorem maximalTime_add_lt_and_flow_eq
    (g₀ : SmoothRiemannianMetric I3 M) {t₁ δ : ℝ}
    (ht₁ : 0 ≤ t₁) (hδ : 0 < δ)
    (ht₁T : ENNReal.ofReal t₁ < maximalTime (I := I3) (M := M) g₀)
    (hδT : ENNReal.ofReal δ <
      maximalTime (I := I3) (M := M) (maximalFlowMetric (I := I3) (M := M) g₀ t₁)) :
    ENNReal.ofReal (t₁ + δ) < maximalTime (I := I3) (M := M) g₀ ∧
      ∀ s ∈ Set.Icc 0 δ,
        maximalFlowMetric (I := I3) (M := M) g₀ (t₁ + s) =
          maximalFlowMetric (I := I3) (M := M)
            (maximalFlowMetric (I := I3) (M := M) g₀ t₁) s := by
  have : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) one_le_omega_enat
  have : SigmaCompactSpace M := inferInstance
  have : BoundarylessManifold I3 M := inferInstance
  obtain ⟨T₂, hδT₂, ⟨F₂⟩⟩ := exists_flowTo_gt_of_lt_maximalTime
    (I := I3) (M := M) (maximalFlowMetric (I := I3) (M := M) g₀ t₁) hδT
  have hT_ge : ENNReal.ofReal (t₁ + T₂) ≤ maximalTime (I := I3) (M := M) g₀ := by
    by_contra hlt
    rw [not_le] at hlt
    have hfin : maximalTime (I := I3) (M := M) g₀ < ⊤ := lt_of_lt_of_le hlt le_top
    obtain ⟨P, hmax⟩ := exists_flowTo_at_maximalTime_of_lt_top (I := I3) (M := M) g₀ hfin
    let Tmax := (maximalTime (I := I3) (M := M) g₀).toReal
    have hTmax_lt : Tmax < t₁ + T₂ := by
      have h1 : ENNReal.ofReal Tmax = maximalTime (I := I3) (M := M) g₀ :=
        ENNReal.ofReal_toReal hfin.ne
      rw [← h1] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ht₁ F₂.time_pos)).mp hlt
    have ht₁_lt_Tmax : t₁ < Tmax := by
      rw [← ENNReal.ofReal_lt_iff_lt_toReal ht₁ hfin.ne]
      exact ht₁T
    have hP_t₁ : P.S.base.metric t₁ = maximalFlowMetric (I := I3) (M := M) g₀ t₁ :=
      (maximalFlowMetric_eq_flow g₀ P ht₁ ht₁_lt_Tmax).symm
    let F₂' : FlowTo (I := I3) (M := M) (P.S.base.metric t₁) T₂ :=
      { F₂ with start := F₂.start.trans hP_t₁.symm }
    have hagree : ∀ s ∈ Set.Ico t₁ Tmax, F₂'.S.base.metric (s - t₁) = P.S.base.metric s := by
      intro s hs
      have hsh := flowTo_shift_agree ht₁ ht₁_lt_Tmax P F₂' (s - t₁)
        ⟨sub_nonneg.mpr hs.1, lt_min (sub_lt_sub_right hs.2 t₁)
          (by linarith [hs.2, hTmax_lt])⟩
      simpa [add_sub_cancel] using hsh.symm
    obtain ⟨ε, hε, g_ext, hg_agree, hg_sm, hg_cont, hg_pde⟩ :=
      extend_construction_of_restart (I := I3) P.S.base.metric
        (ricciFlowPDE_Ici_of_solution P.isSolution)
        (fun x₀ i j => (P.joint x₀ i j).mono (Set.prod_mono Set.Ioo_subset_Ico_self Subset.rfl))
        (fun x₀ i j => (P.joint x₀ i j).continuousOn)
        ht₁ ht₁_lt_Tmax hTmax_lt F₂'.S.base.metric
        (fun x₀ i j => (F₂'.joint x₀ i j).mono (Set.prod_mono Set.Ioo_subset_Ico_self Subset.rfl))
        (fun x₀ i j => (F₂'.joint x₀ i j).continuousOn)
        F₂'.pde hagree
    have hwide : 0 < Tmax + ε := add_pos P.time_pos hε
    let Shat : SolutionOn (I := I3) (M := M)
        (RealTimeInterval.closedOpen 0 (Tmax + ε) hwide) :=
      { base := { metric := g_ext } }
    have hShat : IsSolutionOn (I := I3) Shat :=
      isSolutionOn_of_metric_extension hwide P.time_pos g_ext P.S P.isSolution hg_agree
        hg_sm hg_cont hg_pde
    have hext : extendsPastTerminalTime (I := I3) P.time_pos P.S := by
      refine ⟨ε, hε, hwide, Shat, hShat, fun s hs => ?_⟩
      have hmeq : P.S.family.metric s = Shat.family.metric s := (hg_agree s hs.2).symm
      refine ⟨hmeq, ?_, ?_⟩
      · change leviCivitaConnection (I := I3) (P.S.family.metric s) =
          leviCivitaConnection (I := I3) (Shat.family.metric s)
        exact congrArg (fun g => leviCivitaConnection (I := I3) g) hmeq
      · change metricRicci (I := I3) (M := M) (P.S.family.metric s) =
          metricRicci (I := I3) (M := M) (Shat.family.metric s)
        exact congrArg (fun g => metricRicci (I := I3) (M := M) g) hmeq
    exact hmax hext
  have hlt_main : ENNReal.ofReal (t₁ + δ) < maximalTime (I := I3) (M := M) g₀ :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hT_ge
  refine ⟨hlt_main, fun s hs => ?_⟩
  have hts_lt : ENNReal.ofReal (t₁ + s) < maximalTime (I := I3) (M := M) g₀ :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [hs.2])) hlt_main
  obtain ⟨T₁, hT₁_gt, ⟨F₁⟩⟩ := exists_flowTo_gt_of_lt_maximalTime (I := I3) (M := M) g₀ hts_lt
  have ht₁T₁ : t₁ < T₁ := by linarith [hs.1, hT₁_gt]
  have hF₁_t₁ : F₁.S.base.metric t₁ = maximalFlowMetric (I := I3) (M := M) g₀ t₁ :=
    (maximalFlowMetric_eq_flow g₀ F₁ ht₁ ht₁T₁).symm
  let F₂' : FlowTo (I := I3) (M := M) (F₁.S.base.metric t₁) T₂ :=
    { F₂ with start := F₂.start.trans hF₁_t₁.symm }
  have hs_min : s ∈ Set.Ico 0 (min (T₁ - t₁) T₂) :=
    ⟨hs.1, lt_min (by linarith [hT₁_gt]) (lt_of_le_of_lt hs.2 hδT₂)⟩
  have hagree := flowTo_shift_agree ht₁ ht₁T₁ F₁ F₂' s hs_min
  rw [maximalFlowMetric_eq_flow g₀ F₁ (by linarith [hs.1]) hT₁_gt,
    maximalFlowMetric_eq_flow (maximalFlowMetric (I := I3) (M := M) g₀ t₁) F₂ hs.1
      (lt_of_le_of_lt hs.2 hδT₂)]
  exact hagree

end Concatenation

section MainProof

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M]

/-- Chaining short-time continuous dependence along `[0, v]` on a nonempty compact closed
3-manifold `M`. -/
private theorem regular_slab_seq_nonempty [Nonempty M]
    (g₀ : Met I3 M) {v : ℝ} (hv : 0 ≤ v)
    (hT : ENNReal.ofReal v < maximalTime (I := I3) (M := M) g₀.toMetric) :
    ∀ gSeq : ℕ → Met I3 M, Tendsto gSeq atTop (𝓝 g₀) →
      (∀ᶠ n in atTop, ENNReal.ofReal v < maximalTime (I := I3) (M := M) (gSeq n).toMetric) ∧
      ∀ u ∈ Set.Icc 0 v,
        Tendsto (fun n => (⟨maximalFlowMetric (I := I3) (M := M) (gSeq n).toMetric u⟩ :
            Met I3 M))
          atTop (𝓝 ⟨maximalFlowMetric (I := I3) (M := M) g₀.toMetric u⟩) := by
  have : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) one_le_omega_enat
  have : SigmaCompactSpace M := inferInstance
  have : BoundarylessManifold I3 M := inferInstance
  intro gSeq hgSeq
  have hcont_curv := continuousOn_curvatureMax_slab (M := M) g₀ (a := 0) (b := v) le_rfl hT
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont_curv
  let B₀ : ℝ := max B 0
  have hB₀nn : 0 ≤ B₀ := le_max_right _ _
  let δ : ℝ := compactCurvatureControlTime 3 (B₀ + 1) / 2
  have hδ : 0 < δ := half_pos (compactCurvatureControlTime_pos 3 (B₀ + 1))
  obtain ⟨N, hN⟩ := exists_nat_gt (v / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have : v / δ < 0 := by simpa using hN
    linarith [div_nonneg hv hδ.le]
  let h : ℝ := v / (N : ℝ)
  have hh_nn : 0 ≤ h := div_nonneg hv (Nat.cast_nonneg N)
  have hh_le_δ : h ≤ δ := by
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [div_le_iff₀ hNposR]
    have hlt := (div_lt_iff₀ hδ).mp hN
    linarith
  have hstep : ∀ k : ℕ, k ≤ N →
      ∀ gSeq : ℕ → Met I3 M, Tendsto gSeq atTop (𝓝 g₀) →
        (∀ᶠ n in atTop, ENNReal.ofReal ((k : ℝ) * h) <
          maximalTime (I := I3) (M := M) (gSeq n).toMetric) ∧
        ∀ u ∈ Set.Icc 0 ((k : ℝ) * h),
          Tendsto (fun n => (⟨maximalFlowMetric (I := I3) (M := M) (gSeq n).toMetric u⟩ :
              Met I3 M))
            atTop (𝓝 ⟨maximalFlowMetric (I := I3) (M := M) g₀.toMetric u⟩) := by
    intro k
    induction k with
    | zero =>
      intro _hk gSeq hgSeq
      simp only [Nat.cast_zero, zero_mul]
      refine ⟨Eventually.of_forall fun n => ?_, fun u hu => ?_⟩
      · simpa using maximalTime_pos (I := I3) (M := M) (gSeq n).toMetric
      · have hu0 : u = 0 := le_antisymm hu.2 hu.1
        subst hu0
        simpa [maximalFlowMetric_zero] using hgSeq
    | succ k ih =>
      intro hkN gSeq hgSeq
      have hkN' : k ≤ N := Nat.le_of_succ_le hkN
      obtain ⟨hmax_k, hconv_k⟩ := ih hkN' gSeq hgSeq
      let t_k : ℝ := (k : ℝ) * h
      have htk_nn : 0 ≤ t_k := mul_nonneg (Nat.cast_nonneg k) hh_nn
      have htk_le_v : t_k ≤ v := by
        have hkNR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN'
        calc t_k = (k : ℝ) * (v / (N : ℝ)) := rfl
          _ ≤ (N : ℝ) * (v / (N : ℝ)) := mul_le_mul_of_nonneg_right hkNR hh_nn
          _ = v := mul_div_cancel₀ v (Nat.cast_pos.mpr hNpos).ne'
      have htk_lt_T : ENNReal.ofReal t_k < maximalTime (I := I3) (M := M) g₀.toMetric :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal htk_le_v) hT
      let g_k : Met I3 M := ⟨maximalFlowMetric (I := I3) (M := M) g₀.toMetric t_k⟩
      have hB_gk : ∀ x : M,
          Real.sqrt (normSq0S (I := I3) g_k.toMetric x 4 (metricRm04 (I := I3) g_k.toMetric x)) ≤
            B₀ := by
        intro x
        have hx1 : curvatureNormAt (I := I3) (M := M) g₀.toMetric t_k x ≤
            curvatureMax (I := I3) (M := M) g₀.toMetric t_k :=
          curvatureNormAt_le_curvatureMax g₀.toMetric t_k x
        have hx2 : curvatureMax (I := I3) (M := M) g₀.toMetric t_k ≤ B :=
          hB ⟨t_k, ⟨htk_nn, htk_le_v⟩, rfl⟩
        exact hx1.trans (hx2.trans (le_max_left B 0))
      obtain ⟨hδ_g0, hshort⟩ :=
        short_time_continuous_dependence_seq g_k hB₀nn hB_gk
      have hseq_k : Tendsto (fun n => (⟨maximalFlowMetric (I := I3) (M := M)
          (gSeq n).toMetric t_k⟩ : Met I3 M)) atTop (𝓝 g_k) :=
        hconv_k t_k ⟨htk_nn, le_rfl⟩
      obtain ⟨hδ_ev, hshort_flow⟩ := hshort _ hseq_k
      have hsucc_eq : ((k + 1 : ℕ) : ℝ) * h = t_k + h := by push_cast; ring
      have hmax_succ : ∀ᶠ n in atTop,
          ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * h) <
            maximalTime (I := I3) (M := M) (gSeq n).toMetric := by
        filter_upwards [hmax_k, hδ_ev] with n hkn hδn
        have hcat := maximalTime_add_lt_and_flow_eq (gSeq n).toMetric htk_nn hδ hkn hδn
        rw [hsucc_eq]
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [hh_le_δ])) hcat.1
      refine ⟨hmax_succ, fun u hu => ?_⟩
      by_cases hu_k : u ≤ t_k
      · exact hconv_k u ⟨hu.1, hu_k⟩
      · rw [not_le] at hu_k
        let s : ℝ := u - t_k
        have hs_mem : s ∈ Set.Icc 0 δ := ⟨by linarith, by linarith [hu.2, hsucc_eq, hh_le_δ]⟩
        have hflow_g0 : maximalFlowMetric (I := I3) (M := M) g₀.toMetric u =
            maximalFlowMetric (I := I3) (M := M) g_k.toMetric s := by
          have hcat := maximalTime_add_lt_and_flow_eq g₀.toMetric htk_nn hδ htk_lt_T hδ_g0
          simpa [s, add_sub_cancel] using hcat.2 s hs_mem
        have hflow_ev : ∀ᶠ n in atTop,
            (⟨maximalFlowMetric (I := I3) (M := M) (gSeq n).toMetric u⟩ : Met I3 M) =
              ⟨maximalFlowMetric (I := I3) (M := M)
                (maximalFlowMetric (I := I3) (M := M) (gSeq n).toMetric t_k) s⟩ := by
          filter_upwards [hmax_k, hδ_ev] with n hkn hδn
          have hcat := maximalTime_add_lt_and_flow_eq (gSeq n).toMetric htk_nn hδ hkn hδn
          ext x v w
          have heq := hcat.2 s hs_mem
          have hu_eq : t_k + s = u := by dsimp [s]; ring
          rw [hu_eq] at heq
          rw [heq]
        have hlim := hshort_flow s hs_mem
        rw [← hflow_g0] at hlim
        exact hlim.congr' (hflow_ev.mono fun n hn => hn.symm)
  obtain ⟨hmax_N, hconv_N⟩ := hstep N le_rfl gSeq hgSeq
  have hNv : ((N : ℕ) : ℝ) * h = v := mul_div_cancel₀ v (Nat.cast_pos.mpr hNpos).ne'
  rw [hNv] at hmax_N hconv_N
  exact ⟨hmax_N, hconv_N⟩

/-- **Main Local Smooth Dependence Theorem**: `SmoothDependenceRegularSlab M` holds
unconditionally for every closed smooth 3-manifold `M : Type u` (`paper/generic-type-i.tex`,
Section 3, lines 498--516).  Uses standard axioms only. -/
theorem smoothDependenceRegularSlab
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M] :
    SmoothDependenceRegularSlab M := by
  have : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) one_le_omega_enat
  intro g₀ v hv hT
  by_cases hne : Nonempty M
  · have hopen : IsOpen
        {g : Met I3 M | ENNReal.ofReal v < maximalTime (I := I3) (M := M) g.toMetric} :=
      isOpen_of_seq_eventually_mem fun g hg u hu =>
        (regular_slab_seq_nonempty g hv hg u hu).1
    refine ⟨{g : Met I3 M | ENNReal.ofReal v < maximalTime (I := I3) (M := M) g.toMetric},
      hopen, hT, fun _ hg => hg, fun u hu0 huv => ?_⟩
    refine continuousAt_of_seq fun gSeq hgSeq => ?_
    have hflow := (regular_slab_seq_nonempty g₀ hv hT gSeq hgSeq).2 u ⟨hu0, huv⟩
    have hmax_ev := (regular_slab_seq_nonempty g₀ hv hT gSeq hgSeq).1
    have hcurv := (curvMaxMetric_continuous.tendsto
      ⟨maximalFlowMetric (I := I3) (M := M) g₀.toMetric u⟩).comp hflow
    have huT₀ : ENNReal.ofReal u < maximalTime (I := I3) (M := M) g₀.toMetric :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal huv) hT
    rw [← curvatureMax_eq_curvMaxMetric g₀ hu0 huT₀] at hcurv
    refine hcurv.congr' ?_
    filter_upwards [hmax_ev] with n hn
    have huTn : ENNReal.ofReal u < maximalTime (I := I3) (M := M) (gSeq n).toMetric :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal huv) hn
    exact (curvatureMax_eq_curvMaxMetric (gSeq n) hu0 huTn).symm
  · have hEmpty : IsEmpty M := not_nonempty_iff.mp hne
    have hsub : Subsingleton (Met I3 M) :=
      ⟨fun a b => Met.ext_inner fun x => isEmptyElim x⟩
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ g₀, fun g _ => ?_, fun u _ _ => ?_⟩
    · rw [Subsingleton.elim g g₀]
      exact hT
    · exact (continuous_of_subsingleton _).continuousAt

/-- Unconditional Section 3 `all-horizon-category` theorem (`paper/generic-type-i.tex`,
lines 519--579). -/
theorem allHorizonCategory
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M] :
    AllHorizonCategoryStatement M :=
  allHorizonCategory_of_crit1_smoothDep M (thmCriterionPart1 M) (smoothDependenceRegularSlab M)

/-- Unconditional Theorem `thm:criterion` (all three parts, `paper/generic-type-i.tex`,
lines 332--344). -/
theorem thmCriterion : ThmCriterionStatement.{u} :=
  fun N _ _ _ _ _ =>
    ⟨thmCriterionPart1 N,
      thmCriterionPart2_of_crit1_smoothDep (M := N) (thmCriterionPart1 N)
        (smoothDependenceRegularSlab N),
      thmCriterionPart3_of_crit1_smoothDep (M := N) (thmCriterionPart1 N)
        (smoothDependenceRegularSlab N)⟩

/-- Unconditional equivalence between meagreness and nowhere denseness of Bryant blow-ups
(`paper/generic-type-i.tex`, lines 78--82 and 519--553). -/
theorem thmMainEquivNowhereDense
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M] :
    ThmMainEquivNowhereDenseStatement M :=
  thmMainEquivNowhereDense_of_crit1_smoothDep M (thmCriterionPart1 M)
    (smoothDependenceRegularSlab M)

end MainProof

end GenericTypeI
