/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartBlowupCompactSlab
import RicciFlow.Analysis.Calculus.Compactness.CommonSmoothCylinders

/-! # Concentrating heat limits of rescaled Euclidean families

Step A1 of the parabolic blow-up in Bamler III, arXiv:2009.03243v2, proof of
`Thm_NN_in_limit` (c), l.5317–5325, in its Euclidean form. Let `u n : ℝ → ℝ^m → ℝ`
(forward time `T > 0`) be a family such that on every cylinder `[a, b] × B(0, R)`, `a > 0`,

* `u n` is eventually smooth and all its mixed jets `∂_x^j ∂_T^k` are eventually bounded;
* `∂_T u n - Δ u n → 0` pointwise (an approximate Euclidean heat equation);
* `u n ≥ 0` eventually, pointwise;
* the mass on each closed ball is eventually at most `1 + δ`;
* the family concentrates parabolically at `0`: for each `ε` a `D` with
  `∫_{B̄(0, D√T)} u n(T) ≥ 1 - ε` eventually, for each `T > 0`.

Then (`exists_concentratingHeatLimit_of_rescaled`) a subsequence converges, with all jets,
locally uniformly on `(0, ∞) × ℝ^m` to a concentrating Euclidean heat limit `w`
(`IsConcentratingHeatLimit`), in particular uniformly on closed balls at `T = 1`.

Proof: the proved extraction `exists_common_smooth_cylinder_limits` on the cylinders
`[1/(j+2), j+2] × B̄(0, j+1)`; `w` is the pointwise limit, which agrees with each cylinder limit;
the equation passes to the limit through the first time jet and the second space jet; mass and
concentration pass through uniform convergence on balls; the slab bound is
`slab_bound_of_heat` (the proved Euclidean local maximum principle).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory
open RicciFlow.Analysis.Calculus.Compactness
open scoped Topology ENNReal NNReal ContDiff

namespace RicciFlow.Analysis.Heat.ChartBlowup

variable {m : ℕ}

/-- Every point of `(0, ∞)` and every radius lie in one of the cylinders
`(1/(j+2), j+2) × B(0, j+1)`. -/
theorem exists_cylinder_index {T : ℝ} (hT : 0 < T) (R : ℝ) :
    ∃ j : ℕ, 1 / ((j : ℝ) + 2) < T ∧ T < (j : ℝ) + 2 ∧ R < (j : ℝ) + 1 := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max (max R T) (1 / T))
  have hR := le_max_left R T
  have hT' := le_max_right R T
  have h1 := le_max_left (max R T) (1 / T)
  have h2 := le_max_right (max R T) (1 / T)
  refine ⟨j, ?_, by linarith, by linarith⟩
  have h3 : 1 / T < (j : ℝ) + 2 := by linarith
  rw [div_lt_iff₀ hT] at h3
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_comm T ((j : ℝ) + 2)]

/-- **Euclidean compactness with a concentrating heat limit.** See the module docstring. -/
theorem exists_concentratingHeatLimit_of_rescaled
    (u : ℕ → ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (hsmooth : ∀ a b R : ℝ, 0 < a → a < b → ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (u n)) (Icc a b ×ˢ ball 0 R))
    (hjet : ∀ a b R : ℝ, 0 < a → a < b → ∀ k j : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ T ∈ Icc a b, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
        ‖iteratedFDeriv ℝ j
          (fun y => iteratedDerivWithin k (fun s => u n s y) (Icc a b) T) x‖ ≤ C)
    (heq : ∀ T : ℝ, 0 < T → ∀ x, Tendsto
      (fun n => deriv (fun s => u n s x) T - Laplacian.laplacian (u n T) x) atTop (𝓝 0))
    (hnn : ∀ T : ℝ, 0 < T → ∀ x, ∀ᶠ n in atTop, 0 ≤ u n T x)
    (hmass : ∀ T : ℝ, 0 < T → ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R, ENNReal.ofReal (u n T x) ≤
        ENNReal.ofReal (1 + δ))
    (hconc : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop,
      1 - ENNReal.ofReal ε ≤ ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m))
        (D * Real.sqrt T), ENNReal.ofReal (u n T x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ → EuclideanSpace ℝ (Fin m) → ℝ,
      IsConcentratingHeatLimit m w ∧ ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ R → |u (φ n) 1 y - w 1 y| ≤ δ := by
  set a : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 2) with ha_def
  set b : ℕ → ℝ := fun j => (j : ℝ) + 2 with hb_def
  have ha0 : ∀ j, 0 < a j := fun j => by simp only [ha_def]; positivity
  have hab : ∀ j, a j < b j := fun j => by
    simp only [ha_def, hb_def]
    have h2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    calc 1 / ((j : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      _ < (j : ℝ) + 2 := by linarith
  obtain ⟨φ, uL, hφ, hL⟩ := exists_common_smooth_cylinder_limits a b hab
    (fun j => ball (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 2))
    (fun j => closedBall (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 1))
    (fun _ => isOpen_ball) (fun _ => convex_closedBall _ _) (fun _ => isCompact_closedBall _ _)
    (fun _ => closedBall_subset_ball (by linarith)) (fun _ => u)
    (fun j => hsmooth (a j) (b j) _ (ha0 j) (hab j))
    (fun j k i => by
      obtain ⟨C, hC⟩ := hjet (a j) (b j) ((j : ℝ) + 1) (ha0 j) (hab j) k i
      exact ⟨C.toNNReal, hC.mono fun n hn T hT x hx =>
        (hn T hT x hx).trans (Real.le_coe_toNNReal C)⟩)
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ → EuclideanSpace ℝ (Fin m) → ℝ,
      w = fun T x => limUnder atTop (fun n => u (φ n) T x) := ⟨_, rfl⟩
  have hmemI : ∀ j T x, T ∈ Icc (a j) (b j) →
      x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 1) →
      (T, x) ∈ Icc (a j) (b j) ×ˢ interior
        (closedBall (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 1)) :=
    fun j T x hT hx => ⟨hT, ball_subset_interior_closedBall hx⟩
  have htendL : ∀ j T x, T ∈ Icc (a j) (b j) →
      x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 1) →
      Tendsto (fun n => u (φ n) T x) atTop (𝓝 (uL j T x)) := fun j T x hT hx =>
    (hL j).2.1.tendsto_at (hmemI j T x hT hx)
  have hwL : ∀ j T x, T ∈ Icc (a j) (b j) →
      x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 1) → w T x = uL j T x :=
    fun j T x hT hx => by
      rw [hw_def]
      exact (htendL j T x hT hx).limUnder_eq
  have htend : ∀ j T x, T ∈ Icc (a j) (b j) →
      x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 1) →
      Tendsto (fun n => u (φ n) T x) atTop (𝓝 (w T x)) := fun j T x hT hx => by
    rw [hwL j T x hT hx]
    exact htendL j T x hT hx
  have hO : ∀ j, IsOpen (Ioo (a j) (b j) ×ˢ
      ball (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 1)) :=
    fun j => isOpen_Ioo.prod isOpen_ball
  have hwO : ∀ j, EqOn (Function.uncurry w) (Function.uncurry (uL j))
      (Ioo (a j) (b j) ×ˢ ball (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 1)) :=
    fun j q hq => hwL j q.1 q.2 (Ioo_subset_Icc_self hq.1) hq.2
  have hW : ∀ T : ℝ, 0 < T → ∀ x, ContDiffAt ℝ ∞ (Function.uncurry w) (T, x) := by
    intro T hT x
    obtain ⟨j, h1, h2, h3⟩ := exists_cylinder_index hT ‖x‖
    have hmem : (T, x) ∈ Ioo (a j) (b j) ×ˢ
        ball (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 1) :=
      ⟨⟨h1, h2⟩, by simpa using h3⟩
    have hsm : ContDiffAt ℝ ∞ (Function.uncurry (uL j)) (T, x) :=
      ((hL j).1.mono (prod_mono Ioo_subset_Icc_self ball_subset_interior_closedBall)).contDiffAt
        ((hO j).mem_nhds hmem)
    exact hsm.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem ((hO j).mem_nhds hmem) (hwO j))
  have hslice : ∀ T : ℝ, 0 < T → ∀ x, ContDiffAt ℝ ∞ (w T) x := fun T hT x =>
    (hW T hT x).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have htime : ∀ T : ℝ, 0 < T → ∀ x, DifferentiableAt ℝ (fun r => w r x) T := by
    intro T hT x
    have hc : DifferentiableAt ℝ (fun r : ℝ => (r, x)) T :=
      differentiableAt_id.prodMk (differentiableAt_const x)
    exact ((hW T hT x).differentiableAt (by simp)).comp T hc
  have hequation : ∀ T : ℝ, 0 < T → ∀ x,
      HasDerivAt (fun r => w r x) (Laplacian.laplacian (w T) x) T := by
    intro T hT x
    obtain ⟨j, h1, h2, h3⟩ := exists_cylinder_index hT ‖x‖
    have hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 1) := by simpa using h3
    have hTI : Icc (a j) (b j) ∈ 𝓝 T := Icc_mem_nhds h1 h2
    have hp := hmemI j T x (Ioo_subset_Icc_self ⟨h1, h2⟩) hx
    have hd := ((hL j).2.2 1 0).tendsto_at hp
    have hd' : Tendsto (fun n => deriv (fun s => u (φ n) s x) T) atTop
        (𝓝 (deriv (fun s => uL j s x) T)) := by
      have := ((continuous_eval_const
        (fun _ : Fin 0 => (0 : EuclideanSpace ℝ (Fin m)))).tendsto _).comp hd
      simpa [Function.comp_def, iteratedFDeriv_zero_apply, derivWithin_of_mem_nhds hTI] using this
    have hl := ((hL j).2.2 0 2).tendsto_at hp
    have hl' : Tendsto (fun n => Laplacian.laplacian (u (φ n) T) x) atTop
        (𝓝 (Laplacian.laplacian (uL j T) x)) := by
      simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin m) ℝ)]
      refine tendsto_finsetSum _ fun i _ => ?_
      have := ((continuous_eval_const ![EuclideanSpace.basisFun (Fin m) ℝ i,
        EuclideanSpace.basisFun (Fin m) ℝ i]).tendsto _).comp hl
      simpa [Function.comp_def, iteratedDerivWithin_zero] using this
    have hzero := (heq T hT x).comp hφ.tendsto_atTop
    have hlim : deriv (fun s => uL j s x) T - Laplacian.laplacian (uL j T) x = 0 :=
      tendsto_nhds_unique (hd'.sub hl') hzero
    have hdw : deriv (fun r => w r x) T = deriv (fun s => uL j s x) T := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds h1 h2] with r hr
      exact hwL j r x (Ioo_subset_Icc_self hr) hx
    have hlw : Laplacian.laplacian (w T) x = Laplacian.laplacian (uL j T) x := by
      refine (InnerProductSpace.laplacian_congr_nhds ?_).eq_of_nhds
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hwL j T y (Ioo_subset_Icc_self ⟨h1, h2⟩) hy
    have hder := (htime T hT x).hasDerivAt
    rw [hdw] at hder
    rw [hlw, ← sub_eq_zero.mp hlim]
    exact hder
  have hnonneg : ∀ T : ℝ, 0 < T → ∀ x, 0 ≤ w T x := by
    intro T hT x
    obtain ⟨j, h1, h2, h3⟩ := exists_cylinder_index hT ‖x‖
    exact ge_of_tendsto (htend j T x (Ioo_subset_Icc_self ⟨h1, h2⟩) (by simpa using h3))
      (hφ.tendsto_atTop.eventually (hnn T hT x))
  have hunif : ∀ T : ℝ, 0 < T → ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R, |u (φ n) T y - w T y| ≤ δ := by
    intro T hT R δ hδ
    obtain ⟨j, h1, h2, h3⟩ := exists_cylinder_index hT R
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hL j).2.1 δ hδ] with n hn y hy
    have hy' : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) ((j : ℝ) + 1) :=
      closedBall_subset_ball h3 hy
    have hlt := hn (T, y) (hmemI j T y (Ioo_subset_Icc_self ⟨h1, h2⟩) hy')
    rw [hwL j T y (Ioo_subset_Icc_self ⟨h1, h2⟩) hy', abs_sub_comm, ← Real.dist_eq]
    exact hlt.le
  have hball_mass : ∀ T : ℝ, 0 < T → ∀ R : ℝ,
      ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R, ENNReal.ofReal (w T x) ≤ 1 := by
    intro T hT R
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    obtain ⟨δ, hδ, hδV⟩ := exists_ofReal_mul_le
      (measure_closedBall_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin m))) (r := R)).ne
      (half_pos hε')
    obtain ⟨n, hn1, hn2⟩ := ((hunif T hT R δ hδ).and
      (hφ.tendsto_atTop.eventually (hmass T hT R (ε / 2) (half_pos hε')))).exists
    calc ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R, ENNReal.ofReal (w T x)
        ≤ (∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) R, ENNReal.ofReal (u (φ n) T x)) +
            ENNReal.ofReal δ * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) R) :=
          setLIntegral_ofReal_le_add measurableSet_closedBall fun y hy => by
            have hb := hn1 y hy
            rw [abs_le] at hb
            linarith [hb.1]
      _ ≤ ENNReal.ofReal (1 + ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hn2 hδV
      _ = ENNReal.ofReal (1 + (ε : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ = 1 + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add zero_le_one ε.coe_nonneg, ENNReal.ofReal_one,
            ENNReal.ofReal_coe_nnreal]
  have hmass_le : ∀ T : ℝ, 0 < T → ∫⁻ x, ENNReal.ofReal (w T x) ≤ 1 := by
    intro T hT
    rw [← setLIntegral_univ, ← iUnion_closedBall_nat (0 : EuclideanSpace ℝ (Fin m)),
      ← withDensity_apply _ (MeasurableSet.iUnion fun n => measurableSet_closedBall),
      Monotone.measure_iUnion fun i j hij => closedBall_subset_closedBall (by exact_mod_cast hij)]
    refine iSup_le fun n => ?_
    rw [withDensity_apply _ measurableSet_closedBall]
    exact hball_mass T hT n
  have hconcw : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 0 < T →
      1 - ENNReal.ofReal ε ≤ ∫⁻ x in closedBall 0 (D * Real.sqrt T), ENNReal.ofReal (w T x) := by
    intro ε hε
    obtain ⟨D, hD, hDc⟩ := hconc (ε / 2) (half_pos hε)
    refine ⟨D, hD, fun T hT => ?_⟩
    obtain ⟨δ, hδ, hδV⟩ := exists_ofReal_mul_le
      (measure_closedBall_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin m)))
        (r := D * Real.sqrt T)).ne (half_pos hε)
    obtain ⟨n, hn1, hn2⟩ := ((hunif T hT _ δ hδ).and
      (hφ.tendsto_atTop.eventually (hDc T hT))).exists
    have h3 : ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) (D * Real.sqrt T),
          ENNReal.ofReal (u (φ n) T x) ≤
        (∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin m)) (D * Real.sqrt T),
          ENNReal.ofReal (w T x)) + ENNReal.ofReal (ε / 2) :=
      (setLIntegral_ofReal_le_add measurableSet_closedBall fun y hy => by
        have hb := hn1 y hy
        rw [abs_le] at hb
        linarith [hb.2]).trans (add_le_add le_rfl hδV)
    have h4 := hn2.trans h3
    rw [tsub_le_iff_right] at h4 ⊢
    rw [show ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves], ← add_assoc]
    exact h4
  refine ⟨φ, hφ, w, ⟨?_, fun T hT => contDiff_iff_contDiffAt.2 fun x =>
      (hslice T hT x).of_le (by simp), hequation, hnonneg, hmass_le, hconcw,
      fun a b ha hab => slab_bound_of_heat hW hequation hnonneg hmass_le a b ha hab⟩, ?_⟩
  · intro q hq
    exact (hW q.1 hq.1 q.2).continuousAt.continuousWithinAt
  · intro R δ hδ
    filter_upwards [hunif 1 one_pos R δ hδ] with n hn y hy
    exact hn y (mem_closedBall_zero_iff.mpr hy)

end RicciFlow.Analysis.Heat.ChartBlowup
