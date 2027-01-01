/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberClosedGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberChainProof

/-! # Child (κ3a-Gen), proved: fiber chains of bounded length with `k` coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7131 and 7140–7143. Target: the frozen (κ3a-Gen) `WindowFiberChainOrthonormalStatementGen`
(`CentredLimitWindowFiberClosedGenSplit.lean`), proved by `windowFiberChainOrthonormalGen`, a port
of the proved `n = 4` `windowFiberChain_of_orthonormal` (`CentredLimitWindowFiberChainProof.lean`)
with `Fin 2 ↦ Fin k` and `windowVec ↦ windowVecGen`.

*Proof.* In the chart `φ` at `x`, `G = ȳ ∘ φ⁻¹ : ℝᵈ → ℝᵏ` has surjective derivative at `φ x`
(`dG(∇y_b) = e_b` by orthonormality, witness `∑_b w_b ∇y_b`), so the implicit function theorem
gives `ψ : ker G' → ℝᵈ` with `G ∘ ψ = G (φ x)` near `0`, `ψ 0 = φ x`, `ψ` Lipschitz near `0`, and
every level point `a` near `x` equal to `φ⁻¹ (ψ u)` with `u` small. The chain is
`φ⁻¹ (ψ (s_i u))`, `s_i = (m - i) / m`. The case `k = 0` is covered uniformly (`ker G'` is the
whole chart space).

Consequence: (κ3-Gen) `CentredLimitWindowFiberClosedStatementGen E n` holds unconditionally
(`centredLimitWindowFiberClosedGen`), via `centredLimitWindowFiberClosedGen_of_chain`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Operator (gradientFun inner_gradientFun)
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- A bounded bilinear form has `√(B w w) ≤ c ‖w‖` (copy of the private
`windowFiberChain_sqrt_le`). -/
private theorem windowFiberChainGen_sqrt_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ w, Real.sqrt (B w w) ≤ c * ‖w‖ := by
  refine ⟨Real.sqrt ‖B‖, Real.sqrt_nonneg _, fun w => ?_⟩
  calc Real.sqrt (B w w) ≤ Real.sqrt (‖B‖ * ‖w‖ ^ 2) := by
        refine Real.sqrt_le_sqrt ((le_abs_self _).trans ?_)
        have h := B.le_opNorm₂ w w
        rw [Real.norm_eq_abs] at h
        nlinarith [h]
    _ = Real.sqrt ‖B‖ * ‖w‖ := by
        rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **Generic fiber chains, `k` coordinates** (port of `windowFiberChain_of_orthonormal`). If
`y₁, …, y_k` are smooth with orthonormal gradients, every point `a` of the level set of `ȳ`
through `x`, near `x`, is joined to `x` by chains in the level set of every mesh `ρ > 0` and total
length `≤ C`, with `C` independent of `ρ`. -/
theorem windowFiberChainGen_of_orthonormal {d k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [RegularSpace M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (yS : Fin k → M → ℝ)
    (hsm : ∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (yS a))
    (hgr : ∀ a b x, g.inner x (gradientFun g (yS a) x) (gradientFun g (yS b) x) =
      if a = b then 1 else 0)
    (x : M) :
    ∀ᶠ a in 𝓝 x, windowVecGen yS a = windowVecGen yS x → ∃ C : ℝ, ∀ ρ : ℝ≥0∞, 0 < ρ →
      ∃ (m : ℕ) (zs : ℕ → M), zs 0 = a ∧ zs m = x ∧
        (∀ i, windowVecGen yS (zs i) = windowVecGen yS x) ∧
        (∀ i < m, riemannianEDistOf g (zs i) (zs (i + 1)) < ρ) ∧
        ∑ i ∈ Finset.range m, riemannianEDistOf g (zs i) (zs (i + 1)) ≤ ENNReal.ofReal C := by
  classical
  set φ := extChartAt (𝓡 d) x with hφ
  set p : EuclideanSpace ℝ (Fin d) := φ x with hp
  have hint : (𝓡 d).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  let G : EuclideanSpace ℝ (Fin d) → Fin k → ℝ := fun v a => yS a (φ.symm v)
  have hGa : ∀ a, ContDiffAt ℝ ∞ (fun v => yS a (φ.symm v)) p := fun a =>
    DifferentialGeometry.Manifold.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint (𝓡 d)
      (hsm a) hint
  have hGd : ∀ a, DifferentiableAt ℝ (fun v => yS a (φ.symm v)) p := fun a =>
    (hGa a).differentiableAt (by simp)
  have hG : ContDiffAt ℝ ∞ G p := contDiffAt_pi.2 hGa
  have hGs : HasStrictFDerivAt G (fderiv ℝ G p) p := hG.hasStrictFDerivAt (by simp)
  set G' := fderiv ℝ G p with hG'
  have hG'a : ∀ a (v : EuclideanSpace ℝ (Fin d)),
      G' v a = fderiv ℝ (fun v => yS a (φ.symm v)) p v := by
    intro a v
    rw [hG', fderiv_pi hGd]
    rfl
  let γ : Fin k → EuclideanSpace ℝ (Fin d) := fun b => gradientFun g (yS b) x
  have hval : ∀ a b, G' (γ b) a = if a = b then 1 else 0 := by
    intro a b
    refine (hG'a a _).trans ?_
    rw [← hgr a b x, inner_gradientFun]
    have h := DifferentialGeometry.Manifold.mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint
      (𝓡 d) ((hsm a).mdifferentiableAt (by simp)) hint
    rw [← h]
    rfl
  have hsurj : G'.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun w => ⟨∑ b, w b • γ b, ?_⟩
    funext a
    simp [map_sum, hval]
  -- the implicit function
  set ψ := hGs.implicitFunction G G' hsurj (G p) with hψdef
  have hψ0 : ψ 0 = p := hGs.implicitFunction_apply_image hsurj
  have hψs := hGs.to_implicitFunction hsurj
  obtain ⟨Λ, sL, hsL, hLip⟩ := hψs.exists_lipschitzOnWith
  have hψc : ContinuousAt ψ 0 := hψs.continuousAt
  -- the local comparison of `d_g` with the chart norm
  obtain ⟨U, hxU, -, hU⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_open_riemannianEDistOf_comparison g x
      (K := 2) one_lt_two
  obtain ⟨c, hc0, hc⟩ := windowFiberChainGen_sqrt_le
    (((g.inner x : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).bilinearComp
      ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x).symmL ℝ x :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      ((trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x).symmL ℝ x :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
  have hdist : ∀ y ∈ U, ∀ z ∈ U,
      riemannianEDistOf g y z ≤ ENNReal.ofReal (2 * c * ‖φ z - φ y‖) := by
    intro y hy z hz
    have h := (hU y hy z hz).2
    refine h.trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num), mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hc _) (by norm_num))
  -- a small ball of good parameters
  have hV : φ.target ∩ φ.symm ⁻¹' (U : Set M) ∈ 𝓝 p := by
    refine inter_mem (extChartAt_target_mem_nhds x) ?_
    refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact U.isOpen.mem_nhds hxU
  have hlev : ∀ᶠ u in 𝓝 (0 : G'.ker), G (ψ u) = G p := by
    have h := hGs.map_implicitFunction_eq hsurj
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h
  have hgood : ∀ᶠ u in 𝓝 (0 : G'.ker), u ∈ sL ∧ G (ψ u) = G p ∧
      ψ u ∈ φ.target ∩ φ.symm ⁻¹' (U : Set M) := by
    exact Filter.Eventually.and (hsL : ∀ᶠ u in 𝓝 (0 : G'.ker), u ∈ sL)
      (hlev.and (hψc.preimage_mem_nhds (by rw [hψ0]; exact hV)))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hgood
  -- every nearby level point is `φ⁻¹ (ψ u)` with `u` small
  set h := hGs.implicitToOpenPartialHomeomorph G G' hsurj with hhdef
  have hsrc : p ∈ h.source := hGs.mem_implicitToOpenPartialHomeomorph_source hsurj
  have hA2 : ∀ᶠ v in 𝓝 p, (h v).2 ∈ Metric.ball (0 : G'.ker) ε := by
    have ht : Tendsto (fun v => (h v).2) (𝓝 p) (𝓝 (h p).2) :=
      (continuous_snd.continuousAt.comp (h.continuousAt hsrc)).tendsto
    rw [hhdef, hGs.implicitToOpenPartialHomeomorph_self hsurj] at ht
    exact ht.eventually (Metric.ball_mem_nhds _ hε)
  have hA : ∀ᶠ v in 𝓝 p, hGs.implicitFunction G G' hsurj (G v) (h v).2 = v ∧
      (h v).2 ∈ Metric.ball (0 : G'.ker) ε := (hGs.eq_implicitFunction hsurj).and hA2
  filter_upwards [(continuousAt_extChartAt (I := 𝓡 d) x).eventually hA,
    extChartAt_source_mem_nhds (I := 𝓡 d) x] with a ha has hlv
  obtain ⟨hia, hua⟩ := ha
  set u := (h (φ a)).2 with hu
  have hGa' : G (φ a) = G p := by
    funext b
    simp only [G, φ.left_inv has, hp, φ.left_inv (mem_extChartAt_source x)]
    simpa [windowVecGen] using congrArg (fun v : EuclideanSpace ℝ (Fin k) => v b) hlv
  have hψu : ψ u = φ a := by rw [hψdef, ← hGa']; exact hia
  have hun : ‖u‖ < ε := by simpa using hua
  have hφx : φ.symm p = x := φ.left_inv (mem_extChartAt_source x)
  -- every point `s • u`, `s ∈ [0, 1]`, is good
  have hsgood : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (s • u) ∈ sL ∧ G (ψ (s • u)) = G p ∧
      ψ (s • u) ∈ φ.target ∩ φ.symm ⁻¹' (U : Set M) := by
    intro s hs0 hs1
    refine hεsub ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    calc s * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
      _ = ‖u‖ := one_mul _
      _ < ε := hun
  set D : ℝ := 2 * c * Λ * ‖u‖ with hD
  have hD0 : 0 ≤ D :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) Λ.2) (norm_nonneg _)
  refine ⟨D, fun ρ hρ => ?_⟩
  obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hρ
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr1
  obtain ⟨m, hm⟩ := exists_nat_gt (D / r)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg hD0 hr0) hm
  have hDm : D / m < r := by
    rw [div_lt_iff₀ hm0]
    rw [div_lt_iff₀ hr] at hm
    linarith
  let s : ℕ → ℝ := fun i => ((m - i : ℕ) : ℝ) / m
  have hs0 : ∀ i, 0 ≤ s i := fun i => div_nonneg (Nat.cast_nonneg _) hm0.le
  have hs1 : ∀ i, s i ≤ 1 := fun i =>
    (div_le_one hm0).2 (by exact_mod_cast Nat.sub_le m i)
  let zs : ℕ → M := fun i => φ.symm (ψ (s i • u))
  have hzφ : ∀ i, φ (zs i) = ψ (s i • u) := fun i =>
    φ.right_inv (hsgood _ (hs0 i) (hs1 i)).2.2.1
  have hstep : ∀ i < m, riemannianEDistOf g (zs i) (zs (i + 1)) ≤ ENNReal.ofReal (D / m) := by
    intro i hi
    have hgi := hsgood _ (hs0 i) (hs1 i)
    have hgi' := hsgood _ (hs0 (i + 1)) (hs1 (i + 1))
    refine (hdist _ hgi.2.2.2 _ hgi'.2.2.2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hzφ (i + 1), hzφ i, ← dist_eq_norm]
    have h1 : ((m - i : ℕ) : ℝ) = ((m - (i + 1) : ℕ) : ℝ) + 1 := by
      rw [show m - i = (m - (i + 1)) + 1 by omega]
      push_cast
      ring
    have hss : s i - s (i + 1) = 1 / m := by
      simp only [s]
      rw [h1, add_div]
      ring
    have hL := hLip.dist_le_mul _ hgi'.1 _ hgi.1
    have hdu : dist (s (i + 1) • u) (s i • u) = ‖u‖ / m := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm, hss,
        abs_of_pos (by positivity)]
      ring
    rw [hdu] at hL
    calc 2 * c * dist (ψ (s (i + 1) • u)) (ψ (s i • u)) ≤ 2 * c * (Λ * (‖u‖ / m)) :=
          mul_le_mul_of_nonneg_left hL (mul_nonneg (by norm_num) hc0)
      _ = D / m := by rw [hD]; ring
  refine ⟨m, zs, ?_, ?_, fun i => ?_,
    fun i hi => ((hstep i hi).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 hDm)).trans hr2, ?_⟩
  · have h0 : s 0 = 1 := by
      simp only [s, Nat.sub_zero]
      exact div_self hm0.ne'
    change φ.symm (ψ (s 0 • u)) = a
    rw [h0, one_smul, hψu, φ.left_inv has]
  · have h0 : s m = 0 := by simp [s]
    change φ.symm (ψ (s m • u)) = x
    rw [h0, zero_smul, hψ0, hφx]
  · have hl := (hsgood _ (hs0 i) (hs1 i)).2.1
    unfold windowVecGen
    congr 1
    funext b
    rw [← hφx]
    exact congrFun hl b
  · calc ∑ i ∈ Finset.range m, riemannianEDistOf g (zs i) (zs (i + 1)) ≤
          ∑ i ∈ Finset.range m, ENNReal.ofReal (D / m) :=
          Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.1 hi)
      _ = ENNReal.ofReal D := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          field_simp

/-- **Child (κ3a-Gen), proved: generic fiber chains with `k` coordinates.** -/
theorem windowFiberChainOrthonormalGen : WindowFiberChainOrthonormalStatementGen.{u} :=
  fun _ _ _ _ _ _ _ g yS hsm hgr x => windowFiberChainGen_of_orthonormal g yS hsm hgr x

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(κ3-Gen) fiber-closed, unconditional**: (κ3a-Gen) is proved, so
`centredLimitWindowFiberClosedGen_of_chain` applies. -/
theorem centredLimitWindowFiberClosedGen {n : ℕ} :
    CentredLimitWindowFiberClosedStatementGen.{u} E n :=
  centredLimitWindowFiberClosedGen_of_chain windowFiberChainOrthonormalGen

end RicciFlow.Bamler.Structure
