/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OrbifoldChartLiftApproxSplit

/-! # Child (L-3') of (L-3): short chains from `π a` to `π b` away from `p`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.46 (l.1144–1146), chart form
`IsIsolatedOrbifold4`.

`OrbifoldChartShortChainStatement` (`OrbifoldChartLiftApproxSplit.lean`, frozen) is proved here
(`orbifoldChartShortChain`).

*Proof.* For `r₃` small, nonzero `a, b ∈ B(0, r₃)` have `π a, π b` in the isolatedness ball about
`p` and `≠ p` (fibres are orbits), hence regular: `π a = ι u`, `π b = ι v`. Clause 3
(`SingularSpaceStructure.edist_eq`) and `exists_lt_of_riemannianEDist_lt` give a `C¹` path `γ`
in `ℛ_X` from `u` to `v` with `L(γ) < d(π a, π b) + ε`. The curve `c = ι ∘ γ` on `[0, 1]` has
compact image missing `p`, so it misses a ball `B(p, η)`; continuity of `π` at `0` gives `ρ` with
`d(π x, p) < η` for `|x| < ρ`. For `δ > 0`, uniform continuity of `c` gives `M` with steps
`< δ` along `yᵢ = c(i / M)`, and `d(yᵢ, yᵢ₊₁) ≤ L(γ|[i/M, (i+1)/M])`, which add up to `L(γ)`
(`pathELength_add`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric DifferentialGeometry Manifold
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

/-- **Telescoping path length.** Along a monotone sequence of times, the lengths of the pieces of
a path add up to the length between the first and the last time. -/
theorem pathELength_sum_range_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [∀ x : M, ENorm (TangentSpace I x)]
    (γ : ℝ → M) {t : ℕ → ℝ} (ht : Monotone t) (n : ℕ) :
    ∑ i ∈ Finset.range n, pathELength I γ (t i) (t (i + 1)) = pathELength I γ (t 0) (t n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pathELength_add (ht (Nat.zero_le n)) (ht (Nat.le_succ n))]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
open Bundle in
/-- **(L-3') proved: short chains from `π a` to `π b` away from `p`.** -/
theorem orbifoldChartShortChain : OrbifoldChartShortChainStatement := by
  intro X _ reg hiso p hp Γ h r pr hch
  obtain ⟨hr, -, hcont, -, hpr0, hfib, -⟩ := hch
  obtain ⟨ρ', hρ', hiso1⟩ := hiso.1 p hp
  have hprc : ContinuousAt pr 0 := hcont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨r₇, hr₇, hpr7⟩ := Metric.continuousAt_iff.1 hprc ρ' hρ'
  -- the only preimage of `p` in `B(0, r)` is `0`
  have hfib0 : ∀ x ∈ ball (0 : 𝔼⁴) r, pr x = p → x = 0 := by
    intro x hxr hpx
    obtain ⟨γ, -, h0⟩ := (hfib x hxr 0 (mem_ball_self hr)).1 (by rw [hpx, hpr0])
    simpa using (congrArg γ.symm h0).symm
  -- nonzero points near `0` map to regular points
  have hreg : ∀ x ∈ ball (0 : 𝔼⁴) (min r r₇), x ≠ 0 → pr x ∈ range reg.ι := by
    intro x hx hx0
    rw [mem_ball, lt_min_iff] at hx
    by_contra hn
    refine hx0 (hfib0 x (mem_ball.2 hx.1) (hiso1 _ ?_ hn))
    rw [mem_ball, ← hpr0]
    exact hpr7 hx.2
  refine ⟨min r r₇, lt_min hr hr₇, fun a ha b hb ha0 hb0 ε hε => ?_⟩
  obtain ⟨u, hu⟩ := hreg a ha ha0
  obtain ⟨v, hv⟩ := hreg b hb hb0
  -- a short `C¹` path in the regular part (clause 3)
  let : RiemannianBundle (TangentSpace (𝓡 4) : reg.R → Type _) := ⟨reg.g.toRiemannianMetric⟩
  have hd : ∀ a b : reg.R, edist (reg.ι a) (reg.ι b) = riemannianEDist (𝓡 4) a b :=
    fun a b => reg.singular.edist_eq a b
  have hDε : 0 < dist (pr a) (pr b) + ε := by positivity
  have huv : riemannianEDist (𝓡 4) u v < ENNReal.ofReal (dist (pr a) (pr b) + ε) := by
    rw [← hd, hu, hv, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hDε).2 (by linarith)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt (I := 𝓡 4) huv
  have hcc : ContinuousOn (reg.ι ∘ γ) (Icc 0 1) :=
    reg.singular.isOpenEmbedding.continuous.comp_continuousOn hγ.continuousOn
  -- the curve misses a ball about `p`
  have hK : IsCompact ((reg.ι ∘ γ) '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hcc
  have hpK : p ∉ (reg.ι ∘ γ) '' Icc 0 1 := by
    rintro ⟨s, -, hs⟩
    exact hp ⟨γ s, hs⟩
  obtain ⟨η, hη, hηK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl p hpK
  obtain ⟨ρ, hρ, hρη⟩ := Metric.continuousAt_iff.1 hprc η hη
  refine ⟨ρ, hρ, fun δ hδ => ?_⟩
  -- a fine partition of `[0, 1]`
  obtain ⟨κ, hκ, hκc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hcc) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hκ
  have hMpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hM1 : (N : ℝ) + 1 ≠ 0 := by positivity
  set t : ℕ → ℝ := fun i => (i : ℝ) / ((N + 1 : ℕ) : ℝ) with ht
  have htmono : Monotone t := fun i j hij =>
    (div_le_div_iff_of_pos_right hMpos).2 (by exact_mod_cast hij)
  have htI : ∀ i ≤ N + 1, t i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, (div_le_one hMpos).2 (by exact_mod_cast hi)⟩
  have hstep : ∀ i, dist (t i) (t (i + 1)) < κ := by
    intro i
    have h1 : t (i + 1) - t i = 1 / ((N : ℝ) + 1) := by
      simp only [ht]
      push_cast
      ring
    rw [Real.dist_eq, abs_sub_comm, h1, abs_of_pos (by positivity)]
    exact hN
  refine ⟨N + 1, fun i => reg.ι (γ (t i)), ?_, ?_, fun i hi => ?_, ?_, fun i hi x _ hxy => ?_⟩
  · simp [ht, hγ0, hu]
  · simp [ht, div_self hM1, hγ1, hv]
  · exact hκc _ (htI i hi.le) _ (htI (i + 1) hi) (hstep i)
  · -- the chain is no longer than the path
    have hsumE : ∑ i ∈ Finset.range (N + 1), edist (reg.ι (γ (t i))) (reg.ι (γ (t (i + 1)))) ≤
        pathELength (𝓡 4) γ 0 1 := by
      calc _ ≤ ∑ i ∈ Finset.range (N + 1), pathELength (𝓡 4) γ (t i) (t (i + 1)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' := Finset.mem_range.1 hi
            rw [hd]
            exact riemannianEDist_le_pathELength
              (hγ.mono (Icc_subset_Icc (htI i hi'.le).1 (htI (i + 1) hi').2)) rfl rfl
              (htmono (Nat.le_succ i))
        _ = pathELength (𝓡 4) γ (t 0) (t (N + 1)) := pathELength_sum_range_eq _ γ htmono _
        _ = pathELength (𝓡 4) γ 0 1 := by simp [ht, div_self hM1]
    have h1 : ENNReal.ofReal (∑ i ∈ Finset.range (N + 1),
        dist (reg.ι (γ (t i))) (reg.ι (γ (t (i + 1))))) <
          ENNReal.ofReal (dist (pr a) (pr b) + ε) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
      simp_rw [← edist_dist]
      exact hsumE.trans_lt hlen
    exact ((ENNReal.ofReal_lt_ofReal_iff hDε).1 h1).le
  · -- no point of the chain has a lift of norm `< ρ`
    by_contra hxρ
    push Not at hxρ
    have hxp : pr x ∈ ball p η := by
      rw [mem_ball, ← hpr0]
      exact hρη (by simpa using hxρ)
    exact hηK hxp ⟨t i, htI i hi, hxy.symm⟩

/-- **(L-3) `OrbifoldChartLiftApproxStatement` over (L-2) alone**, (L-3') being proved. -/
theorem orbifoldChartLiftApprox_of_uniformLift (hL2 : OrbifoldChartUniformLiftStatement) :
    OrbifoldChartLiftApproxStatement :=
  orbifoldChartLiftApprox_of_children hL2 orbifoldChartShortChain

/-- **(Q-2b) `OrbifoldChartLiftStatement` over (L-2) alone**, (L-3') being proved. -/
theorem orbifoldChartLift_of_uniformLift (hL2 : OrbifoldChartUniformLiftStatement) :
    OrbifoldChartLiftStatement :=
  orbifoldChartLift_of_children hL2 orbifoldChartShortChain

end RicciFlow.Bamler.Structure
