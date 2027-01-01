/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.LocalL2Limit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.DistributionalLimit

/-! # Local first-order Sobolev regularity of the global distributional solution

On the support of each fixed cutoff, every sufficiently late pair of compact
forcings agrees. The exact localization identity for their difference converts
strong convergence of the cutoff-gradient terms into strong convergence of
the localized weak covariant derivatives. Thus the same global distributional
solution belongs to the local first Sobolev graph.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (F : MeasurableTangentFrame g) (h : PositiveSolitonChart g f)
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "V₄" => EuclideanSpace ℝ ι
local notation "D₄" => EuclideanSpace ℝ (ι × ι)
local notation "G" => Lp V₄ 2 μ × Lp D₄ 2 μ
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "D" => dirichletTestFields (univ : Set M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem cutGraph_sub (χ : C^∞⟮I₄, M; ℝ⟯) (hχ : HasCompactSupport χ) (Z W : G) :
    cutGraph F χ hχ (Z-W) = cutGraph F χ hχ Z - cutGraph F χ hχ W := by
  apply Prod.ext
  · exact map_sub _ _ _
  · change cutoffL2 χ hχ (Z.2-W.2) + cutoffGradientL2 F χ hχ (Z.1-W.1) = _ + _ - (_ + _)
    rw [map_sub, map_sub]
    abel

/-- Covariant derivatives of the localized cutoff solutions converge in `L²`
provided their cutoff-gradient terms converge. -/
theorem cutoff_solution_derivative_cauchy (Q : PowerSource f) (χ : C^∞⟮I₄, M; ℝ⟯)
    (hχ : HasCompactSupport χ)
    (hc : CauchySeq (fun n => cutoffGradientL2 F χ hχ (cutoffSolutionValue F h Q n))) :
    CauchySeq (fun n : ℕ =>
      (cutGraph F χ hχ (compactDataSolution F h (Q.cutoff n))).2) := by
  let Z := fun n : ℕ => compactDataSolution F h (Q.cutoff n)
  obtain ⟨T, hT⟩ := hχ.bddAbove_image f.contMDiff.continuous.continuousOn
  obtain ⟨N : ℕ, hN⟩ := exists_nat_ge T
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc ε hε
  refine ⟨max N K, fun n hn m hm => ?_⟩
  let P := Q.cutoff n - Q.cutoff m
  have hP (x : M) (hχx : χ x ≠ 0) : P.val x = 0 := by
    have hxf : f x ≤ N := (hT (mem_image_of_mem f (subset_tsupport _ hχx))).trans hN
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N K).trans hn
    have hm' : (N : ℝ) ≤ m := by exact_mod_cast (le_max_left N K).trans hm
    change (Q.cutoff n).val x - (Q.cutoff m).val x = 0
    rw [Q.cutoff_agrees (hxf.trans hn'),
      Q.cutoff_agrees (hxf.trans hm'), sub_self]
  have H := compactDataSolution_local_energy F h χ hχ P hP
  change ‖(cutGraph F χ hχ (compactDataSolution F h P)).2‖ =
    ‖cutoffGradientL2 F χ hχ (compactDataSolution F h P).1‖ at H
  rw [show compactDataSolution F h P = Z n - Z m from map_sub _ _ _, cutGraph_sub] at H
  change ‖(cutGraph F χ hχ (Z n)).2 - (cutGraph F χ hχ (Z m)).2‖ =
    ‖cutoffGradientL2 F χ hχ ((Z n).1 - (Z m).1)‖ at H
  rw [map_sub] at H
  rw [dist_eq_norm_sub]
  have hnm := hK n ((le_max_right N K).trans hn) m ((le_max_right N K).trans hm)
  rw [dist_eq_norm_sub] at hnm
  exact H.trans_lt hnm

/-- The decaying global distributional solution has an actual `L²` value and
covariant derivative after multiplication by each compactly supported cutoff. -/
theorem exists_local_sobolev_power_solution (Q : PowerSource f) {a e B : ℝ}
    (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1)) :
    ∃ v : M → V₄, AEStronglyMeasurable v μ ∧
      (∀ᵐ x ∂μ, ‖v x‖ ≤ Real.exp (f x / 2) * ((4 * B / e) * (a + f x) ^ (-e))) ∧
      (∀ W : D, (∫ x, inner ℝ (v x) (F.valueL2 f (dirichletTestLaplacian g (-f) W) x) ∂μ) =
        ∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ) ∧
      ∀ (χ : C^∞⟮I₄, M; ℝ⟯) (hχ : HasCompactSupport χ), ∃ T ∈ F.dirichletGraph f univ,
        T.1 =ᵐ[μ] (fun x => χ x • v x) ∧
        Tendsto (fun n : ℕ => cutGraph F χ hχ (compactDataSolution F h (Q.cutoff n)))
          atTop (𝓝 T) := by
  let j := e/2
  have hj : 0 < j := half_pos he
  have hje : j < e := half_lt_self he
  obtain ⟨v, hm, hv⟩ := exists_cutoff_solution_value_limit F h Q hj hje ha hB hQ
  have hbase (x : M) : 0 < a + f x := by linarith [h.potential_nonneg x]
  let A := fun (q c : ℝ) (x : M) => Real.exp (f x / 2) * (c * (a + f x) ^ (-q))
  have hc (q c : ℝ) : Continuous (A q c) :=
    (Real.continuous_exp.comp (f.contMDiff.continuous.div_const 2)).mul
      (continuous_const.mul ((continuous_const.add f.contMDiff.continuous).rpow_const
        (fun x => Or.inl (hbase x).ne')))
  refine ⟨v, hm, hv.mono (fun _ hx => hx.2.1), ?_, fun χ hχ => ?_⟩
  · apply cutoff_limit_test_eq F h Q (hc e (4*B/e)) _ (hv.mono fun _ hx => hx.1)
    intro n
    exact compactDataSolution_decay F h _ he ha hB
      (fun x => (Q.cutoff_norm_le n x).trans (hQ x))
  · let b := fun n : ℕ => (a + n) ^ (j-e)
    have hb : Tendsto b atTop (𝓝 0) := by
      have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hje)).comp
        (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)
      simpa only [b, Function.comp_def, neg_sub] using ht
    have herr (n : ℕ) : ∀ᵐ x ∂μ, ‖cutoffSolutionValue F h Q n x - v x‖ ≤ A j (4*B/j) x * b n := by
      filter_upwards [hv] with x hx
      rw [norm_sub_rev]
      convert hx.2.2 n using 1
      dsimp only [A, b]
      ring
    have hpos (x : M) : 0 ≤ A j (4*B/j) x :=
      mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (div_nonneg (by positivity) hj.le) (Real.rpow_pos_of_pos (hbase x) _).le)
    obtain ⟨⟨w, hw, hwt⟩, ⟨d₀, _, hDt⟩⟩ := exists_cutoff_l2_limits F χ hχ _ hm
      (hc j (4*B/j)) hpos hb herr
    obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete
      (cutoff_solution_derivative_cauchy F h Q χ hχ hDt.cauchySeq)
    have ht := hwt.prodMk_nhds hd
    refine ⟨(w, d), ?_, hw, ht⟩
    apply (isClosed_closure : IsClosed (F.dirichletGraph f univ)).mem_of_tendsto ht
    exact .of_forall fun n => cutGraph_mem F f χ hχ
      (compactDataSolution_mem F h (Q.cutoff n))

end BryantBlueprint
