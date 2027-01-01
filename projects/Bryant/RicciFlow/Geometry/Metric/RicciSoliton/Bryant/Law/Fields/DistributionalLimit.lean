/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ForcingLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.TestLaplacian

/-! # Global distributional solution of the vector drift equation

The compact-forcing solutions are tested against the vector Laplacian of an
arbitrary compact test. Eventually the source equals the original forcing on
that test's support. Local bounded convergence now identifies the distributional
Laplacian of the decaying limit, without boundary regularity assumptions.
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
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "D" => dirichletTestFields (univ : Set M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Green's formula passes from tests to the closed graph. -/
theorem dirichletGraph_testLaplacian {Ω : Set M} {Z} (hZ : Z ∈ F.dirichletGraph f Ω)
    (W : dirichletTestFields Ω) :
    inner ℝ Z.1 (F.valueL2 f (dirichletTestLaplacian g (-f) W)) =
      -inner ℝ Z.2 (F.derivL2 f W) := by
  let graph := fun U : dirichletTestFields Ω => (F.valueL2 f U, F.derivL2 f U)
  obtain ⟨P, hP, hPlim⟩ := mem_closure_iff_seq_limit.mp hZ
  choose U hU using hP
  have hpair : (fun n => graph (U n)) = P := funext hU
  have ht : Tendsto (fun n => graph (U n)) atTop (𝓝 Z) := hpair.symm ▸ hPlim
  exact tendsto_nhds_unique_of_eventuallyEq
    ((continuous_fst.tendsto Z |>.comp ht).inner tendsto_const_nhds)
    (((continuous_snd.tendsto Z |>.comp ht).inner tendsto_const_nhds).neg)
    (.of_forall fun n => valueL2_testLaplacian g f F (U n) W)

/-- The distributional test of a compact forcing uses only the value of the solution. -/
theorem compactDataSolution_testLaplacian (Q W : D) :
    inner ℝ (compactDataSolution F h Q).1 (F.valueL2 f (dirichletTestLaplacian g (-f) W)) =
      ∫ x, Real.exp (f x) * g.inner x (Q.val x) (W.val x) ∂μ := by
  rw [dirichletGraph_testLaplacian F (compactDataSolution_mem F h Q), compactDataSolution_test,
    neg_neg]

/-- Convergence against every compact test under a continuous local bound. -/
theorem tendsto_valueL2_test {Ω : Set M} (W : dirichletTestFields Ω)
    (S : ℕ → Lp (EuclideanSpace ℝ ι) 2 μ) {v : M → EuclideanSpace ℝ ι}
    {b : M → ℝ} (hb : Continuous b) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖S n x‖ ≤ b x)
    (hv : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => inner ℝ (S n) (F.valueL2 f W)) atTop
      (𝓝 (∫ x, inner ℝ (v x) (F.valueL2 f W x) ∂μ)) := by
  let e := fun x => Real.exp (f x / 2)
  let u := fun x => Real.sqrt (g.inner x (W.val x) (W.val x))
  have hu : Continuous u := (vectorPairing g W.val W.val).contMDiff.continuous.sqrt
  have he : Continuous e := Real.continuous_exp.comp (f.contMDiff.continuous.div_const 2)
  have hW := dirichletTestFields_hasCompactSupport W
  have hI : Integrable (fun x => b x * (e x * u x)) μ := by
    apply Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g (hb.mul (he.mul hu))
    apply HasCompactSupport.of_support_subset_isCompact hW
    intro x hx
    by_contra hn
    have hz : W.val x = (0 : TangentSpace I₄ x) := image_eq_zero_of_notMem_tsupport hn
    exact hx (by simp [u, hz])
  have hnorm : ∀ᵐ x ∂μ, ‖F.valueL2 f W x‖ = e x * u x := by
    filter_upwards [(F.weightedCoords_memLp f W.val hW).coeFn_toLp] with x hx
    rw [MeasurableTangentFrame.valueL2, hx, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [show u x = ‖F.coords x (W.val x)‖ by
      change Real.sqrt (g.inner x (W.val x) (W.val x)) = _
      rw [← F.coords_norm_sq, Real.sqrt_sq (norm_nonneg _)]]
  simp_rw [L2.inner_def]
  apply tendsto_integral_of_dominated_convergence _ (fun n =>
    (Lp.aestronglyMeasurable (S n)).inner (Lp.aestronglyMeasurable (F.valueL2 f W))) hI
  · intro n
    filter_upwards [hbound n, hnorm] with x hx hWn
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (hWn ▸ mul_le_mul_of_nonneg_right hx (norm_nonneg (F.valueL2 f W x)))
  · filter_upwards [hv] with x hx using hx.inner tendsto_const_nhds

/-- Any locally bounded almost-everywhere limit of the cutoff solutions satisfies
the required global distributional equation. -/
theorem cutoff_limit_test_eq (Q : PowerSource f) {v : M → EuclideanSpace ℝ ι} {b : M → ℝ}
    (hb : Continuous b) (hBnd : ∀ n, ∀ᵐ x ∂μ, ‖cutoffSolutionValue F h Q n x‖ ≤ b x)
    (hv : ∀ᵐ x ∂μ, Tendsto (fun n => cutoffSolutionValue F h Q n x) atTop (𝓝 (v x))) (W : D) :
    (∫ x, inner ℝ (v x) (F.valueL2 f (dirichletTestLaplacian g (-f) W) x) ∂μ) =
      ∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ := by
  have H := tendsto_valueL2_test (f := f) F (dirichletTestLaplacian g (-f) W)
    (cutoffSolutionValue F h Q) hb hBnd hv
  apply tendsto_nhds_unique H
  obtain ⟨T, hT⟩ := (dirichletTestFields_hasCompactSupport W).bddAbove_image
    f.contMDiff.continuous.continuousOn
  obtain ⟨N : ℕ, hN⟩ := exists_nat_ge T
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [show cutoffSolutionValue F h Q n = (compactDataSolution F h (Q.cutoff n)).1 from rfl,
    compactDataSolution_testLaplacian]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  by_cases hx : x ∈ tsupport W.val
  · have hxn : f x ≤ (n : ℝ) := (hT (mem_image_of_mem f hx)).trans (hN.trans (by exact_mod_cast hn))
    rw [Q.cutoff_agrees hxn]
  · have hz : W.val x = (0 : TangentSpace I₄ x) := image_eq_zero_of_notMem_tsupport hx
    rw [hz, map_zero, map_zero]

include h in
/-- With a smooth forcing of order `f^(-1-e)`, a globally defined measurable
field solves the weighted vector equation in distributions and decays like `f^(-e)`.
The coordinates on the left include the density factor `exp(f/2)`. -/
theorem exists_distributional_power_solution_coords (Q : PowerSource f) {a e B : ℝ}
    (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1)) :
    ∃ v : M → EuclideanSpace ℝ ι, AEStronglyMeasurable v μ ∧
      (∀ᵐ x ∂μ, ‖v x‖ ≤ Real.exp (f x / 2) * ((4 * B / e) * (a + f x) ^ (-e))) ∧
      ∀ W : D, (∫ x, inner ℝ (v x) (F.valueL2 f (dirichletTestLaplacian g (-f) W) x) ∂μ) =
        ∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ := by
  obtain ⟨v, hv, hvb⟩ := exists_cutoff_solution_value_limit F h Q
    (show 0 < e/2 by linarith) (show e/2 < e by linarith) ha hB hQ
  refine ⟨v, hv, hvb.mono (fun _ hx => hx.2.1), fun W => ?_⟩
  let S := cutoffSolutionValue F h Q
  let b := fun x => Real.exp (f x / 2) * ((4 * B / e) * (a + f x) ^ (-e))
  have hb : Continuous b := (Real.continuous_exp.comp (f.contMDiff.continuous.div_const 2)).mul
    (continuous_const.mul ((continuous_const.add f.contMDiff.continuous).rpow_const
      (fun x => Or.inl (show a + f x ≠ 0 by linarith [h.potential_nonneg x]))))
  have hBnd (n : ℕ) : ∀ᵐ x ∂μ, ‖S n x‖ ≤ b x :=
    compactDataSolution_decay F h _ he ha hB
      (fun x => (Q.cutoff_norm_le n x).trans (hQ x))
  exact cutoff_limit_test_eq F h Q hb hBnd (hvb.mono fun _ hx => hx.1) W

end BryantBlueprint
