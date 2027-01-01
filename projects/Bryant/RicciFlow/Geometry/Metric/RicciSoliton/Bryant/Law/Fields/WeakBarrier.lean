/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.EnergyComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PotentialBarrier
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.DirichletSolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Barrier estimate for the actual weak vector Dirichlet solution

Smooth clipping decreases the quadratic functional. Its value above the minimum
is half the squared distance between the weak derivatives. Bounded clipped
competitors therefore converge in the Sobolev graph, and almost-everywhere
subsequence convergence passes their pointwise bound to the weak solution.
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
  {f : C^∞⟮I₄, M; ℝ⟯} (F : MeasurableTangentFrame g) {Ω : Set M}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weak Dirichlet solution satisfies a pointwise bound almost everywhere.
Its value in the ordinary volume `L²` realization includes the `exp(f/2)` weight. -/
theorem PositiveSolitonChart.weak_dirichlet_barrier (h : PositiveSolitonChart g f)
    (r : C^∞⟮I₄, M; ℝ⟯) (Q : Vec) {K : ℝ} (hK : 0 < K) (hr : ∀ x, 0 < r x)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ K * (-weightedLaplacian g (-f) r x))
    {Z : Lp (EuclideanSpace ℝ ι) 2 μ × Lp (EuclideanSpace ℝ (ι × ι)) 2 μ}
    (hZ : Z ∈ F.dirichletGraph f Ω)
    (hsol : ∀ W : dirichletTestFields Ω, inner ℝ Z.2 (F.derivL2 f W) =
      -∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ) :
    ∀ᵐ x ∂μ, ‖Z.1 x‖ ≤ Real.exp (f x / 2) * ((K + 1) * r x) := by
  let graph := fun W : dirichletTestFields Ω => (F.valueL2 f W, F.derivL2 f W)
  obtain ⟨P, hP, hPlim⟩ := mem_closure_iff_seq_limit.mp hZ
  choose U hU using hP
  have hpair : (fun n => graph (U n)) = P := funext hU
  have hPU : Tendsto (fun n => graph (U n)) atTop (𝓝 Z) := hpair.symm ▸ hPlim
  have hv : Tendsto (fun n => F.valueL2 f (U n)) atTop (𝓝 Z.1) :=
    (continuous_fst.tendsto Z).comp hPU
  have hd : Tendsto (fun n => F.derivL2 f (U n)) atTop (𝓝 Z.2) :=
    (continuous_snd.tendsto Z).comp hPU
  choose V hbound hfunc using fun n => exists_bounded_dirichlet_competitor r Q hK hr hQ (U n)
  have hdist (W : dirichletTestFields Ω) :
      ‖F.derivL2 f W - Z.2‖ ^ 2 = 2 * vectorDirichletFunctional g f Q W + ‖Z.2‖ ^ 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (x := F.derivL2 f W),
      F.inner_derivL2, real_inner_comm Z.2 (F.derivL2 f W), hsol W, vectorDirichletFunctional]
    ring
  have hdist' (n : ℕ) : ‖F.derivL2 f (V n) - Z.2‖ ≤ ‖F.derivL2 f (U n) - Z.2‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hdist, hdist]
    linarith only [hfunc n]
  have hdV : Tendsto (fun n => F.derivL2 f (V n)) atTop (𝓝 Z.2) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hdist' (tendsto_iff_norm_sub_tendsto_zero.mp hd))
  have hdiff : Tendsto (fun n => F.valueL2 f (V n) - F.valueL2 f (U n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hgrad : Tendsto (fun n => ‖F.derivL2 f (V n) - F.derivL2 f (U n)‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hdV.sub hd).norm
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hgrad.const_mul 2)
    intro n
    have hh := norm_valueL2_sub_sq_le F h (V n) (U n)
    rw [← norm_derivL2_sub_sq F (V n) (U n)] at hh
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).mp
      (by nlinarith only [hh])
  have hvV : Tendsto (fun n => F.valueL2 f (V n)) atTop (𝓝 Z.1) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add hv
  obtain ⟨j, _, hj⟩ := (tendstoInMeasure_of_tendsto_Lp hvV).exists_seq_tendsto_ae
  have hval (n : ℕ) : ⇑(F.valueL2 f (V n)) =ᵐ[μ]
      fun x => Real.exp (f x / 2) • F.coords x ((V n).val x) :=
    (F.weightedCoords_memLp f _ (dirichletTestFields_hasCompactSupport (V n))).coeFn_toLp
  filter_upwards [hj, ae_all_iff.mpr hval] with x hx hvalx
  apply le_of_tendsto hx.norm
  refine .of_forall fun n => ?_
  rw [hvalx, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hn := F.coords_norm_sq x ((V (j n)).val x)
  exact (by simpa only [← hn, Real.sqrt_sq (norm_nonneg _)] using hbound (j n) x)

/-- The normalized complete soliton specialization. -/
theorem NormalizedSmoothSoliton.weak_dirichlet_barrier (h : NormalizedSmoothSoliton g f)
    (r : C^∞⟮I₄, M; ℝ⟯) (Q : Vec) {K : ℝ} (hK : 0 < K) (hr : ∀ x, 0 < r x)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ K * (-weightedLaplacian g (-f) r x))
    {Z : Lp (EuclideanSpace ℝ ι) 2 μ × Lp (EuclideanSpace ℝ (ι × ι)) 2 μ}
    (hZ : Z ∈ F.dirichletGraph f Ω)
    (hsol : ∀ W : dirichletTestFields Ω, inner ℝ Z.2 (F.derivL2 f W) =
      -∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ) :
    ∀ᵐ x ∂μ, ‖Z.1 x‖ ≤ Real.exp (f x / 2) * ((K + 1) * r x) :=
  h.toChart.weak_dirichlet_barrier F r Q hK hr hQ hZ hsol

/-- The weighted power estimate with a constant linear in the forcing bound.
Scaling the scalar barrier permits direct application to small forcing errors. -/
theorem PositiveSolitonChart.weak_dirichlet_power_bound (h : PositiveSolitonChart g f)
    (Q : Vec) {e a B : ℝ} (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1))
    {Z : Lp (EuclideanSpace ℝ ι) 2 μ × Lp (EuclideanSpace ℝ (ι × ι)) 2 μ}
    (hZ : Z ∈ F.dirichletGraph f Ω)
    (hsol : ∀ W : dirichletTestFields Ω, inner ℝ Z.2 (F.derivL2 f W) =
      -∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ) :
    ∀ᵐ x ∂μ, ‖Z.1 x‖ ≤ Real.exp (f x / 2) * ((4 * B / e) * (a + f x) ^ (-e)) := by
  obtain ⟨r, hr, hL⟩ := h.exists_power_barrier he ha
  let k := 2 * B / e
  have hk : 0 < k := div_pos (mul_pos two_pos hB) he
  have hbase (x : M) : 0 < a + f x := by linarith [h.potential_nonneg x]
  have hrpos (x : M) : 0 < (k • r) x := by
    change 0 < k * r x
    rw [hr]
    exact mul_pos hk (Real.rpow_pos_of_pos (hbase x) _)
  have hF (x : M) : Real.sqrt (g.inner x (Q x) (Q x)) ≤
      1 * (-weightedLaplacian g (-f) (k • r) x) := by
    rw [one_mul, weightedLaplacian_const_smul, ← mul_neg]
    refine (hQ x).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hL x) hk.le))
    dsimp [k]
    field_simp
  filter_upwards [h.weak_dirichlet_barrier F (k • r) Q zero_lt_one hrpos hF hZ hsol] with x hx
  change _ ≤ Real.exp (f x / 2) * ((1 + 1) * (k * r x)) at hx
  rw [hr] at hx
  convert hx using 1
  dsimp [k]
  ring

/-- The normalized complete soliton specialization. -/
theorem NormalizedSmoothSoliton.weak_dirichlet_power_bound (h : NormalizedSmoothSoliton g f)
    (Q : Vec) {e a B : ℝ} (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 < B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1))
    {Z : Lp (EuclideanSpace ℝ ι) 2 μ × Lp (EuclideanSpace ℝ (ι × ι)) 2 μ}
    (hZ : Z ∈ F.dirichletGraph f Ω)
    (hsol : ∀ W : dirichletTestFields Ω, inner ℝ Z.2 (F.derivL2 f W) =
      -∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ) :
    ∀ᵐ x ∂μ, ‖Z.1 x‖ ≤ Real.exp (f x / 2) * ((4 * B / e) * (a + f x) ^ (-e)) :=
  h.toChart.weak_dirichlet_power_bound F Q he ha hB hQ hZ hsol

/-- A zero-boundary solution on every potential sublevel with power decay independent
of the level. This estimate already holds for the Sobolev solution, without assuming
smoothness of the boundary or classical elliptic regularity. -/
theorem NormalizedSmoothSoliton.exists_bounded_weak_dirichlet (h : NormalizedSmoothSoliton g f)
    (Q : Vec) {e a B : ℝ} (he : 0 < e) (ha : 2 * (1 + e) ≤ a) (hB : 0 ≤ B)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1)) (t : ℝ) :
    ∃ Z ∈ F.dirichletGraph f {x : M | f x < t},
      (∀ W : dirichletTestFields {x : M | f x < t}, inner ℝ Z.2 (F.derivL2 f W) =
        -∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ) ∧
      ∀ᵐ x ∂μ, ‖Z.1 x‖ ≤ Real.exp (f x / 2) * ((2 + 2 * B / e) * (a + f x) ^ (-e)) := by
  obtain ⟨Z, ⟨hZ, hsol⟩, _⟩ := h.existsUnique_dirichlet_solution F Q t
  obtain ⟨r, hr, hL⟩ := h.toChart.exists_power_barrier he ha
  let k := 2 * B / e
  have hk : 0 ≤ k := div_nonneg (mul_nonneg zero_le_two hB) he.le
  have hbase (x : M) : 0 < a + f x := by linarith [h.toChart.potential_nonneg x]
  have hrpos (x : M) : 0 < r x := (hr x).symm ▸ Real.rpow_pos_of_pos (hbase x) _
  have hF (x : M) : Real.sqrt (g.inner x (Q x) (Q x)) ≤
      (1 + k) * (-weightedLaplacian g (-f) r x) := by
    have hp := Real.rpow_pos_of_pos (hbase x) (-e - 1)
    have hpos := (mul_nonneg (by linarith : 0 ≤ e / 2) hp.le).trans (hL x)
    have hmul := mul_le_mul_of_nonneg_left (hL x) hk
    have heq : k * (e / 2 * (a + f x) ^ (-e - 1)) = B * (a + f x) ^ (-e - 1) := by
      dsimp [k]
      field_simp
    rw [heq] at hmul
    exact (hQ x).trans (hmul.trans (mul_le_mul_of_nonneg_right (by linarith) hpos))
  refine ⟨Z, hZ, hsol, ?_⟩
  filter_upwards [h.weak_dirichlet_barrier F r Q (show 0 < 1 + k by linarith) hrpos hF hZ hsol]
    with x hx
  rw [hr x] at hx
  convert hx using 1
  dsimp [k]
  ring

end BryantBlueprint
