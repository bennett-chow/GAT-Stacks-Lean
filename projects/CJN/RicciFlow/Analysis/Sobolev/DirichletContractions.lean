/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletWeightedResolvent
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Analysis.Calculus.SmoothTransition
import DifferentialGeometry.Analysis.InnerProductSpace.WeakCompactness
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletSeparability

/-!
# Absolute-value contraction in the Dirichlet Sobolev space

Smooth Lipschitz compositions are extended through smooth approximation and
weak compactness. Smooth absolute-value approximations then give the exact
absolute-value representative in the Dirichlet H¹ completion.
-/

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.InnerProductSpace
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)

private def smoothDirichlet_comp (u : SmoothScalarDirichlet g) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) : SmoothScalarDirichlet g where
  toFun := φ ∘ u.toFun
  smooth := hφ.contMDiff.comp u.smooth
  interior_support := (tsupport_comp_subset hφ0 u.toFun).trans u.interior_support

private theorem smoothDirichlet_comp_norm_le (u : SmoothScalarDirichlet g) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφL : LipschitzWith 1 φ) :
    ‖smoothDirichlet_comp g u φ hφ hφ0‖ ≤ ‖u‖ := by
  let v := smoothDirichlet_comp g u φ hφ hφ0
  have hφbd (x : ℝ) : |φ x| ≤ |x| := by
    simpa only [hφ0, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] using hφL.dist_le_mul x 0
  have hφd (x : ℝ) : |deriv φ x| ≤ 1 := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using norm_deriv_le_of_lipschitz hφL (x₀ := x)
  have hgrad (x : M) : gradientFun g v.toFun x =
      deriv φ (u.toFun x) • gradientFun g u.toFun x :=
    gradientFun_comp g (hφ.differentiable (by simp) _) (u.smooth.mdifferentiable (by simp) x)
  have hmass (x : M) : v.toFun x * v.toFun x ≤ u.toFun x * u.toFun x := by
    have h := hφbd (u.toFun x)
    change φ (u.toFun x) * φ (u.toFun x) ≤ _
    nlinarith [sq_abs (φ (u.toFun x)), sq_abs (u.toFun x), abs_nonneg (φ (u.toFun x))]
  have henergy (x : M) : g.inner x (gradientFun g v.toFun x) (gradientFun g v.toFun x) ≤
      g.inner x (gradientFun g u.toFun x) (gradientFun g u.toFun x) := by
    rw [hgrad]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hd := hφd (u.toFun x)
    have hg := SmoothRiemannianMetric_inner_self_nonneg g x (gradientFun g u.toFun x)
    have hd2 : (deriv φ (u.toFun x)) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (deriv φ (u.toFun x)), abs_nonneg (deriv φ (u.toFun x))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd2) hg]
  have hnorm : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [v.norm_sq_eq_inner_self, u.norm_sq_eq_inner_self, interiorSmoothScalarH1Inner_def,
      interiorSmoothScalarH1Inner_def]
    apply add_le_add
    · exact integral_mono (v.integrable_mul v) (u.integrable_mul u) hmass
    · exact integral_mono (v.integrable_inner_grad v) (u.integrable_inner_grad u) henergy
  exact (sq_le_sq₀ (norm_nonneg v) (norm_nonneg u)).mp hnorm

local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I_hs M g)

private theorem exists_H1_lift_of_norm_controlled_L2_limit
    (v : ℕ → H1ComplDirichlet g) (f : L2) (a : ℕ → ℝ) {C : ℝ}
    (ha : Tendsto a atTop (𝓝 C)) (hva : ∀ j, ‖v j‖ ≤ a j)
    (hf : Tendsto (fun j => H1ComplDirichletToLp g (v j)) atTop (𝓝 f)) :
    ∃ w : H1ComplDirichlet g, H1ComplDirichletToLp g w = f ∧ ‖w‖ ≤ C := by
  obtain ⟨B, hB⟩ := ha.bddAbove_range
  obtain ⟨φ, w, hφ, hw⟩ :=
    exists_weakly_convergent_subsequence_of_norm_bounded
      v (fun j => (hva j).trans (hB (mem_range_self j)))
  refine ⟨w, ?_, ?_⟩
  · apply ext_inner_right ℝ
    intro z
    have hpair (u : H1ComplDirichlet g) : inner ℝ u (resolventDirichlet g z) =
        inner ℝ (H1ComplDirichletToLp g u) z := by
      calc
        inner ℝ u (resolventDirichlet g z) = inner ℝ (resolventDirichlet g z) u :=
          real_inner_comm _ _
        _ = _ := resolventDirichlet_inner_eq_lpFunctional g z u
    have hwz := hw (resolventDirichlet g z)
    simp_rw [hpair] at hwz
    exact tendsto_nhds_unique hwz
      ((hf.comp hφ.tendsto_atTop).inner tendsto_const_nhds)
  · have hC : 0 ≤ C := le_of_tendsto_of_tendsto' tendsto_const_nhds ha
      (fun j => (norm_nonneg (v j)).trans (hva j))
    have hbound (j : ℕ) : inner ℝ (v (φ j)) w ≤ a (φ j) * ‖w‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hva (φ j)) (norm_nonneg w))
    have hlim := le_of_tendsto_of_tendsto' (hw w)
      ((ha.comp hφ.tendsto_atTop).mul_const ‖w‖) hbound
    rw [real_inner_self_eq_norm_sq] at hlim
    nlinarith [norm_nonneg w]

private theorem exists_smooth_dirichlet_approx (u : H1ComplDirichlet g) :
    ∃ v : ℕ → SmoothScalarDirichlet g,
      Tendsto (fun j => smoothToH1ComplDirichlet g (v j)) atTop (𝓝 u) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (denseRange_smoothToH1ComplDirichlet g u)
  choose f hf using hv
  refine ⟨f, ?_⟩
  simpa only [hf] using hlim

private theorem norm_smoothToH1ComplDirichlet (u : SmoothScalarDirichlet g) :
    ‖smoothToH1ComplDirichlet g u‖ = ‖u‖ :=
  UniformSpace.Completion.norm_coe u

private theorem smoothToLpDirichlet_comp (u : SmoothScalarDirichlet g) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφL : LipschitzWith 1 φ) :
    smoothToLpDirichlet g (smoothDirichlet_comp g u φ hφ hφ0) =
      hφL.compLp hφ0 (smoothToLpDirichlet g u) := by
  apply Lp.ext
  have hu : (smoothToLpDirichlet g u : M → ℝ) =ᵐ[riemannianVolumeMeasure I_hs M g] u.toFun :=
    MemLp.coeFn_toLp u.memLp_two
  have hv : (smoothToLpDirichlet g (smoothDirichlet_comp g u φ hφ hφ0) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I_hs M g] (φ ∘ u.toFun) :=
    MemLp.coeFn_toLp (smoothDirichlet_comp g u φ hφ hφ0).memLp_two
  filter_upwards [hv, hφL.coeFn_compLp hφ0 (smoothToLpDirichlet g u), hu] with x hvx hcx hux
  simp only [hvx, hcx, Function.comp_apply, hux]

private theorem exists_H1_lift_comp_smooth (u : H1ComplDirichlet g) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφL : LipschitzWith 1 φ) :
    ∃ v : H1ComplDirichlet g,
      H1ComplDirichletToLp g v = hφL.compLp hφ0 (H1ComplDirichletToLp g u) ∧ ‖v‖ ≤ ‖u‖ := by
  obtain ⟨v, hv⟩ := exists_smooth_dirichlet_approx g u
  apply exists_H1_lift_of_norm_controlled_L2_limit g
    (fun j => smoothToH1ComplDirichlet g (smoothDirichlet_comp g (v j) φ hφ hφ0))
    _ (fun j => ‖v j‖)
  · simpa only [norm_smoothToH1ComplDirichlet] using hv.norm
  · intro j
    rw [norm_smoothToH1ComplDirichlet]
    exact smoothDirichlet_comp_norm_le g (v j) φ hφ hφ0 hφL
  · have hlim := ((hφL.continuous_compLp hφ0).tendsto (H1ComplDirichletToLp g u)).comp
      (((H1ComplDirichletToLp g).continuous.tendsto u).comp hv)
    convert hlim using 1
    funext j
    simp only [Function.comp_apply, H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact smoothToLpDirichlet_comp g (v j) φ hφ hφ0 hφL

private def smoothAbsZero (ε x : ℝ) : ℝ := Real.smoothAbs ε x - Real.smoothAbs ε 0

private theorem smoothAbsZero_contDiff (ε : ℝ) : ContDiff ℝ ∞ (smoothAbsZero ε) :=
  (Real.smoothAbs.contDiff ε).sub contDiff_const

private theorem smoothAbsZero_zero (ε : ℝ) : smoothAbsZero ε 0 = 0 := sub_self _

private theorem smoothAbsZero_lipschitz (ε : ℝ) : LipschitzWith 1 (smoothAbsZero ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [smoothAbsZero, dist_sub_right] using (Real.smoothAbs.lipschitzWith ε).dist_le_mul x y

private theorem smoothAbsZero_error {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |smoothAbsZero ε x - (|x|)| ≤ 2 * ε := by
  have hx := Real.smoothAbs.sub_abs_mem_Icc hε x
  have hzero := Real.smoothAbs.sub_abs_mem_Icc hε 0
  simp only [Set.mem_Icc, abs_zero, sub_zero] at hx hzero
  dsimp only [smoothAbsZero]
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hzero.1, hzero.2]

private theorem abs_lipschitz : LipschitzWith 1 (fun x : ℝ => |x|) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y

private theorem tendsto_smoothAbsZero_compLp (u : L2) :
    Tendsto (fun j : ℕ => (smoothAbsZero_lipschitz (1 / ((j : ℝ) + 1))).compLp
      (smoothAbsZero_zero _) u) atTop (𝓝 (abs_lipschitz.compLp (abs_zero) u)) := by
  let μ := riemannianVolumeMeasure I_hs M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hbound (j : ℕ) : ‖(smoothAbsZero_lipschitz (ε j)).compLp (smoothAbsZero_zero _) u -
      abs_lipschitz.compLp abs_zero u‖ ≤ B * (2 * ε j) := by
    apply Lp.norm_le_of_ae_bound (by positivity : 0 ≤ 2 * ε j)
    filter_upwards [Lp.coeFn_sub
      ((smoothAbsZero_lipschitz (ε j)).compLp (smoothAbsZero_zero _) u)
      (abs_lipschitz.compLp abs_zero u),
      (smoothAbsZero_lipschitz (ε j)).coeFn_compLp (smoothAbsZero_zero _) u,
      abs_lipschitz.coeFn_compLp abs_zero u] with x hsub hsm habs
    simp only [hsub, hsm, habs, Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs]
    exact smoothAbsZero_error (hε j) (u x)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  apply squeeze_zero (fun _ => norm_nonneg _) hbound
  simpa only [mul_zero] using (he.const_mul 2).const_mul B

/-- Absolute value has a unique Dirichlet H¹ representative and contracts its H¹ norm. -/
theorem exists_unique_abs_H1ComplDirichlet (u : H1ComplDirichlet g) :
    ∃! v : H1ComplDirichlet g,
      (H1ComplDirichletToLp g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I_hs M g]
        (fun x => |H1ComplDirichletToLp g u x|) ∧ ‖v‖ ≤ ‖u‖ := by
  choose v hv hnorm using fun j : ℕ => exists_H1_lift_comp_smooth g u
    (smoothAbsZero (1 / ((j : ℝ) + 1))) (smoothAbsZero_contDiff _) (smoothAbsZero_zero _)
      (smoothAbsZero_lipschitz _)
  have hlim : Tendsto (fun j => H1ComplDirichletToLp g (v j)) atTop
      (𝓝 (abs_lipschitz.compLp abs_zero (H1ComplDirichletToLp g u))) := by
    simp_rw [hv]
    exact tendsto_smoothAbsZero_compLp g (H1ComplDirichletToLp g u)
  obtain ⟨w, hw, hwn⟩ := exists_H1_lift_of_norm_controlled_L2_limit g v
    (abs_lipschitz.compLp abs_zero (H1ComplDirichletToLp g u)) (fun _ => ‖u‖)
      tendsto_const_nhds hnorm hlim
  have hwae : (H1ComplDirichletToLp g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I_hs M g]
        (fun x => |H1ComplDirichletToLp g u x|) := by
    rw [hw]
    exact abs_lipschitz.coeFn_compLp abs_zero (H1ComplDirichletToLp g u)
  refine ⟨w, ⟨hwae, hwn⟩, ?_⟩
  intro z hz
  apply H1ComplDirichletToLp_injective g
  exact Lp.ext (hz.1.trans hwae.symm)

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
