/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularAbsoluteValue
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.LpNormalCompositionLimit
import RicciFlow.Analysis.Sobolev.DirichletContractions
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.HilbertBoundedGraphClosure

/-!
# Normal contractions and positive thresholds in the completed Dirichlet space

Smooth zero-preserving contractions decrease the actual gradient energy. Bounded
Hilbert graph limits extend this to normal profile limits. Level reflection then
constructs the positive threshold with the energy pairing needed for testing.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I_hs M g)

private def smoothNormalComp (u : SmoothScalarDirichlet g) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) : SmoothScalarDirichlet g where
  toFun := φ ∘ u.toFun
  smooth := hφ.contMDiff.comp u.smooth
  interior_support := (tsupport_comp_subset hφ0 u.toFun).trans u.interior_support

private theorem smoothNormalComp_toLp (u : SmoothScalarDirichlet g) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφL : LipschitzWith 1 φ) :
    smoothToLpDirichlet g (smoothNormalComp g u φ hφ hφ0) =
      hφL.compLp hφ0 (smoothToLpDirichlet g u) := by
  apply Lp.ext
  have hu : (smoothToLpDirichlet g u : M → ℝ) =ᵐ[riemannianVolumeMeasure I_hs M g] u.toFun :=
    MemLp.coeFn_toLp u.memLp_two
  have hv : (smoothToLpDirichlet g (smoothNormalComp g u φ hφ hφ0) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I_hs M g] (φ ∘ u.toFun) :=
    MemLp.coeFn_toLp (smoothNormalComp g u φ hφ hφ0).memLp_two
  filter_upwards [hv, hφL.coeFn_compLp hφ0 (smoothToLpDirichlet g u), hu] with x hvx hcx hux
  simp only [hvx, hcx, Function.comp_apply, hux]

private theorem smoothToLp_norm_sq (u : SmoothScalarDirichlet g) :
    ‖smoothToLpDirichlet g u‖ ^ 2 =
      ∫ x, u.toFun x * u.toFun x ∂riemannianVolumeMeasure I_hs M g := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  have hu : (smoothToLpDirichlet g u : M → ℝ) =ᵐ[riemannianVolumeMeasure I_hs M g] u.toFun :=
    MemLp.coeFn_toLp u.memLp_two
  filter_upwards [hu] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial]

private theorem smoothNormalComp_energy_le (u : SmoothScalarDirichlet g) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφL : LipschitzWith 1 φ) :
    ‖smoothNormalComp g u φ hφ hφ0‖ ^ 2 -
        ‖smoothToLpDirichlet g (smoothNormalComp g u φ hφ hφ0)‖ ^ 2 ≤
      ‖u‖ ^ 2 - ‖smoothToLpDirichlet g u‖ ^ 2 := by
  let v := smoothNormalComp g u φ hφ hφ0
  have hφd (x : ℝ) : |deriv φ x| ≤ 1 := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using norm_deriv_le_of_lipschitz hφL (x₀ := x)
  have hgrad (x : M) : gradientFun g v.toFun x =
      deriv φ (u.toFun x) • gradientFun g u.toFun x :=
    gradientFun_comp g (hφ.differentiable (by simp) _) (u.smooth.mdifferentiable (by simp) x)
  have he (x : M) : g.inner x (gradientFun g v.toFun x) (gradientFun g v.toFun x) ≤
      g.inner x (gradientFun g u.toFun x) (gradientFun g u.toFun x) := by
    rw [hgrad]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hd := hφd (u.toFun x)
    have hg := SmoothRiemannianMetric_inner_self_nonneg g x (gradientFun g u.toFun x)
    have hd2 : (deriv φ (u.toFun x)) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (deriv φ (u.toFun x)), abs_nonneg (deriv φ (u.toFun x))]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd2) hg]
  change ‖v‖ ^ 2 - ‖smoothToLpDirichlet g v‖ ^ 2 ≤ _
  rw [smoothToLp_norm_sq, smoothToLp_norm_sq, v.norm_sq_eq_inner_self,
    u.norm_sq_eq_inner_self, interiorSmoothScalarH1Inner_def, interiorSmoothScalarH1Inner_def]
  have hi := integral_mono (v.integrable_inner_grad v) (u.integrable_inner_grad u) he
  linarith

private theorem smoothNormalComp_norm_le (u : SmoothScalarDirichlet g) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφL : LipschitzWith 1 φ) :
    ‖smoothNormalComp g u φ hφ hφ0‖ ≤ ‖u‖ := by
  have he := smoothNormalComp_energy_le g u φ hφ hφ0 hφL
  have hmass : ‖smoothToLpDirichlet g (smoothNormalComp g u φ hφ hφ0)‖ ≤
      ‖smoothToLpDirichlet g u‖ := by
    rw [smoothNormalComp_toLp g u φ hφ hφ0 hφL]
    simpa only [NNReal.coe_one, one_mul] using hφL.norm_compLp_le hφ0 (smoothToLpDirichlet g u)
  nlinarith [norm_nonneg (smoothNormalComp g u φ hφ hφ0), norm_nonneg u,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hmass]

private theorem exists_preimage_energy_le_of_limit (v : ℕ → H1ComplDirichlet g)
    (f : L2) (a : ℕ → ℝ) {C B : ℝ} (hB : ∀ j, ‖v j‖ ≤ B)
    (ha : Tendsto a atTop (𝓝 C))
    (henergy : ∀ j, ‖v j‖ ^ 2 - ‖H1ComplDirichletToLp g (v j)‖ ^ 2 ≤ a j)
    (hf : Tendsto (fun j => H1ComplDirichletToLp g (v j)) atTop (𝓝 f)) :
    ∃ w : H1ComplDirichlet g, H1ComplDirichletToLp g w = f ∧
      ‖w‖ ^ 2 - ‖f‖ ^ 2 ≤ C ∧ ‖w‖ ≤ B := by
  let b (j : ℕ) := Real.sqrt (‖H1ComplDirichletToLp g (v j)‖ ^ 2 + a j)
  have hb : Tendsto b atTop (𝓝 (Real.sqrt (‖f‖ ^ 2 + C))) :=
    (hf.norm.pow 2 |>.add ha).sqrt
  have hv (j : ℕ) : ‖(ContinuousLinearMap.id ℝ (H1ComplDirichlet g)) (v j)‖ ≤ b j := by
    apply Real.le_sqrt_of_sq_le
    change ‖v j‖ ^ 2 ≤ ‖H1ComplDirichletToLp g (v j)‖ ^ 2 + a j
    linarith [henergy j]
  obtain ⟨w, hw, hwn, hwb⟩ := Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit
    (H1ComplDirichletToLp g) (ContinuousLinearMap.id ℝ (H1ComplDirichlet g)) v hB hf hb hv
  have hC : 0 ≤ ‖f‖ ^ 2 + C := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (hf.norm.pow 2 |>.add ha)
    intro j
    linarith [henergy j, sq_nonneg ‖v j‖]
  have hsq := Real.sq_sqrt hC
  change ‖w‖ ≤ Real.sqrt (‖f‖ ^ 2 + C) at hwb
  refine ⟨w, hw, ?_, hwn⟩
  nlinarith [norm_nonneg w, Real.sqrt_nonneg (‖f‖ ^ 2 + C)]

private theorem norm_smoothToH1 (u : SmoothScalarDirichlet g) :
    ‖smoothToH1ComplDirichlet g u‖ = ‖u‖ := UniformSpace.Completion.norm_coe u

theorem exists_dirichlet_smooth_normal_contraction (u : H1ComplDirichlet g) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφL : LipschitzWith 1 φ) :
    ∃ w : H1ComplDirichlet g,
      H1ComplDirichletToLp g w = hφL.compLp hφ0 (H1ComplDirichletToLp g u) ∧
      ‖w‖ ^ 2 - ‖H1ComplDirichletToLp g w‖ ^ 2 ≤
        ‖u‖ ^ 2 - ‖H1ComplDirichletToLp g u‖ ^ 2 ∧ ‖w‖ ≤ ‖u‖ := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (denseRange_smoothToH1ComplDirichlet g u)
  choose f hf using hv
  let U (j : ℕ) := smoothToH1ComplDirichlet g (f j)
  have hU : Tendsto U atTop (𝓝 u) := by simpa only [U, hf] using hlim
  let W (j : ℕ) := smoothToH1ComplDirichlet g (smoothNormalComp g (f j) φ hφ hφ0)
  let J := H1ComplDirichletToLp g
  obtain ⟨C, hC⟩ := hU.cauchySeq.isBounded_range.exists_norm_le
  have hW (j : ℕ) : ‖W j‖ ≤ C := by
    have h := smoothNormalComp_norm_le g (f j) φ hφ hφ0 hφL
    have he : ‖W j‖ ≤ ‖U j‖ := by
      simpa only [W, U, norm_smoothToH1] using h
    exact he.trans (hC (U j) (mem_range_self j))
  have hscalar : Tendsto (fun j => J (W j)) atTop (𝓝 (hφL.compLp hφ0 (J u))) := by
    have h := ((hφL.continuous_compLp hφ0).tendsto (J u)).comp
      ((J.continuous.tendsto u).comp hU)
    convert h using 1
    funext j
    change H1ComplDirichletToLp g
      (smoothToH1ComplDirichlet g (smoothNormalComp g (f j) φ hφ hφ0)) = _
    rw [H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    change _ = hφL.compLp hφ0 (H1ComplDirichletToLp g (smoothToH1ComplDirichlet g (f j)))
    rw [H1ComplDirichletToLp_smoothToH1ComplDirichlet]
    exact smoothNormalComp_toLp g (f j) φ hφ hφ0 hφL
  have ha : Tendsto (fun j => ‖U j‖ ^ 2 - ‖J (U j)‖ ^ 2) atTop
      (𝓝 (‖u‖ ^ 2 - ‖J u‖ ^ 2)) :=
    (hU.norm.pow 2).sub (((J.continuous.tendsto u).comp hU).norm.pow 2)
  have he (j : ℕ) : ‖W j‖ ^ 2 - ‖J (W j)‖ ^ 2 ≤ ‖U j‖ ^ 2 - ‖J (U j)‖ ^ 2 := by
    simpa only [W, U, J, norm_smoothToH1,
      H1ComplDirichletToLp_smoothToH1ComplDirichlet] using
      smoothNormalComp_energy_le g (f j) φ hφ hφ0 hφL
  obtain ⟨w, hw, hwe, _⟩ := exists_preimage_energy_le_of_limit g W _ _ hW ha he hscalar
  refine ⟨w, hw, by simpa only [hw] using hwe, ?_⟩
  have hm : ‖J w‖ ≤ ‖J u‖ := by
    rw [show J w = hφL.compLp hφ0 (J u) from hw]
    simpa only [NNReal.coe_one, one_mul] using hφL.norm_compLp_le hφ0 (J u)
  rw [← hw] at hwe
  have hm2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hm
  nlinarith [norm_nonneg w, norm_nonneg u]

theorem exists_dirichlet_normal_profile_limit
    (u : H1ComplDirichlet g) {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hs : ∀ j, ContDiff ℝ ∞ (φ j)) (h0 : ∀ j, φ j 0 = 0)
    (hl : ∀ j, LipschitzWith 1 (φ j)) (hp : LipschitzWith 1 ψ) (hp0 : ψ 0 = 0)
    (hlim : ∀ t, Tendsto (fun j => φ j t) atTop (𝓝 (ψ t))) :
    ∃ w : H1ComplDirichlet g,
      H1ComplDirichletToLp g w = hp.compLp hp0 (H1ComplDirichletToLp g u) ∧
      ‖w‖ ^ 2 - ‖H1ComplDirichletToLp g w‖ ^ 2 ≤
        ‖u‖ ^ 2 - ‖H1ComplDirichletToLp g u‖ ^ 2 ∧ ‖w‖ ≤ ‖u‖ := by
  let J := H1ComplDirichletToLp g
  choose W hW he hn using fun j => exists_dirichlet_smooth_normal_contraction
    g u (φ j) (hs j) (h0 j) (hl j)
  have hscalar : Tendsto (fun j => J (W j)) atTop (𝓝 (hp.compLp hp0 (J u))) := by
    have h := tendsto_compLp_of_normal_profiles hl h0 hp hp0 hlim (J u)
    exact h.congr' (Eventually.of_forall (fun j => (hW j).symm))
  obtain ⟨w, hw, hwe, hwn⟩ := exists_preimage_energy_le_of_limit g W _
    (fun _ => ‖u‖ ^ 2 - ‖J u‖ ^ 2) hn tendsto_const_nhds he hscalar
  exact ⟨w, hw, by simpa only [hw] using hwe, hwn⟩


theorem exists_dirichlet_level_reflection
    (u : H1ComplDirichlet g) {c : ℝ} (hc : 0 ≤ c) :
    ∃ z : H1ComplDirichlet g,
      (H1ComplDirichletToLp g z : M → ℝ) =ᵐ[riemannianVolumeMeasure I_hs M g]
        (fun x => c - |H1ComplDirichletToLp g u x - c|) ∧
      ‖z‖ ^ 2 - ‖H1ComplDirichletToLp g z‖ ^ 2 ≤
        ‖u‖ ^ 2 - ‖H1ComplDirichletToLp g u‖ ^ 2 := by
  have hp : LipschitzWith 1 (fun t : ℝ => c - |t - c|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_left, Real.dist_eq, NNReal.coe_one, one_mul,
      sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - c) (y - c)
  have hp0 : c - |(0 : ℝ) - c| = 0 := by simp [abs_of_nonneg hc]
  let φ (j : ℕ) (t : ℝ) := Real.smoothAbs (1 / ((j : ℝ) + 1)) (-c) -
    Real.smoothAbs (1 / ((j : ℝ) + 1)) (t - c)
  have hs (j : ℕ) : ContDiff ℝ ∞ (φ j) :=
    contDiff_const.sub ((Real.smoothAbs.contDiff _).comp (contDiff_id.sub contDiff_const))
  have h0 (j : ℕ) : φ j 0 = 0 := by simp only [φ, zero_sub, sub_self]
  have hl (j : ℕ) : LipschitzWith 1 (φ j) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [φ, dist_sub_left, dist_sub_right] using
      (Real.smoothAbs.lipschitzWith (1 / ((j : ℝ) + 1))).dist_le_mul (x - c) (y - c)
  have hlim (t : ℝ) : Tendsto (fun j => φ j t) atTop (𝓝 (c - |t - c|)) := by
    have h := (Real.smoothAbs_normalized_tendsto (-c)).sub
      (Real.smoothAbs_normalized_tendsto (t - c))
    simpa only [sub_sub_sub_cancel_right, abs_neg, abs_of_nonneg hc, φ] using h
  obtain ⟨z, hz, hze, _⟩ := exists_dirichlet_normal_profile_limit
    g u hs h0 hl hp hp0 hlim
  refine ⟨z, ?_, hze⟩
  rw [hz]
  exact hp.coeFn_compLp hp0 _

theorem exists_dirichlet_positive_threshold
    (u : H1ComplDirichlet g) {c : ℝ} (hc : 0 ≤ c) :
    ∃ w : H1ComplDirichlet g,
      (H1ComplDirichletToLp g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I_hs M g]
        (fun x => max (H1ComplDirichletToLp g u x - c) 0) ∧
      ‖w‖ ^ 2 - ‖H1ComplDirichletToLp g w‖ ^ 2 ≤
        inner ℝ u w - inner ℝ (H1ComplDirichletToLp g u) (H1ComplDirichletToLp g w) := by
  obtain ⟨z, hz, hze⟩ := exists_dirichlet_level_reflection g u hc
  let J := H1ComplDirichletToLp g
  let w := (1 / 2 : ℝ) • (u - z)
  have hzeq : z = u - (2 : ℝ) • w := by dsimp [w]; module
  refine ⟨w, ?_, ?_⟩
  · have heq : J w = (1 / 2 : ℝ) • (J u - J z) := by simp only [w, map_smul, map_sub]
    rw [heq]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (J u - J z), Lp.coeFn_sub (J u) (J z), hz]
      with x hsm hsub hxz
    rw [hsm, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hxz]
    by_cases hx : 0 ≤ J u x - c
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · rw [max_eq_right (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hx)]
      ring
  · change ‖z‖ ^ 2 - ‖J z‖ ^ 2 ≤ ‖u‖ ^ 2 - ‖J u‖ ^ 2 at hze
    rw [hzeq, map_sub, map_smul, norm_sub_sq_real, norm_sub_sq_real] at hze
    simp only [norm_smul, Real.norm_ofNat, real_inner_smul_right] at hze
    change ‖w‖ ^ 2 - ‖J w‖ ^ 2 ≤ inner ℝ u w - inner ℝ (J u) (J w)
    nlinarith


end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
