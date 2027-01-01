/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.ShortEndpointHessian
import HarmonicMaps.Geometry.Riemannian.GeodesicTaylor
import HarmonicMaps.Geometry.Riemannian.GradientDifferenceAlong
import HarmonicMaps.Geometry.Riemannian.FramedSquaredDistanceEndpoint
import HarmonicMaps.Geometry.Riemannian.HessianOperatorBounds
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import HarmonicMaps.Analysis.Calculus.ManifoldFiniteSum
import Mathlib.Analysis.InnerProductSpace.PiL2
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInjectivity
import HarmonicMaps.Geometry.Riemannian.RadialCurveLocal
import HarmonicMaps.Geometry.Riemannian.LocalParallelTransport
import HarmonicMaps.Geometry.Riemannian.FramedExponentialParallel
import HarmonicMaps.Geometry.Riemannian.LocalMovingCenterGradient
import HarmonicMaps.Analysis.LocalGraphTransform
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import HarmonicMaps.Geometry.Riemannian.OpenNormalChartBounds
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphCorestriction
import DifferentialGeometry.Geometry.Metric.RestrictionDistance

/-! # Signed squared-distance coordinates

The literal landmark map has controlled Hessian, Taylor remainder and parallel
differential variation. Its actual normal-coordinate derivative constructs a
quantitative inverse on an exact physical ball. Native differentials are
conditioned, and the same supplied physical inverse controls original distance.

Book: Chapter4, p:regularized_energy:distance_coordinates and
l:regularized_energy:distance_coordinate_taylor (V207 working revision).
No ambient completeness or curvature derivative bound is used. -/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem landmark_hessian_add_smooth
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (x : M) (v w : TangentSpace I x) :
    hessFun g (fun y => f y + h y) x v w =
      hessFun g f x v w + hessFun g h x v w := by
  have hgrad : (fun y => gradFun g (fun z => f z + h z) y) =
      (fun y => gradFun g f y) + (fun y => gradFun g h y) := by
    funext y
    exact Connection.gradFun_add g ((hf y).mdifferentiableAt (by simp))
      ((hh y).mdifferentiableAt (by simp))
  have hsum : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => f y + h y) := hf.add hh
  have hdf := (gradFun_contMDiff_total_section g hf x).mdifferentiableAt (by simp)
  have hdh := (gradFun_contMDiff_total_section g hh x).mdifferentiableAt (by simp)
  rw [hessFun_eq_cov_grad g hsum, hessFun_eq_cov_grad g hf,
    hessFun_eq_cov_grad g hh, hgrad,
    (LeviCivita g).isCovariantDerivativeOnUniv.add hdf hdh]
  simp only [add_apply, map_add]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem landmark_hessian_sub_local
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) (hx : x ∈ U)
    (v w : TangentSpace I x) :
    hessFun g (fun y => f y - h y) x v w =
      hessFun g f x v w - hessFun g h x v w := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ (I := I) hU hx hf
  obtain ⟨G, hG, hGh⟩ := exists_smooth_germ (I := I) hU hx hh
  have hsub : (fun y => F y - G y) =ᶠ[𝓝 x] fun y => f y - h y := by
    filter_upwards [hFf, hGh] with y hy hy'
    rw [hy, hy']
  rw [← hessFun_congr g hsub, ← hessFun_congr g hFf, ← hessFun_congr g hGh]
  have hfun : (fun y => F y - G y) = fun y => F y + ((-1 : ℝ) • G) y := by
    funext y
    simp only [Pi.smul_apply, neg_one_smul, sub_eq_add_neg]
  have hGneg : ContMDiff I 𝓘(ℝ, ℝ) ∞ ((-1 : ℝ) • G) := by
    change ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => (-1 : ℝ) • G y)
    exact (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun _ : M => (-1 : ℝ))).smul hG
  rw [hfun, landmark_hessian_add_smooth g hF hGneg,
    hessFun_smul]
  simp only [Pi.smul_apply, LinearMap.smul_apply, neg_one_smul, sub_eq_add_neg, LinearMap.neg_apply]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Cancel the common metric term before applying the metric Cauchy--Schwarz
inequality. The scalar Hessian bound has no dimension factor. -/
private theorem landmark_hessian_div_sub_bound
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U W : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hxU : x ∈ U)
    (hW : IsOpen W) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h W) (hxW : x ∈ W)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hfb : ∀ v : TangentSpace I x,
      |hessFun g f x v v - g.inner x v v| ≤ C * g.inner x v v)
    (hhb : ∀ v : TangentSpace I x,
      |hessFun g h x v v - g.inner x v v| ≤ C * g.inner x v v)
    (v w : TangentSpace I x) :
    |hessFun g (fun y => (f y - h y) / (2 * a)) x v w| ≤
      (C / a) * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
  let Z := (LeviCivita g).toFun (fun y => gradFun g f y) x v -
    (LeviCivita g).toFun (fun y => gradFun g h y) x v
  have hZ : Real.sqrt (g.inner x Z Z) ≤
      (C + C) * Real.sqrt (g.inner x v v) :=
    norm_covDeriv_grad_difference_le_of_hessian_bounds g hU hf hxU hW hh hxW
      hC hC hfb hhb v
  have hread : hessFun g f x v w - hessFun g h x v w = g.inner x Z w := by
    dsimp only [Z]
    rw [map_sub]
    change _ = g.inner x ((LeviCivita g).toFun (fun y => gradFun g f y) x v) w -
      g.inner x ((LeviCivita g).toFun (fun y => gradFun g h y) x v) w
    rw [← hessFun_eq_cov_local g hU hf hxU, ← hessFun_eq_cov_local g hW hh hxW]
  have hfun : (fun y => (f y - h y) / (2 * a)) =
      (2 * a)⁻¹ • (fun y => f y - h y) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hfun, hessFun_smul]
  simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [landmark_hessian_sub_local g (hU.inter hW)
    (hf.mono Set.inter_subset_left) (hh.mono Set.inter_subset_right) ⟨hxU, hxW⟩,
    hread, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) ha))]
  calc
    (2 * a)⁻¹ * |g.inner x Z w| ≤ (2 * a)⁻¹ *
        (Real.sqrt (g.inner x Z Z) * Real.sqrt (g.inner x w w)) :=
      mul_le_mul_of_nonneg_left (abs_inner_le_sqrt_mul_sqrt g x Z w) (by positivity)
    _ ≤ (2 * a)⁻¹ *
        (((C + C) * Real.sqrt (g.inner x v v)) * Real.sqrt (g.inner x w w)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hZ (Real.sqrt_nonneg _)) (by positivity)
    _ = (C / a) * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
      field_simp [ne_of_gt ha]
      ring

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A genuine signed landmark potential has the exact root differential and a
bilinear Hessian bound on the closed working ball, for the original metric.
The bound `‖e‖ ≤ 1` includes the zero vector and does not force positive dimension.
For an orthonormal frame one applies the same theorem to each unit model vector. -/
theorem signed_squaredDistance_landmark_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      ∀ e : E, ‖e‖ ≤ 1 →
      let yminus := framedExpMap g p (-(a • e))
      let yplus := framedExpMap g p (a • e)
      let fminus := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g yminus q).toReal ^ 2
      let fplus := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g yplus q).toReal ^ 2
      let φ := fun q => (fminus q - fplus q) / (2 * a)
      normalFrame g p (-(a • e)) ∈ expDomain g p ∧
      normalFrame g p (a • e) ∈ expDomain g p ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ (riemannianBallOf g p (a / 4)) ∧
      (∀ X : TangentSpace I p, mfderiv I 𝓘(ℝ, ℝ) φ p X =
        g.inner p (normalFrame g p e) X) ∧
      ∀ q ∈ riemannianClosedBallOf g p (a / 4),
        riemannianEDistOf g yminus q ≠ ⊤ ∧ riemannianEDistOf g yplus q ≠ ⊤ ∧
        ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ q ∧
        ∀ X Y : TangentSpace I q,
          |hessFun g φ q X Y| ≤ (25 / 16 : ℝ) * K ^ 2 * a *
            Real.sqrt (g.inner q X X) * Real.sqrt (g.inner q Y Y) := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨hρ, hρ16, hshort⟩ :=
    squaredDistance_hessian_bound_at_short_endpoint_on_buffered_uniform_ball
      g p₀ hK hι hinj hsec
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ e he
  let ym := framedExpMap g p (-(a • e))
  let yp := framedExpMap g p (a • e)
  let fm := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g ym q).toReal ^ 2
  let fp := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g yp q).toReal ^ 2
  let φ := fun q => (fm q - fp q) / (2 * a)
  change _ ∧ _ ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ _ ∧ _ ∧ _
  have hpbuffer : p ∈ riemannianBallOf g p₀ (5 / 4) :=
    hp.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨_, _, _, _, _, _, _, hip, _, _, _⟩ :=
    hshort p hpbuffer p 0 le_rfl hρ.le (by simp only [riemannianEDistOf_self,
      ENNReal.ofReal_zero, le_refl])
  have hnorm : ‖a • e‖ ≤ a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left he ha.le).trans_eq (mul_one a)
  have hzp : a • e ∈ Metric.ball (0 : E) (4 * ρ) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hnorm.trans_lt (by linarith)
  have hzm : -(a • e) ∈ Metric.ball (0 : E) (4 * ρ) := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hzp
  have hdomp := exp_dom_of_inj g p hip hzp
  have hdomm := exp_dom_of_inj g p hip hzm
  have hdp : riemannianEDistOf g p yp ≤ ENNReal.ofReal a := by
    have h := riemannianEDistOf_expMap_le g p hdomp
    rw [normalFrame_sqrt] at h
    exact h.trans (ENNReal.ofReal_le_ofReal hnorm)
  have hdm : riemannianEDistOf g p ym ≤ ENNReal.ofReal a := by
    have h := riemannianEDistOf_expMap_le g p hdomm
    rw [normalFrame_sqrt, norm_neg] at h
    exact h.trans (ENNReal.ofReal_le_ofReal hnorm)
  have hqbuffer (q : M) (hq : q ∈ riemannianClosedBallOf g p (a / 4)) :
      q ∈ riemannianBallOf g p₀ (5 / 4) := by
    calc
      riemannianEDistOf g p₀ q ≤
          riemannianEDistOf g p₀ p + riemannianEDistOf g p q :=
        riemannianEDistOf_triangle g p₀ p q
      _ ≤ ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal (a / 4) := add_le_add hp.le hq
      _ = ENNReal.ofReal (1 + a / 4) :=
        (ENNReal.ofReal_add zero_le_one (by positivity)).symm
      _ < ENNReal.ofReal (5 / 4 : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 5 / 4)).mpr
          (by linarith)
  have hend (q y : M) (hq : q ∈ riemannianClosedBallOf g p (a / 4))
      (hy : riemannianEDistOf g p y ≤ ENNReal.ofReal a) :
      riemannianEDistOf g q y ≤ ENNReal.ofReal (5 * a / 4) := by
    calc
      riemannianEDistOf g q y ≤
          riemannianEDistOf g q p + riemannianEDistOf g p y :=
        riemannianEDistOf_triangle g q p y
      _ ≤ ENNReal.ofReal (a / 4) + ENNReal.ofReal a := by
        rw [riemannianEDistOf_comm g q p]
        exact add_le_add hq hy
      _ = ENNReal.ofReal (5 * a / 4) := by
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ a / 4) ha.le]
        congr 1
        ring
  have hwindow (q : M) (hq : q ∈ riemannianClosedBallOf g p (a / 4)) :=
    And.intro
      (hshort q (hqbuffer q hq) ym (5 * a / 4) (by positivity) (by linarith)
        (hend q ym hq hdm))
      (hshort q (hqbuffer q hq) yp (5 * a / 4) (by positivity) (by linarith)
        (hend q yp hq hdp))
  have hφsmooth (q : M) (hq : q ∈ riemannianClosedBallOf g p (a / 4)) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ q := by
    obtain ⟨⟨_, _, _, hqm, hUm, _, _, _, _, hsm, _⟩,
        ⟨_, _, _, hqp, hUp, _, _, _, _, hsp, _⟩⟩ := hwindow q hq
    exact (((hsm q hqm).contMDiffAt (hUm.mem_nhds hqm)).sub
      ((hsp q hqp).contMDiffAt (hUp.mem_nhds hqp))).div_const (2 * a)
  have hroot : p ∈ riemannianClosedBallOf g p (a / 4) := by
    change riemannianEDistOf g p p ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  obtain ⟨⟨_, _, _, hpm, hom, _, _, him, hlm, hfm, _⟩,
      ⟨_, _, _, hpp, hop, _, _, hip', hlp', hfp, _⟩⟩ := hwindow p hroot
  have hpm4 : p ∈ riemannianBallOf g ym (4 * ρ) :=
    hpm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hpp4 : p ∈ riemannianBallOf g yp (4 * ρ) :=
    hpp.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hgm : gradFun g fm p = -(normalFrame g p (-(a • e))) :=
    gradient_squaredDistance_eq_neg_of_framedExpMap_eq g ym (by positivity)
      him hlm hpm4 ((injOn_framedExpMap_iff g p (4 * ρ)).mp hip)
      (normalFrame g p (-(a • e)))
      (by rw [normalFrame_sqrt, norm_neg]; exact hnorm.trans_lt (by linarith)) rfl
  have hgp : gradFun g fp p = -(normalFrame g p (a • e)) :=
    gradient_squaredDistance_eq_neg_of_framedExpMap_eq g yp (by positivity)
      hip' hlp' hpp4 ((injOn_framedExpMap_iff g p (4 * ρ)).mp hip)
      (normalFrame g p (a • e))
      (by rw [normalFrame_sqrt]; exact hnorm.trans_lt (by linarith)) rfl
  have hφeq : φ = (2 * a)⁻¹ • (fun q => fm q - fp q) := by
    funext q
    simp only [φ, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hgrad : gradFun g φ p = normalFrame g p e := by
    have hdfm : MDifferentiableAt I 𝓘(ℝ, ℝ) fm p :=
      ((hfm p hpm).contMDiffAt (hom.mem_nhds hpm)).mdifferentiableAt (by simp)
    have hdfp : MDifferentiableAt I 𝓘(ℝ, ℝ) fp p :=
      ((hfp p hpp).contMDiffAt (hop.mem_nhds hpp)).mdifferentiableAt (by simp)
    have hdiff : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun q => fm q - fp q) p := hdfm.sub hdfp
    rw [hφeq, Connection.gradFun_const_smul g _ hdiff,
      Connection.gradFun_sub g hdfm hdfp,
      hgm, hgp, map_neg, neg_neg]
    simp only [map_smul]
    rw [sub_neg_eq_add, ← add_smul, smul_smul]
    have hc : (2 * a)⁻¹ * (a + a) = 1 := by
      rw [show a + a = 2 * a by ring, inv_mul_cancel₀ (by positivity : 2 * a ≠ 0)]
    rw [hc, one_smul]
  refine ⟨hdomm, hdomp, ?_, ?_, ?_⟩
  · intro q hq
    have hqdist : riemannianEDistOf g p q < ENNReal.ofReal (a / 4) := hq
    exact (hφsmooth q hqdist.le).contMDiffWithinAt
  · intro X
    rw [← inner_gradFun g φ p X, hgrad]
  · intro q hq
    obtain ⟨⟨_, hfinm, _, hqm, hUm, _, _, _, _, hsm, hbm⟩,
        ⟨_, hfinp, _, hqp, hUp, _, _, _, _, hsp, hbp⟩⟩ := hwindow q hq
    refine ⟨hfinm, hfinp, hφsmooth q hq, ?_⟩
    intro X Y
    have h := landmark_hessian_div_sub_bound g hUm hsm hqm hUp hsp hqp ha
      (by positivity : 0 ≤ K ^ 2 * (5 * a / 4) ^ 2) hbm hbp X Y
    have hc : K ^ 2 * (5 * a / 4) ^ 2 / a = (25 / 16 : ℝ) * K ^ 2 * a := by
      field_simp [ne_of_gt ha]
      ring
    simpa only [φ, fm, fp, ym, yp, hc] using h

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private def distance_coordinate_component (g : SmoothRiemannianMetric I M)
    (p : M) (a : ℝ) (i : Fin (Module.finrank ℝ E)) (q : M) : ℝ :=
  ((1 / 2 : ℝ) * (riemannianEDistOf g
      (framedExpMap g p (-(a • (stdOrthonormalBasis ℝ E) i))) q).toReal ^ 2 -
    (1 / 2 : ℝ) * (riemannianEDistOf g
      (framedExpMap g p (a • (stdOrthonormalBasis ℝ E) i)) q).toReal ^ 2) / (2 * a)

/-- Signed landmark components reconstructed in the same pinned model as the
normal frame. On the genuine window the distances are finite and smooth. -/
def signedSquaredDistanceCoordinates (g : SmoothRiemannianMetric I M)
    (p : M) (a : ℝ) (q : M) : E :=
  ∑ i, distance_coordinate_component g p a i q • (stdOrthonormalBasis ℝ E) i

omit [FiniteDimensional ℝ E] in
private theorem distance_coordinate_inner_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (c : ι → ℝ) (i : ι) :
    inner ℝ (b i) (∑ j, c j • b j) = c i := by
  classical
  rw [inner_sum]
  simp only [inner_smul_right, b.inner_eq_ite]
  simp

omit [FiniteDimensional ℝ E] in
private theorem distance_coordinate_norm_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (c : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i, |c i| ≤ B) :
    ‖∑ i, c i • b i‖ ≤ Real.sqrt (Fintype.card ι) * B := by
  classical
  have hsquare : ‖∑ i, c i • b i‖ ^ 2 = ∑ i, c i ^ 2 := by
    rw [← b.sum_sq_inner_right]
    apply Finset.sum_congr rfl
    intro i _
    rw [distance_coordinate_inner_sum]
  have hbound : ∑ i, c i ^ 2 ≤ (Fintype.card ι : ℝ) * B ^ 2 := by
    calc
      ∑ i, c i ^ 2 ≤ ∑ _ : ι, B ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (c i)) hB).mpr (hc i)
      _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp
  rw [hsquare, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hbound

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual vector map vanishes at its root, has differential equal to the
inverse original normal frame there, and has the stated flat-target covariant
Hessian bound. The Hessian is written in the fixed orthonormal target basis
using the actual scalar coordinates of this same map. Dimension zero is allowed. -/
theorem signedSquaredDistanceCoordinates_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let Φ := signedSquaredDistanceCoordinates g p a
      let b := stdOrthonormalBasis ℝ E
      Φ p = 0 ∧ ContMDiffOn I 𝓘(ℝ, E) ∞ Φ (riemannianBallOf g p (a / 4)) ∧
      mvfderiv I Φ p = (normalFrame g p).symm.toContinuousLinearMap ∧
      (∀ X : TangentSpace I p,
        ‖mvfderiv I Φ p X‖ = Real.sqrt (g.inner p X X)) ∧
      ∀ q ∈ riemannianClosedBallOf g p (a / 4),
        ContMDiffAt I 𝓘(ℝ, E) ∞ Φ q ∧
        ∀ X Y : TangentSpace I q,
          ‖∑ i, hessFun g (fun z => inner ℝ (b i) (Φ z)) q X Y • b i‖ ≤
            (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a *
              Real.sqrt (g.inner q X X) * Real.sqrt (g.inner q Y Y) := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ
  let b := stdOrthonormalBasis ℝ E
  let f := distance_coordinate_component g p a
  let Φ := signedSquaredDistanceCoordinates g p a
  change Φ p = 0 ∧ ContMDiffOn I 𝓘(ℝ, E) ∞ Φ _ ∧ _ ∧ _ ∧ _
  have hscalar (i : Fin (Module.finrank ℝ E)) :=
    signed_squaredDistance_landmark_on_uniform_ball g p₀ hK hι hinj hsec
      p hp a ha haρ (b i) (by rw [b.norm_eq_one])
  have hroot : p ∈ riemannianClosedBallOf g p (a / 4) := by
    change riemannianEDistOf g p p ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have hsmooth (i : Fin (Module.finrank ℝ E)) (q : M)
      (hq : q ∈ riemannianClosedBallOf g p (a / 4)) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (f i) q := by
    obtain ⟨_, _, _, _, hpoint⟩ := hscalar i
    exact (hpoint q hq).2.2.1
  have hΦsmooth (q : M) (hq : q ∈ riemannianClosedBallOf g p (a / 4)) :
      ContMDiffAt I 𝓘(ℝ, E) ∞ Φ q := by
    change ContMDiffAt I 𝓘(ℝ, E) ∞ (fun z => ∑ i, f i z • b i) q
    exact ContMDiffAt.sum fun i _ => (hsmooth i q hq).smul contMDiffAt_const
  have hcoordinate (i : Fin (Module.finrank ℝ E)) :
      (fun q => inner ℝ (b i) (Φ q)) = f i := by
    funext q
    exact distance_coordinate_inner_sum b (fun j => f j q) i
  obtain ⟨hρ, _, hshort⟩ :=
    squaredDistance_hessian_bound_at_short_endpoint_on_buffered_uniform_ball
      g p₀ hK hι hinj hsec
  have hpbuffer : p ∈ riemannianBallOf g p₀ (5 / 4) :=
    hp.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨_, _, _, _, _, _, _, hip, hlp, _, _⟩ :=
    hshort p hpbuffer p 0 le_rfl hρ.le (by simp only [riemannianEDistOf_self,
      ENNReal.ofReal_zero, le_refl])
  have hzero (i : Fin (Module.finrank ℝ E)) : f i p = 0 := by
    have hnorm : ‖a • b i‖ = a := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, b.norm_eq_one, mul_one]
    have hzp : a • b i ∈ Metric.ball (0 : E) (4 * ρ) := by
      rw [Metric.mem_ball, dist_zero_right, hnorm]
      linarith
    have hzm : -(a • b i) ∈ Metric.ball (0 : E) (4 * ρ) := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hzp
    have hdp := norm_eq_riemannianEDist_framedExpMap g p hip hlp hzp
    have hdm := norm_eq_riemannianEDist_framedExpMap g p hip hlp hzm
    change ((1 / 2 : ℝ) *
        (riemannianEDistOf g (framedExpMap g p (-(a • b i))) p).toReal ^ 2 -
      (1 / 2 : ℝ) *
        (riemannianEDistOf g (framedExpMap g p (a • b i)) p).toReal ^ 2) / (2 * a) = 0
    rw [riemannianEDistOf_comm g (framedExpMap g p (-(a • b i))) p,
      riemannianEDistOf_comm g (framedExpMap g p (a • b i)) p,
      ← hdm, ← hdp, norm_neg, sub_self, zero_div]
  have hD : mvfderiv I Φ p = (normalFrame g p).symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro X
    have hdf (i : Fin (Module.finrank ℝ E)) :
        MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) p :=
      (hsmooth i p hroot).mdifferentiableAt (by simp)
    have hterm (i : Fin (Module.finrank ℝ E)) (_ : i ∈ Finset.univ) :
        MDifferentiableAt I 𝓘(ℝ, E) (fun q => f i q • b i) p :=
      (hdf i).smul mdifferentiableAt_const
    change mvfderiv I (fun q => ∑ i, f i q • b i) p X = (normalFrame g p).symm X
    rw [mvfderiv_fun_sum Finset.univ (fun i q => f i q • b i) hterm, sum_apply]
    calc
      ∑ i, mvfderiv I (fun q => f i q • b i) p X =
          ∑ i, g.inner p (normalFrame g p (b i)) X • b i := by
        apply Finset.sum_congr rfl
        intro i _
        have hmul := congrArg (fun D : TangentSpace I p →L[ℝ] E => D X)
          (mvfderiv_fun_smul (hdf i)
            (mdifferentiableAt_const :
              MDifferentiableAt I 𝓘(ℝ, E) (fun _ : M => b i) p))
        have hdi : mvfderiv I (f i) p X = g.inner p (normalFrame g p (b i)) X := by
          change mfderiv I 𝓘(ℝ, ℝ) (f i) p X = _
          exact (hscalar i).2.2.2.1 X
        simpa only [mvfderiv_const, smul_zero, zero_add, add_apply,
          ContinuousLinearMap.smulRight_apply, hdi] using hmul
      _ = ∑ i, inner ℝ (b i) ((normalFrame g p).symm X) • b i := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        rw [← normalFrame_inner g p (b i) ((normalFrame g p).symm X),
          ContinuousLinearEquiv.apply_symm_apply]
      _ = (normalFrame g p).symm X := b.sum_repr' _
  refine ⟨?_, ?_, hD, ?_, ?_⟩
  · change ∑ i, f i p • b i = 0
    simp only [hzero, zero_smul, Finset.sum_const_zero]
  · intro q hq
    have hqdist : riemannianEDistOf g p q < ENNReal.ofReal (a / 4) := hq
    exact (hΦsmooth q hqdist.le).contMDiffWithinAt
  · intro X
    rw [hD]
    have h := normalFrame_sqrt g p ((normalFrame g p).symm X)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  · intro q hq
    refine ⟨hΦsmooth q hq, ?_⟩
    intro X Y
    have hcomponent (i : Fin (Module.finrank ℝ E)) :
        |hessFun g (fun z => inner ℝ (b i) (Φ z)) q X Y| ≤
          (25 / 16 : ℝ) * K ^ 2 * a *
            Real.sqrt (g.inner q X X) * Real.sqrt (g.inner q Y Y) := by
      rw [hcoordinate i]
      exact ((hscalar i).2.2.2.2 q hq).2.2.2 X Y
    have h := distance_coordinate_norm_sum b
      (fun i => hessFun g (fun z => inner ℝ (b i) (Φ z)) q X Y)
      (by positivity : 0 ≤ (25 / 16 : ℝ) * K ^ 2 * a *
        Real.sqrt (g.inner q X X) * Real.sqrt (g.inner q Y Y)) hcomponent
    simp only [Fintype.card_fin] at h
    exact h.trans_eq (by ring)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual signed squared-distance landmark has a quadratic scalar
remainder on every buffered exponential segment. Both exponential-domain
membership and containment in the smooth potential window are derived. -/
theorem signed_squaredDistance_landmark_taylor_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      ∀ e : E, ‖e‖ ≤ 1 →
      let yminus := framedExpMap g p (-(a • e))
      let yplus := framedExpMap g p (a • e)
      let fminus := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g yminus q).toReal ^ 2
      let fplus := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g yplus q).toReal ^ 2
      let φ := fun q => (fminus q - fplus q) / (2 * a)
      ∀ y ∈ riemannianBallOf g p (a / 8), ∀ v : TangentSpace I y,
        Real.sqrt (g.inner y v v) ≤ a / 16 →
        v ∈ expDomain g y ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          expMap g y (t • v) ∈ riemannianBallOf g p (a / 4)) ∧
        |φ (expMap g y v) - φ y - mvfderiv I φ y v| ≤
          (25 / 32 : ℝ) * K ^ 2 * a * g.inner y v v := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ e he
  let ym := framedExpMap g p (-(a • e))
  let yp := framedExpMap g p (a • e)
  let fm := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g ym q).toReal ^ 2
  let fp := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g yp q).toReal ^ 2
  let φ := fun q => (fm q - fp q) / (2 * a)
  change ∀ y ∈ riemannianBallOf g p (a / 8), ∀ v : TangentSpace I y,
    Real.sqrt (g.inner y v v) ≤ a / 16 → _
  intro y hy v hv
  obtain ⟨_, _, hφ, _, hpoint⟩ :=
    signed_squaredDistance_landmark_on_uniform_ball g p₀ hK hι hinj hsec
      p hp a ha haρ e he
  have hφsmooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ
      (riemannianBallOf g p (a / 4)) := hφ
  have hρ16 : ρ ≤ 1 / 16 := min_le_left _ _
  have hρι : ρ ≤ ι / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hydist : riemannianEDistOf g p y < ENNReal.ofReal (a / 8) := hy
  have hyregion : y ∈ riemannianBallOf g p₀ (3 / 2) := by
    calc
      riemannianEDistOf g p₀ y ≤
          riemannianEDistOf g p₀ p + riemannianEDistOf g p y :=
        riemannianEDistOf_triangle g p₀ p y
      _ ≤ ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal (a / 8) :=
        add_le_add hp.le hydist.le
      _ = ENNReal.ofReal (1 + a / 8) :=
        (ENNReal.ofReal_add zero_le_one (by positivity)).symm
      _ < ENNReal.ofReal (3 / 2 : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3 / 2)).mpr
          (by linarith)
  have hi : InjOn (framedExpMap g y) (Metric.ball (0 : E) (ι / 2)) :=
    injOn_framedExpMap_ball_of_ofReal_lt_framedInjRadius g y
      (((ENNReal.ofReal_lt_ofReal_iff hι).mpr (by linarith : ι / 2 < ι)).trans_le
        (hinj y hyregion))
  have hvdom : v ∈ expDomain g y := by
    obtain ⟨z, rfl⟩ := (normalFrame g y).surjective v
    apply exp_dom_of_inj g y hi
    rw [Metric.mem_ball, dist_zero_right]
    rw [normalFrame_sqrt] at hv
    linarith
  have hsegment (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      expMap g y (t • v) ∈ riemannianBallOf g p (a / 4) := by
    have hd := riemannianEDistOf_expMap_le g y (smul_mem_expDomain hvdom ht)
    rw [sqrt_inner_smul, abs_of_nonneg ht.1] at hd
    have hlen : t * Real.sqrt (g.inner y v v) ≤ a / 16 := by
      calc
        _ ≤ 1 * Real.sqrt (g.inner y v v) :=
          mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)
        _ ≤ a / 16 := by simpa only [one_mul] using hv
    calc
      riemannianEDistOf g p (expMap g y (t • v)) ≤
          riemannianEDistOf g p y + riemannianEDistOf g y (expMap g y (t • v)) :=
        riemannianEDistOf_triangle g p y _
      _ ≤ ENNReal.ofReal (a / 8) + ENNReal.ofReal (a / 16) :=
        add_le_add hydist.le (hd.trans (ENNReal.ofReal_le_ofReal hlen))
      _ = ENNReal.ofReal (3 * a / 16) := by
        rw [← ENNReal.ofReal_add (by positivity : 0 ≤ a / 8)
          (by positivity : 0 ≤ a / 16)]
        congr 1
        ring
      _ < ENNReal.ofReal (a / 4) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < a / 4)).mpr (by linarith)
  have hopen : IsOpen (riemannianBallOf g p (a / 4)) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g p)
      continuous_const
  have hhess (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (w : TangentSpace I (expMap g y (t • v))) :
      |hessFun g φ (expMap g y (t • v)) w w| ≤
        ((25 / 16 : ℝ) * K ^ 2 * a) * g.inner (expMap g y (t • v)) w w := by
    have hqt : riemannianEDistOf g p (expMap g y (t • v)) <
        ENNReal.ofReal (a / 4) := hsegment t ht
    have hb := (hpoint _ hqt.le).2.2.2 w w
    have hsq : Real.sqrt (g.inner (expMap g y (t • v)) w w) *
        Real.sqrt (g.inner (expMap g y (t • v)) w w) =
        g.inner (expMap g y (t • v)) w w := by
      simpa only [pow_two] using
        Real.sq_sqrt (metric_inner_self_nonneg g (expMap g y (t • v)) w)
    calc
      _ ≤ ((25 / 16 : ℝ) * K ^ 2 * a) *
          Real.sqrt (g.inner (expMap g y (t • v)) w w) *
          Real.sqrt (g.inner (expMap g y (t • v)) w w) := hb
      _ = _ := by rw [mul_assoc, hsq]
  refine ⟨hvdom, hsegment, ?_⟩
  have hTaylor := abs_expMap_sub_linear_le_of_hessian_bound g hopen hφsmooth y v hvdom
    hsegment (by positivity : 0 ≤ (25 / 16 : ℝ) * K ^ 2 * a) hhess
  calc
    _ ≤ ((25 / 16 : ℝ) * K ^ 2 * a) / 2 * g.inner y v v := hTaylor
    _ = (25 / 32 : ℝ) * K ^ 2 * a * g.inner y v v := by ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem distance_coordinate_mvfderiv_sum {ι : Type*} [Fintype ι]
    (b : ι → E) (f : ι → M → ℝ) (y : M) (v : TangentSpace I y)
    (hdf : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) y) :
    mvfderiv I (fun q => ∑ i, f i q • b i) y v =
      ∑ i, mvfderiv I (f i) y v • b i := by
  classical
  have hterm (i : ι) (_ : i ∈ Finset.univ) :
      MDifferentiableAt I 𝓘(ℝ, E) (fun q => f i q • b i) y :=
    (hdf i).smul mdifferentiableAt_const
  rw [mvfderiv_fun_sum Finset.univ (fun i q => f i q • b i) hterm, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hmul := congrArg (fun D : TangentSpace I y →L[ℝ] E => D v)
    (mvfderiv_fun_smul (hdf i)
      (mdifferentiableAt_const :
        MDifferentiableAt I 𝓘(ℝ, E) (fun _ : M => b i) y))
  simpa only [mvfderiv_const, smul_zero, zero_add, add_apply,
    ContinuousLinearMap.smulRight_apply] using hmul

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same actual landmark coordinate map has the stated vector Taylor
remainder on the buffered genuine exponential segment. No affine or Taylor
estimate is supplied as an input, and no gradient witness is selected. -/
theorem signedSquaredDistanceCoordinates_taylor_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let Φ := signedSquaredDistanceCoordinates g p a
      ∀ y ∈ riemannianBallOf g p (a / 8), ∀ v : TangentSpace I y,
        Real.sqrt (g.inner y v v) ≤ a / 16 →
        v ∈ expDomain g y ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          expMap g y (t • v) ∈ riemannianBallOf g p (a / 4)) ∧
        ‖Φ (expMap g y v) - (Φ y + mvfderiv I Φ y v)‖ ≤
          (25 / 32 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a *
            g.inner y v v := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ
  let b := stdOrthonormalBasis ℝ E
  let f := distance_coordinate_component g p a
  let Φ := signedSquaredDistanceCoordinates g p a
  change ∀ y ∈ riemannianBallOf g p (a / 8), ∀ v : TangentSpace I y,
    Real.sqrt (g.inner y v v) ≤ a / 16 → _
  intro y hy v hv
  obtain ⟨hvdom, hsegment, _⟩ :=
    signed_squaredDistance_landmark_taylor_on_uniform_ball g p₀ hK hι hinj hsec
      p hp a ha haρ (0 : E) (by simp) y hy v hv
  have hyclosed : y ∈ riemannianClosedBallOf g p (a / 4) := by
    have hdy : riemannianEDistOf g p y < ENNReal.ofReal (a / 8) := hy
    exact hdy.le.trans (ENNReal.ofReal_le_ofReal (by linarith : a / 8 ≤ a / 4))
  have hdf (i : Fin (Module.finrank ℝ E)) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) y := by
    have h := signed_squaredDistance_landmark_on_uniform_ball g p₀ hK hι hinj hsec
      p hp a ha haρ (b i) (by rw [b.norm_eq_one])
    exact ((h.2.2.2.2 y hyclosed).2.2.1).mdifferentiableAt (by simp)
  have hDsum : mvfderiv I Φ y v = ∑ i, mvfderiv I (f i) y v • b i := by
    exact distance_coordinate_mvfderiv_sum (fun i => b i) f y v hdf
  have hremainder : Φ (expMap g y v) - (Φ y + mvfderiv I Φ y v) =
      ∑ i, (f i (expMap g y v) - f i y - mvfderiv I (f i) y v) • b i := by
    rw [sub_add_eq_sub_sub, hDsum]
    change ((∑ i, f i (expMap g y v) • b i) - ∑ i, f i y • b i) -
      ∑ i, mvfderiv I (f i) y v • b i = _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sub_smul, sub_smul]
  have hcomponent (i : Fin (Module.finrank ℝ E)) :
      |f i (expMap g y v) - f i y - mvfderiv I (f i) y v| ≤
        (25 / 32 : ℝ) * K ^ 2 * a * g.inner y v v := by
    have h := signed_squaredDistance_landmark_taylor_on_uniform_ball
      g p₀ hK hι hinj hsec p hp a ha haρ (b i) (by rw [b.norm_eq_one]) y hy v hv
    exact h.2.2
  refine ⟨hvdom, hsegment, ?_⟩
  rw [hremainder]
  have h := distance_coordinate_norm_sum b
    (fun i => f i (expMap g y v) - f i y - mvfderiv I (f i) y v)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 32)
      (sq_nonneg K)) ha.le) (metric_inner_self_nonneg g y v)) hcomponent
  simp only [Fintype.card_fin] at h
  exact h.trans_eq (by ring)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section
open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation CovariantDerivativeAlong DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual coordinate differential varies by its covariant Hessian bound
along a parallel field. All curve points remain in the original smooth window. -/
theorem signedSquaredDistanceCoordinates_parallel_variation_on_uniform_ball
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ q ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let Φ := signedSquaredDistanceCoordinates g p a
      ∀ (γ : ℝ → M) {s t : ℝ}, s ≤ t →
      (∀ τ ∈ Icc s t, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ τ) →
      MapsTo γ (Icc s t) (riemannianBallOf g p (a / 4)) →
      ∀ P : ∀ τ : ℝ, TangentSpace I (γ τ),
      (∀ τ ∈ Icc s t, DifferentiableAt ℝ (chartRepAt (I := I) γ P τ) τ) →
      (∀ τ ∈ Icc s t, covDerivAlong (I := I) g γ P τ = 0) →
      ∀ {L W : ℝ},
      (∀ τ ∈ Icc s t, Real.sqrt (g.inner (γ τ)
        (curveVelocity (I := I) γ τ) (curveVelocity (I := I) γ τ)) ≤ L) →
      (∀ τ ∈ Icc s t, Real.sqrt (g.inner (γ τ) (P τ) (P τ)) ≤ W) →
      ‖mvfderiv I Φ (γ t) (P t) - mvfderiv I Φ (γ s) (P s)‖ ≤
        (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a * L * W * (t - s) := by
  classical
  intro ρ p hp a ha haρ
  let b := stdOrthonormalBasis ℝ E
  let f := distance_coordinate_component g p a
  let Φ := signedSquaredDistanceCoordinates g p a
  change ∀ (γ : ℝ → M) {s t : ℝ}, s ≤ t → _
  intro γ s t hst hγ hmem P hPd hPp L W hspeed hPbound
  have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans (hspeed s ⟨le_rfl, hst⟩)
  have hW : 0 ≤ W := (Real.sqrt_nonneg _).trans (hPbound s ⟨le_rfl, hst⟩)
  have hscalar (i : Fin (Module.finrank ℝ E)) :=
    signed_squaredDistance_landmark_on_uniform_ball g p₀ hK hι hinj hsec
      p hp a ha haρ (b i) (by rw [b.norm_eq_one])
  have hopen : IsOpen (riemannianBallOf g p (a / 4)) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g p)
      continuous_const
  have hclosed (τ : ℝ) (hτ : τ ∈ Icc s t) :
      γ τ ∈ riemannianClosedBallOf g p (a / 4) := by
    have hh : riemannianEDistOf g p (γ τ) < ENNReal.ofReal (a / 4) := hmem hτ
    exact hh.le
  have hdf (τ : ℝ) (hτ : τ ∈ Icc s t) (i : Fin (Module.finrank ℝ E)) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) (γ τ) :=
    ((hscalar i).2.2.2.2 (γ τ) (hclosed τ hτ)).2.2.1.mdifferentiableAt (by simp)
  have hcomponent (i : Fin (Module.finrank ℝ E)) :
      |mvfderiv I (f i) (γ t) (P t) - mvfderiv I (f i) (γ s) (P s)| ≤
        ((25 / 16 : ℝ) * K ^ 2 * a) * L * W * (t - s) :=
    abs_mvfderiv_parallel_sub_le_of_hessian_bound g hopen (hscalar i).2.2.1
      γ hst hγ hmem P hPd hPp (by positivity) hspeed hPbound
      (fun τ hτ v w => ((hscalar i).2.2.2.2 (γ τ) (hclosed τ hτ)).2.2.2 v w)
  have hread (τ : ℝ) (hτ : τ ∈ Icc s t) :
      mvfderiv I Φ (γ τ) (P τ) = ∑ i, mvfderiv I (f i) (γ τ) (P τ) • b i :=
    distance_coordinate_mvfderiv_sum b f (γ τ) (P τ) (hdf τ hτ)
  change ‖mvfderiv I Φ (γ t) (P t) - mvfderiv I Φ (γ s) (P s)‖ ≤ _
  rw [hread t ⟨hst, le_rfl⟩, hread s ⟨le_rfl, hst⟩, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  have hh := distance_coordinate_norm_sum b
    (fun i => mvfderiv I (f i) (γ t) (P t) - mvfderiv I (f i) (γ s) (P s))
    (by positivity : 0 ≤ ((25 / 16 : ℝ) * K ^ 2 * a) * L * W * (t - s)) hcomponent
  simp only [Fintype.card_fin] at hh
  exact hh.trans_eq (by ring)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section
open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation CovariantDerivativeAlong VolumeComparison
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual affine linear parts of the fixed landmark map agree up to
the Hessian times the radial length, using the same retained parallel isometry. -/
theorem signedSquaredDistanceCoordinates_differential_sub_parallel_le
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ q ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let Φ := signedSquaredDistanceCoordinates g p a
      ∀ x ∈ riemannianBallOf g p (a / 8), ∀ z : E, ‖z‖ ≤ a / 16 →
      let y := framedExpMap g x z
      ∀ A : E ≃ₗᵢ[ℝ] E,
      (∀ w : E, ∃ P : ∀ τ : ℝ, TangentSpace I
          (radialCurve (I := I) g x (normalFrame g x z) τ),
        (P 0 : E) = normalFrame g x w ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g x (normalFrame g x z)) P τ) τ) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1,
          covDerivAlong (I := I) g (radialCurve (I := I) g x (normalFrame g x z)) P τ = 0) ∧
        (P 1 : E) = normalFrame g y (A w)) →
      ∀ w : E,
        ‖mvfderiv I Φ y (normalFrame g y (A w)) -
          mvfderiv I Φ x (normalFrame g x w)‖ ≤
          (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a * ‖z‖ * ‖w‖ := by
  intro ρ p hp a ha haρ
  let Φ := signedSquaredDistanceCoordinates g p a
  change ∀ x ∈ riemannianBallOf g p (a / 8), ∀ z : E, ‖z‖ ≤ a / 16 → _
  intro x hx z hz y A hA w
  let v : TangentSpace I x := normalFrame g x z
  have hvlen : Real.sqrt (g.inner x v v) ≤ a / 16 := by
    simpa only [v, normalFrame_sqrt] using hz
  obtain ⟨hv, hpath, _⟩ := signedSquaredDistanceCoordinates_taylor_on_uniform_ball
    g p₀ hK hι hinj hsec p hp a ha haρ x hx v hvlen
  let γ := radialCurve (I := I) g x (v : E)
  obtain ⟨hT, hseg, hγ, hspeed⟩ := radialCurve_local_data g x v hv
  have hzero : γ 0 = x := radialCurve_zero g x v
  have hone : γ 1 = y := radialCurve_one g x v
  have hγat (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ τ :=
    ((hγ τ (hseg hτ)).contMDiffAt (hT.mem_nhds (hseg hτ))).of_le (by norm_num)
  have hmem : MapsTo γ (Icc (0 : ℝ) 1) (riemannianBallOf g p (a / 4)) :=
    fun _ hτ => hpath _ hτ
  obtain ⟨P, hP0, hPd, hPp, hP1⟩ := hA w
  have hPnorm (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      Real.sqrt (g.inner (γ τ) (P τ) (P τ)) = ‖w‖ := by
    have hh := inner_parallel_fields_eq_on_Icc g γ (hγ.of_le (by norm_num))
      hT hseg P P hPd hPd hPp hPp hτ
    rw [hh]
    let N : M → E → ℝ := fun q u => Real.sqrt (g.inner q u u)
    change N (γ 0) (P 0) = ‖w‖
    rw [hzero, hP0]
    exact normalFrame_sqrt g x w
  have hspeed' (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      Real.sqrt (g.inner (γ τ) (curveVelocity (I := I) γ τ)
        (curveVelocity (I := I) γ τ)) ≤ ‖z‖ := by
    simpa only [v, normalFrame_sqrt] using (hspeed τ hτ).le
  have hh := signedSquaredDistanceCoordinates_parallel_variation_on_uniform_ball
    g p₀ hK hι hinj hsec p hp a ha haρ γ zero_le_one hγat hmem P hPd hPp
    hspeed' (fun τ hτ => (hPnorm τ hτ).le)
  let D : M → E → E := fun q u => mvfderiv I Φ q u
  change ‖D (γ 1) (P 1) - D (γ 0) (P 0)‖ ≤
    (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a * ‖z‖ * ‖w‖ * (1 - 0) at hh
  rw [hone, hzero, hP1, hP0] at hh
  simpa only [sub_zero, mul_one] using hh

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Variation CovariantDerivativeAlong VolumeComparison
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same literal signed-distance coordinate map has its actual root-normal
derivative within the stated error of the identity, including in dimension zero.
All original metric windows and actual radial transports are derived here. -/
theorem fderiv_signedSquaredDistanceCoordinates_comp_framedExpMap_sub_id_le
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ q ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let F := signedSquaredDistanceCoordinates g p a ∘ framedExpMap g p
      ∀ z : E, ‖z‖ ≤ a / 4 →
        ContDiffAt ℝ ∞ F z ∧
        ‖fderiv ℝ F z - ContinuousLinearMap.id ℝ E‖ ≤
          2 * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a * ‖z‖ := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨hρ, _, hshort⟩ :=
    squaredDistance_hessian_bound_at_short_endpoint_on_buffered_uniform_ball
      g p₀ hK hι hinj hsec
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ
  let b := stdOrthonormalBasis ℝ E
  let f := distance_coordinate_component g p a
  let Φ := signedSquaredDistanceCoordinates g p a
  let F := Φ ∘ framedExpMap g p
  change ∀ z : E, ‖z‖ ≤ a / 4 → ContDiffAt ℝ ∞ F z ∧ _
  intro z hz
  let q := framedExpMap g p z
  have hpbuffer : p ∈ riemannianBallOf g p₀ (5 / 4) :=
    hp.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨_, _, _, _, _, _, hcontain, hip, _, _, _⟩ :=
    hshort p hpbuffer p 0 le_rfl hρ.le (by simp only [riemannianEDistOf_self,
      ENNReal.ofReal_zero, le_refl])
  have hmax : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hKρ : K * (4 * ρ) ≤ 1 / 4 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hmax)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hsmall : K ^ 2 * (4 * ρ) ^ 2 ≤ 1 / 2 := by
    have hh := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 4 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr hKρ
    nlinarith
  have hsmall₂ : K ^ 2 * (2 * ρ) ^ 2 < (Real.pi / 2) ^ 2 := by
    nlinarith [Real.pi_gt_three, sq_nonneg K, sq_nonneg ρ]
  have hz4 : z ∈ Metric.ball (0 : E) (4 * ρ) := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hdom := exp_dom_of_inj g p hip hz4
  have hExp : ContMDiffAt 𝓘(ℝ, E) I ∞ (framedExpMap g p) z :=
    contMDiffAt_framedExpMap g p hdom
  have hExpD := hExp.mdifferentiableAt (by simp)
  have hpq : riemannianEDistOf g p q ≤ ENNReal.ofReal ‖z‖ := by
    have hh := riemannianEDistOf_expMap_le g p hdom
    simpa only [q, framedExpMap_apply, normalFrame_sqrt] using hh
  have hq : q ∈ riemannianClosedBallOf g p (a / 4) :=
    hpq.trans (ENNReal.ofReal_le_ofReal hz)
  have hvector := signedSquaredDistanceCoordinates_on_uniform_ball
    g p₀ hK hι hinj hsec p hp a ha haρ
  have hΦ : ContMDiffAt I 𝓘(ℝ, E) ∞ Φ q := (hvector.2.2.2.2 q hq).1
  have hF : ContDiffAt ℝ ∞ F z := (hΦ.comp z hExp).contDiffAt
  obtain ⟨A, hA⟩ := exists_parallel_transport_isometry_framed_radialCurve g p z hdom
  let δ : ℝ := (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2)
  have hδsmall : δ ≤ 1 / 5 := by
    have hzn : ‖z‖ ≤ 4 * ρ := by linarith
    have hs := (sq_le_sq₀ (norm_nonneg z) (by positivity : 0 ≤ 4 * ρ)).mpr hzn
    have hh := (mul_le_mul_of_nonneg_left hs (sq_nonneg K)).trans hsmall
    dsimp only [δ]
    linarith
  have hmetric (v : TangentSpace I q) :
      ‖(normalFrame g q).symm v‖ = Real.sqrt (g.inner q v v) := by
    have hh := normalFrame_sqrt g q ((normalFrame g q).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hh
    exact hh.symm
  have hD (w : E) :
      ‖(normalFrame g q).symm
          (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w) - A w‖ ≤ δ * ‖w‖ := by
    obtain ⟨P, hP0, hPd, hPp, hP1⟩ := hA w
    have hh := mfderiv_framedExpMap_sub_parallel_le_of_sectional_bound
      g p hip hsmall (fun y hy => hsec y (hcontain hy)) z hz4 w P hPd hPp hP0
    let D : TangentSpace I q := mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w
    change Real.sqrt (g.inner q (D - (show TangentSpace I q from (P 1 : E)))
      (D - (show TangentSpace I q from (P 1 : E)))) ≤ δ * ‖w‖ at hh
    rw [hP1] at hh
    have hn := hmetric (D - normalFrame g q (A w))
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply] at hn
    rw [hn]
    exact hh
  have hcoeff (i : Fin (Module.finrank ℝ E)) :
      ‖(normalFrame g q).symm (gradFun g (f i) q) - A (b i)‖ ≤
        (25 / 16 : ℝ) * K ^ 2 * a * ‖z‖ := by
    let ym := framedExpMap g p (-(a • b i))
    let yp := framedExpMap g p (a • b i)
    let fm := fun y => (1 / 2 : ℝ) * (riemannianEDistOf g ym y).toReal ^ 2
    let fp := fun y => (1 / 2 : ℝ) * (riemannianEDistOf g yp y).toReal ^ 2
    let W : ∀ y, TangentSpace I y := fun y => gradFun g fm y - gradFun g fp y
    have hn : ‖a • b i‖ = a := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, b.norm_eq_one, mul_one]
    have hzp : a • b i ∈ Metric.ball (0 : E) (4 * ρ) := by
      rw [Metric.mem_ball, dist_zero_right, hn]
      linarith
    have hzm : -(a • b i) ∈ Metric.ball (0 : E) (4 * ρ) := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hzp
    have hdm : riemannianEDistOf g p ym ≤ ENNReal.ofReal a := by
      have hh := riemannianEDistOf_expMap_le g p (exp_dom_of_inj g p hip hzm)
      simpa only [ym, framedExpMap_apply, normalFrame_sqrt, norm_neg, hn] using hh
    have hdp : riemannianEDistOf g p yp ≤ ENNReal.ofReal a := by
      have hh := riemannianEDistOf_expMap_le g p (exp_dom_of_inj g p hip hzp)
      simpa only [yp, framedExpMap_apply, normalFrame_sqrt, hn] using hh
    obtain ⟨_, hfmfin, hfmreal, hpm, hUm, hcm, hcontm, him, _, hfm, _⟩ :=
      hshort p hpbuffer ym a ha.le (by linarith) hdm
    obtain ⟨_, hfpfin, hfpreal, hpp, hUp, hcp, hcontp, hip', _, hfp, _⟩ :=
      hshort p hpbuffer yp a ha.le (by linarith) hdp
    have hmem (y : M) (hy : riemannianEDistOf g p y ≤ ENNReal.ofReal a) :
        q ∈ riemannianBallOf g y (2 * ρ) := by
      have hh := riemannianEDistOf_triangle g y p q
      rw [riemannianEDistOf_comm g y p] at hh
      apply (hh.trans (add_le_add hy hpq)).trans_lt
      rw [← ENNReal.ofReal_add ha.le (norm_nonneg z)]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * ρ)).mpr
      linarith
    have hqm := hmem ym hdm
    have hqp := hmem yp hdp
    have hgrad (y : M) (hym : y ∈ riemannianBallOf g ym (2 * ρ))
        (hyp : y ∈ riemannianBallOf g yp (2 * ρ)) :
        gradFun g (f i) y = (2 * a)⁻¹ • W y := by
      have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) fm y :=
        ((hfm y hym).contMDiffAt (hUm.mem_nhds hym)).mdifferentiableAt (by simp)
      have hpd : MDifferentiableAt I 𝓘(ℝ, ℝ) fp y :=
        ((hfp y hyp).contMDiffAt (hUp.mem_nhds hyp)).mdifferentiableAt (by simp)
      have hsub : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun t => fm t - fp t) y :=
        hmd.sub hpd
      have heq : f i = (2 * a)⁻¹ • (fun t => fm t - fp t) := by
        funext t
        change (fm t - fp t) / (2 * a) = (2 * a)⁻¹ • (fm t - fp t)
        simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]
      rw [heq, Connection.gradFun_const_smul g _ hsub,
        Connection.gradFun_sub g hmd hpd]
    have hscalar := signed_squaredDistance_landmark_on_uniform_ball
      g p₀ hK hι hinj hsec p hp a ha haρ (b i) (by rw [b.norm_eq_one])
    have hrootgrad : gradFun g (f i) p = normalFrame g p (b i) := by
      apply (Connection.gradFun_unique g (f i) (w := normalFrame g p (b i)) ?_).symm
      intro v
      exact (hscalar.2.2.2.1 v).symm
    have hWroot : W p = normalFrame g p ((2 * a) • b i) := by
      have hh := congrArg (fun v : TangentSpace I p => (2 * a) • v) (hgrad p hpm hpp)
      rw [hrootgrad, smul_smul, mul_inv_cancel₀ (by positivity : 2 * a ≠ 0),
        one_smul] at hh
      simpa only [map_smul] using hh.symm
    obtain ⟨P, hP0, hPd, hPp, hP1⟩ := hA ((2 * a) • b i)
    have hPinit : (P 0 : E) = W p := hP0.trans hWroot.symm
    have hraw := squaredDistance_grad_difference_sub_parallel_le_along_radial_curve
      g ym yp p (by positivity : 0 < 2 * ρ) hcm hcp hsmall₂
      (him.mono (Metric.ball_subset_ball (by linarith : 2 * ρ ≤ 4 * ρ)))
      (hip'.mono (Metric.ball_subset_ball (by linarith : 2 * ρ ≤ 4 * ρ)))
      (fun y hy => hsec y (hcontm
        (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))))
      (fun y hy => hsec y (hcontp
        (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))))
      (normalFrame g p z) hdom hfmfin hfpfin hfmreal hfpreal
      (by rw [normalFrame_sqrt] : Real.sqrt (g.inner p (normalFrame g p z)
        (normalFrame g p z)) ≤ ‖z‖)
      (by linarith : a + ‖z‖ < 2 * ρ) (by linarith : a + ‖z‖ < 2 * ρ)
      P hPd hPp hPinit
    change Real.sqrt (g.inner q (W q - (show TangentSpace I q from (P 1 : E)))
      (W q - (show TangentSpace I q from (P 1 : E)))) ≤
        K ^ 2 * ((a + ‖z‖) ^ 2 + (a + ‖z‖) ^ 2) * ‖z‖ at hraw
    rw [hP1] at hraw
    have hs : (a + ‖z‖) ^ 2 ≤ (5 * a / 4) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)
    have hraw' : Real.sqrt (g.inner q
        (W q - normalFrame g q (A ((2 * a) • b i)))
        (W q - normalFrame g q (A ((2 * a) • b i)))) ≤
        (25 / 8 : ℝ) * K ^ 2 * a ^ 2 * ‖z‖ := by
      apply hraw.trans
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hs hs) (sq_nonneg K)) (norm_nonneg z)
      exact hh.trans_eq (by ring)
    have hvec : gradFun g (f i) q - normalFrame g q (A (b i)) =
        (2 * a)⁻¹ • (W q - normalFrame g q (A ((2 * a) • b i))) := by
      rw [hgrad q hqm hqp, map_smul, map_smul]
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ (by positivity : 2 * a ≠ 0),
        one_smul]
    have hscaled : Real.sqrt (g.inner q
        (gradFun g (f i) q - normalFrame g q (A (b i)))
        (gradFun g (f i) q - normalFrame g q (A (b i)))) ≤
        (25 / 16 : ℝ) * K ^ 2 * a * ‖z‖ := by
      rw [hvec, sqrt_inner_smul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * a))]
      apply (mul_le_mul_of_nonneg_left hraw' (by positivity)).trans_eq
      field_simp [ha.ne']
      ring
    have hh := hmetric (gradFun g (f i) q - normalFrame g q (A (b i)))
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply] at hh
    rw [hh]
    exact hscaled
  refine ⟨hF, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  let D := (normalFrame g q).symm (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w)
  have hDw : ‖D - A w‖ ≤ δ * ‖w‖ := hD w
  have hDn : ‖D‖ ≤ (1 + δ) * ‖w‖ := by
    have hh := norm_le_norm_sub_add D (A w)
    rw [A.norm_map] at hh
    exact (hh.trans (add_le_add hDw le_rfl)).trans_eq (by ring)
  have hscalarbound (i : Fin (Module.finrank ℝ E)) :
      |inner ℝ (b i) ((fderiv ℝ F z - ContinuousLinearMap.id ℝ E) w)| ≤
        2 * K ^ 2 * a * ‖z‖ * ‖w‖ := by
    let T := (normalFrame g q).symm (gradFun g (f i) q)
    have hscalar := signed_squaredDistance_landmark_on_uniform_ball
      g p₀ hK hι hinj hsec p hp a ha haρ (b i) (by rw [b.norm_eq_one])
    have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) q :=
      ((hscalar.2.2.2.2 q hq).2.2.1).mdifferentiableAt (by simp)
    have hcoordinate : (innerSL ℝ (b i)) ∘ F = (f i) ∘ framedExpMap g p := by
      funext v
      exact distance_coordinate_inner_sum b (fun j => f j (framedExpMap g p v)) i
    have hDC := ((innerSL ℝ (b i)).hasFDerivAt.comp z
      (hF.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hcoordinate] at hDC
    have hc := mvfderiv_comp_apply z hfd hExpD w
    rw [mvfderiv_eq_fderiv, hDC] at hc
    change inner ℝ (b i) (fderiv ℝ F z w) =
      mfderiv I 𝓘(ℝ, ℝ) (f i) q
        (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w) at hc
    have hpairs : inner ℝ (b i) (fderiv ℝ F z w) = inner ℝ T D := by
      rw [hc, ← inner_gradFun g (f i) q _]
      have hh := normalFrame_inner g q T D
      simpa only [T, D, ContinuousLinearEquiv.apply_symm_apply] using hh
    have hpairid : inner ℝ (b i)
        ((fderiv ℝ F z - ContinuousLinearMap.id ℝ E) w) =
        inner ℝ (T - A (b i)) D + inner ℝ (A (b i)) (D - A w) := by
      rw [sub_apply, ContinuousLinearMap.id_apply, inner_sub_right, hpairs,
        inner_sub_left, inner_sub_right, A.inner_map_map]
      ring
    rw [hpairid]
    have ht := hcoeff i
    have hfirst : |inner ℝ (T - A (b i)) D| ≤
        ((25 / 16 : ℝ) * K ^ 2 * a * ‖z‖) * ((1 + δ) * ‖w‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul ht hDn (norm_nonneg D) (by positivity))
    have hsecond : |inner ℝ (A (b i)) (D - A w)| ≤ δ * ‖w‖ := by
      have hh := abs_real_inner_le_norm (A (b i)) (D - A w)
      rw [A.norm_map, b.norm_eq_one, one_mul] at hh
      exact hh.trans hDw
    apply (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
    have hδlinear : δ ≤ (1 / 10 : ℝ) * K ^ 2 * a * ‖z‖ := by
      have hh := mul_le_mul_of_nonneg_left hz
        ((mul_nonneg (sq_nonneg K) (norm_nonneg z)))
      dsimp only [δ]
      nlinarith
    have hsumδ : 1 + δ ≤ (6 / 5 : ℝ) := by linarith
    have hfirst' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsumδ (norm_nonneg w))
      (by positivity : 0 ≤ (25 / 16 : ℝ) * K ^ 2 * a * ‖z‖)
    have hsecond' := mul_le_mul_of_nonneg_right hδlinear (norm_nonneg w)
    have hnonneg : 0 ≤ K ^ 2 * a * ‖z‖ * ‖w‖ := by positivity
    nlinarith
  have hh := distance_coordinate_norm_sum b
    (fun i => inner ℝ (b i) ((fderiv ℝ F z - ContinuousLinearMap.id ℝ E) w))
    (by positivity : 0 ≤ 2 * K ^ 2 * a * ‖z‖ * ‖w‖) hscalarbound
  rw [b.sum_repr'] at hh
  simp only [Fintype.card_fin] at hh
  exact hh.trans_eq (by ring)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The literal signed-distance map composed with the actual root exponential
has one smooth quantitative inverse on its exact image. No ambient metric
completeness, connectedness, curvature derivatives or positive dimension is
required. The only completeness used is that of the finite-dimensional model. -/
theorem exists_signedSquaredDistanceCoordinates_root_inverse
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ q ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let R := a / (4 * max 1 (Real.sqrt (Module.finrank ℝ E)))
      let T := signedSquaredDistanceCoordinates g p a ∘ framedExpMap g p
      0 < R ∧ R ≤ a / 4 ∧ T 0 = 0 ∧
      ContDiffOn ℝ ∞ T (Metric.ball (0 : E) R) ∧
      LipschitzOnWith (1 / 4) (fun z => T z - z) (Metric.ball (0 : E) R) ∧
      ∃ e : OpenPartialHomeomorph E E,
        (∀ z, e z = T z) ∧ e.source = Metric.ball (0 : E) R ∧
        e.target = T '' Metric.ball (0 : E) R ∧
        ContDiffOn ℝ ∞ e.symm e.target ∧
        LipschitzOnWith (4 / 3) e.symm e.target ∧
        Metric.closedBall (0 : E) (R / 4) ⊆ e.target := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ
  let d := max 1 (Real.sqrt (Module.finrank ℝ E))
  let R := a / (4 * d)
  let T := signedSquaredDistanceCoordinates g p a ∘ framedExpMap g p
  change 0 < R ∧ R ≤ a / 4 ∧ T 0 = 0 ∧ _
  have hd1 : (1 : ℝ) ≤ d := le_max_left _ _
  have hd : 0 < d := zero_lt_one.trans_le hd1
  have hden : 0 < 4 * d := mul_pos (by norm_num) hd
  have hR : 0 < R := div_pos ha hden
  have hRmul : R * (4 * d) = a :=
    (eq_div_iff (ne_of_gt hden)).mp rfl
  have hRa : R ≤ a / 4 := by
    have h := mul_le_mul_of_nonneg_left hd1 hR.le
    nlinarith
  have hρ : 0 < ρ := by linarith
  have hmax : 0 < max (1 : ℝ) K := zero_lt_one.trans_le (le_max_left _ _)
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hKrho : K * ρ ≤ 1 / 16 := by
    have hmul := (le_div_iff₀
      (mul_pos (by norm_num : (0 : ℝ) < 16) hmax)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hKa : K * a ≤ 1 / 32 := by
    have h := mul_le_mul_of_nonneg_left haρ hK
    nlinarith
  have hsmall : K ^ 2 * a ^ 2 / 2 ≤ (1 / 4 : ℝ) := by
    have hs := (sq_le_sq₀ (mul_nonneg hK ha.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 32)).mpr hKa
    nlinarith
  have hdata (z : E) (hz : ‖z‖ ≤ R) :
      ContDiffAt ℝ ∞ T z ∧
      ‖fderiv ℝ T z - ContinuousLinearMap.id ℝ E‖ ≤ (1 / 4 : ℝ) := by
    obtain ⟨hsmooth, hbound⟩ :=
      fderiv_signedSquaredDistanceCoordinates_comp_framedExpMap_sub_id_le
        g p₀ hK hι hinj hsec p hp a ha haρ z (hz.trans hRa)
    refine ⟨hsmooth, hbound.trans (le_trans ?_ hsmall)⟩
    have hscale : Real.sqrt (Module.finrank ℝ E) * ‖z‖ ≤ a / 4 := by
      calc
        _ ≤ d * ‖z‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)
        _ ≤ d * R := mul_le_mul_of_nonneg_left hz hd.le
        _ = a / 4 := by nlinarith [hRmul]
    have h := mul_le_mul_of_nonneg_left hscale
      (by positivity : 0 ≤ 2 * K ^ 2 * a)
    nlinarith
  have hnorm (z : E) (hz : z ∈ Metric.ball (0 : E) R) : ‖z‖ ≤ R := by
    have hh : ‖z‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact hh.le
  have hTzero : T 0 = 0 := by
    have h := (signedSquaredDistanceCoordinates_on_uniform_ball
      g p₀ hK hι hinj hsec p hp a ha haρ).1
    simpa only [T, Function.comp_apply, framedExpMap_apply, map_zero, expMap_zero] using h
  have hTsmooth : ContDiffOn ℝ ∞ T (Metric.ball (0 : E) R) :=
    fun z hz => (hdata z (hnorm z hz)).1.contDiffWithinAt
  have hTd (z : E) (hz : z ∈ Metric.ball (0 : E) R) :
      DifferentiableAt ℝ T z :=
    (hdata z (hnorm z hz)).1.differentiableAt (by simp)
  have hLip : LipschitzOnWith (1 / 4)
      (fun z => T z - z) (Metric.ball (0 : E) R) := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hTd z hz).sub differentiableAt_id) ?_ (convex_ball _ _)
    intro z hz
    change ‖fderiv ℝ (fun z => T z - z) z‖ ≤ (1 / 4 : ℝ)
    change ‖fderiv ℝ (T - id) z‖ ≤ (1 / 4 : ℝ)
    rw [fderiv_sub (hTd z hz) differentiableAt_id, fderiv_id]
    exact (hdata z (hnorm z hz)).2
  obtain ⟨e, he, hes, het, hi⟩ :=
    hLip.exists_openPartialHomeomorph_of_sub_id Metric.isOpen_ball (by norm_num)
  have heq : (e : E → E) = T := funext he
  have hce : ContDiffOn ℝ ∞ e e.source := by
    rw [heq, hes]
    exact hTsmooth
  have helip : LipschitzOnWith (1 / 4) (fun z => e z - z) e.source := by
    rw [heq, hes]
    exact hLip
  have hinvsmooth : ContDiffOn ℝ ∞ e.symm e.target := by
    intro y hy
    exact (e.contDiffAt_symm_of_lipschitz_sub_id hce (by simp)
      helip (by norm_num) hy).contDiffWithinAt
  have hinvconstant : (1 - (1 / 4 : ℝ≥0))⁻¹ = 4 / 3 := by
    have hquarter : (1 / 4 : ℝ≥0) ≤ 1 := by
      change (1 / 4 : ℝ) ≤ 1
      norm_num
    apply NNReal.coe_injective
    rw [NNReal.coe_inv, NNReal.coe_sub hquarter]
    norm_num
  rw [hinvconstant] at hi
  refine ⟨hR, hRa, hTzero, hTsmooth, hLip, e, he, hes, het, hinvsmooth, hi, ?_⟩
  have hclosed : Metric.closedBall (0 : E) (R / 2) ⊆ Metric.ball (0 : E) R := by
    intro z hz
    have hh : ‖z‖ ≤ R / 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hcover := hLip.closedBall_subset_image_of_sub_id
    (a := (0 : E)) (r := R / 2) (by positivity) hclosed
  rw [hTzero] at hcover
  have hradius : R / 4 ≤ (1 - ((1 / 4 : ℝ≥0) : ℝ)) * (R / 2) := by
    change R / 4 ≤ (1 - (1 / 4 : ℝ)) * (R / 2)
    linarith
  intro y hy
  rw [het]
  exact hcover (Metric.closedBall_subset_closedBall hradius hy)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section
open Bundle Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The fixed landmark differential in each actual native normal frame is
bijective and uniformly conditioned throughout the buffered physical root ball. -/
theorem signedSquaredDistanceCoordinates_linear_parts_conditioned
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ q ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let Φ := signedSquaredDistanceCoordinates g p a
      let r := a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E)))
      ∀ x ∈ riemannianBallOf g p r,
      let B : E →L[ℝ] E := (mvfderiv I Φ x).comp (normalFrame g x).toContinuousLinearMap
      (∀ w : E, ‖w‖ / 2 ≤ ‖B w‖ ∧ ‖B w‖ ≤ 2 * ‖w‖) ∧ Bijective B := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ
  let Φ := signedSquaredDistanceCoordinates g p a
  let d := max 1 (Real.sqrt (Module.finrank ℝ E))
  let r := a / (16 * d)
  change ∀ x ∈ riemannianBallOf g p r, _
  intro x hx
  have hd1 : (1 : ℝ) ≤ d := le_max_left _ _
  have hd : 0 < d := zero_lt_one.trans_le hd1
  have hr : 0 < r := div_pos ha (by positivity)
  have hrmul : r * (16 * d) = a := (eq_div_iff (by positivity : 16 * d ≠ 0)).mp rfl
  have hra : r ≤ a / 16 := by
    have h := mul_le_mul_of_nonneg_left hd1 hr.le
    nlinarith
  obtain ⟨hρ, _, hshort⟩ :=
    squaredDistance_hessian_bound_at_short_endpoint_on_buffered_uniform_ball
      g p₀ hK hι hinj hsec
  have hpbuffer : p ∈ riemannianBallOf g p₀ (5 / 4) :=
    hp.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨_, _, _, _, _, _, _, hip, hlp, _, _⟩ :=
    hshort p hpbuffer p 0 le_rfl hρ.le
      (by simp only [riemannianEDistOf_self, ENNReal.ofReal_zero, le_refl])
  have hsub : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (4 * ρ) :=
    Metric.ball_subset_ball (by linarith)
  have himage := image_framedExpMap_ball_eq_riemannianBallOf g p hr
    (fun z hz => exp_dom_of_inj g p hip (hsub hz)) (fun z => hlp ⟨z, hsub z.2⟩)
  obtain ⟨z, hz, rfl⟩ := himage.symm ▸ hx
  let y := framedExpMap g p z
  let B : E →L[ℝ] E := (mvfderiv I Φ y).comp (normalFrame g y).toContinuousLinearMap
  change (∀ w : E, ‖w‖ / 2 ≤ ‖B w‖ ∧ ‖B w‖ ≤ 2 * ‖w‖) ∧ Bijective B
  have hzn : ‖z‖ ≤ r := by
    exact (show ‖z‖ < r from by simpa only [Metric.mem_ball, dist_zero_right] using hz).le
  have hzdom := exp_dom_of_inj g p hip (hsub hz)
  obtain ⟨A, hA⟩ := exists_parallel_transport_isometry_framed_radialCurve g p z hzdom
  have hroot : p ∈ riemannianBallOf g p (a / 8) := by
    change riemannianEDistOf g p p < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hrootD := (signedSquaredDistanceCoordinates_on_uniform_ball
    g p₀ hK hι hinj hsec p hp a ha haρ).2.2.1
  have hmax : 0 < max (1 : ℝ) K := zero_lt_one.trans_le (le_max_left _ _)
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hKrho : K * ρ ≤ 1 / 16 := by
    have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hmax)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hKa : K * a ≤ 1 / 32 := by
    have h := mul_le_mul_of_nonneg_left haρ hK
    nlinarith
  have hscale : Real.sqrt (Module.finrank ℝ E) * ‖z‖ ≤ a / 16 := by
    calc
      _ ≤ d * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)
      _ ≤ d * r := mul_le_mul_of_nonneg_left hzn hd.le
      _ = a / 16 := by nlinarith [hrmul]
  have hsmall : (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a * ‖z‖ ≤
      1 / 2 := by
    have hs := (sq_le_sq₀ (mul_nonneg hK ha.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 32)).mpr hKa
    have hm := mul_le_mul_of_nonneg_left hscale
      (by positivity : 0 ≤ (25 / 16 : ℝ) * K ^ 2 * a)
    nlinarith
  have hnear (w : E) : ‖B (A w) - w‖ ≤ ‖w‖ / 2 := by
    have hh := signedSquaredDistanceCoordinates_differential_sub_parallel_le
      g p₀ hK hι hinj hsec p hp a ha haρ p hroot z (hzn.trans hra) A hA w
    rw [hrootD, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_right hsmall (norm_nonneg w)).trans_eq (by ring))
  have hbounds (w : E) : ‖w‖ / 2 ≤ ‖B w‖ ∧ ‖B w‖ ≤ 2 * ‖w‖ := by
    have hn := hnear (A.symm w)
    rw [A.apply_symm_apply, A.symm.norm_map] at hn
    have hu := norm_le_norm_sub_add (B w) (A.symm w)
    have hl := norm_le_norm_sub_add (A.symm w) (B w)
    rw [A.symm.norm_map] at hu hl
    rw [norm_sub_rev] at hl
    constructor <;> linarith
  have hi : Injective B := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    change B w = 0 at hw
    have hh := (hbounds w).1
    rw [hw, norm_zero] at hh
    exact norm_eq_zero.mp (by linarith [norm_nonneg w])
  exact ⟨hbounds, hi, LinearMap.injective_iff_surjective.mp hi⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The literal landmark coordinates on the actual original metric ball have
one smooth inverse and a definite Euclidean target buffer. Both inverse laws
are stated for the literal map on their genuine domains. -/
theorem exists_signedSquaredDistanceCoordinates_partialDiffeomorph
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ q ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let R := a / (4 * max 1 (Real.sqrt (Module.finrank ℝ E)))
      let Φ := signedSquaredDistanceCoordinates g p a
      0 < R ∧ ∃ Ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
        Ψ.source = riemannianBallOf g p R ∧
        Ψ.target = Φ '' riemannianBallOf g p R ∧
        EqOn Ψ Φ Ψ.source ∧
        Metric.closedBall (0 : E) (R / 4) ⊆ Ψ.target ∧
        Ψ p = 0 ∧ Ψ.symm 0 = p ∧
        (∀ q ∈ riemannianBallOf g p R, Ψ.symm (Φ q) = q) ∧
        (∀ y ∈ Ψ.target,
          Ψ.symm y ∈ riemannianBallOf g p R ∧ Φ (Ψ.symm y) = y) := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ
  let R := a / (4 * max 1 (Real.sqrt (Module.finrank ℝ E)))
  let Φ := signedSquaredDistanceCoordinates g p a
  let T := Φ ∘ framedExpMap g p
  obtain ⟨hR, hRa, hTzero, hTsmooth, _, e, he, hes, het, hismooth, _, hbuffer⟩ :=
    exists_signedSquaredDistanceCoordinates_root_inverse g p₀ hK hι hinj hsec
      p hp a ha haρ
  change 0 < R ∧ ∃ Ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞, _
  have heq : (e : E → E) = T := funext he
  have hce : ContDiffOn ℝ ∞ e e.source := by
    rw [heq, hes]
    exact hTsmooth
  let eD : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr hce
      contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr hismooth }
  obtain ⟨hρ, _, hshort⟩ :=
    squaredDistance_hessian_bound_at_short_endpoint_on_buffered_uniform_ball
      g p₀ hK hι hinj hsec
  have hpbuffer : p ∈ riemannianBallOf g p₀ (5 / 4) :=
    hp.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨_, _, _, _, _, _, _, hip, hlp, _, _⟩ :=
    hshort p hpbuffer p 0 le_rfl hρ.le
      (by simp only [riemannianEDistOf_self, ENNReal.ofReal_zero, le_refl])
  have hR4 : R ≤ 4 * ρ := by linarith
  have hsub : Metric.ball (0 : E) R ⊆ Metric.ball (0 : E) (4 * ρ) :=
    Metric.ball_subset_ball hR4
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R) :=
    fun z => hlp ⟨z, hsub z.2⟩
  obtain ⟨F, hFs, hFt, hF, _⟩ :=
    exists_framedExpMap_partialDiffeomorph_on_ball g p hR (hip.mono hsub) hloc
  let Ψ := F.symm.trans eD
  have hΨs : Ψ.source = riemannianBallOf g p R := by
    ext q
    change (q ∈ F.target ∧ F.symm q ∈ e.source) ↔ q ∈ riemannianBallOf g p R
    constructor
    · intro hq
      exact hFt ▸ hq.1
    · intro hq
      have hqF : q ∈ F.target := hFt.symm ▸ hq
      refine ⟨hqF, ?_⟩
      rw [hes, ← hFs]
      exact F.map_target hqF
  have hΨe : Ψ.target = e.target := by
    ext y
    change (y ∈ e.target ∧ e.symm y ∈ F.source) ↔ y ∈ e.target
    constructor
    · exact fun hy => hy.1
    · intro hy
      refine ⟨hy, ?_⟩
      rw [hFs, ← hes]
      exact e.map_target hy
  have hΨΦ : EqOn Ψ Φ Ψ.source := by
    intro q hq
    have hqF : q ∈ F.target := by
      rw [hFt]
      exact hΨs ▸ hq
    change e (F.symm q) = Φ q
    rw [he]
    change Φ (framedExpMap g p (F.symm q)) = Φ q
    have hh : framedExpMap g p (F.symm q) = q := by
      rw [← hF]
      exact F.right_inv hqF
    rw [hh]
  have hΨt : Ψ.target = Φ '' riemannianBallOf g p R := by
    calc
      Ψ.target = Ψ '' Ψ.source := Ψ.toPartialEquiv.image_source_eq_target.symm
      _ = Φ '' Ψ.source := Set.image_congr hΨΦ
      _ = Φ '' riemannianBallOf g p R := by rw [hΨs]
  have hpR : p ∈ riemannianBallOf g p R := by
    change riemannianEDistOf g p p < ENNReal.ofReal R
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hR
  have hpΨ : p ∈ Ψ.source := hΨs.symm ▸ hpR
  have hΦzero : Φ p = 0 := by
    simpa only [T, Function.comp_apply, framedExpMap_apply, map_zero, expMap_zero]
      using hTzero
  have hΨzero : Ψ p = 0 := (hΨΦ hpΨ).trans hΦzero
  refine ⟨hR, Ψ, hΨs, hΨt, hΨΦ, ?_, hΨzero, ?_, ?_, ?_⟩
  · rw [hΨe]
    exact hbuffer
  · have h := Ψ.left_inv hpΨ
    rwa [hΨzero] at h
  · intro q hq
    have hqs : q ∈ Ψ.source := hΨs.symm ▸ hq
    change Ψ.symm (Φ q) = q
    rw [← hΨΦ hqs]
    exact Ψ.left_inv hqs
  · intro y hy
    have hys := Ψ.map_target hy
    refine ⟨hΨs ▸ hys, ?_⟩
    change Φ (Ψ.symm y) = y
    exact (hΨΦ hys).symm.trans (Ψ.right_inv hy)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every retained physical partial diffeomorphism with the actual landmark
source and values has the same quantitatively controlled physical inverse.
The original extended metric is used, including on disconnected manifolds. -/
theorem riemannianEDistOf_signedSquaredDistanceCoordinates_symm_le
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ q ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let R := a / (4 * max 1 (Real.sqrt (Module.finrank ℝ E)))
      ∀ Ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
        Ψ.source = riemannianBallOf g p R →
        EqOn Ψ (signedSquaredDistanceCoordinates g p a) Ψ.source →
        ∀ z ∈ Ψ.target, ∀ w ∈ Ψ.target,
          riemannianEDistOf g (Ψ.symm z) (Ψ.symm w) ≤
            ENNReal.ofReal (2 * dist z w) := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ
  let R := a / (4 * max 1 (Real.sqrt (Module.finrank ℝ E)))
  let Φ := signedSquaredDistanceCoordinates g p a
  change ∀ Ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
    Ψ.source = riemannianBallOf g p R → EqOn Ψ Φ Ψ.source → _
  intro Ψ hΨs hΨΦ
  obtain ⟨hR, hRa, _, _, _, e, he, hes, _, _, heLip, _⟩ :=
    exists_signedSquaredDistanceCoordinates_root_inverse g p₀ hK hι hinj hsec
      p hp a ha haρ
  obtain ⟨hρ, _, hshort⟩ :=
    squaredDistance_hessian_bound_at_short_endpoint_on_buffered_uniform_ball
      g p₀ hK hι hinj hsec
  have hpbuffer : p ∈ riemannianBallOf g p₀ (5 / 4) :=
    hp.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨_, _, _, _, _, _, hcontain, hip, hlp, _, _⟩ :=
    hshort p hpbuffer p 0 le_rfl hρ.le
      (by simp only [riemannianEDistOf_self, ENNReal.ofReal_zero, le_refl])
  have hR2 : R ≤ 2 * ρ := by linarith
  have hR4 : R ≤ 4 * ρ := by linarith
  have hsub : Metric.ball (0 : E) R ⊆ Metric.ball (0 : E) (4 * ρ) :=
    Metric.ball_subset_ball hR4
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R) :=
    fun z => hlp ⟨z, hsub z.2⟩
  obtain ⟨F, hFs, hFt, hF, _⟩ :=
    exists_framedExpMap_partialDiffeomorph_on_ball g p hR (hip.mono hsub) hloc
  have hmax : 0 < max (1 : ℝ) K := zero_lt_one.trans_le (le_max_left _ _)
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hKR : K * R ≤ 1 / 8 := by
    have hmul := (le_div_iff₀
      (mul_pos (by norm_num : (0 : ℝ) < 16) hmax)).mp hρK
    have hcomp := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    have hrad := mul_le_mul_of_nonneg_left hR2 hK
    nlinarith
  have hsmall : K ^ 2 * R ^ 2 ≤ 1 / 64 := by
    have hs := (sq_le_sq₀ (mul_nonneg hK hR.le)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr hKR
    nlinarith
  have hsecR : ∀ q ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2 := by
    intro q hq
    exact hsec q (hcontain (hq.trans_le (ENNReal.ofReal_le_ofReal hR4)))
  let U : TopologicalSpace.Opens M := ⊤
  have hU : Nonempty U := ⟨⟨p, by simp [U]⟩⟩
  obtain ⟨F₀, hF₀s, _, hF₀val, _, _⟩ :=
    DifferentialGeometry.Topology.PartialDiffeomorph.exists_corestrictOpen
      F U hU (by intro q _; simp [U])
  have hF₀exp : ∀ u ∈ F₀.source, (F₀ u : M) = framedExpMap g p u := by
    intro u hu
    have hh := hF₀val u (hF₀s ▸ hu)
    exact hh.trans (congrFun hF u)
  have hmetric {u v : E} (hu : u ∈ F.source) (hv : v ∈ F.source) :
      riemannianEDistOf g (F u) (F v) ≤
        ENNReal.ofReal ((161 / 160 : ℝ) * dist u v) := by
    have hh := riemannianEDistOf_le_of_open_normal_chart g p U F₀
      (hF₀s.trans hFs) hF₀exp hsmall hsecR (hF₀s.symm ▸ hu) (hF₀s.symm ▸ hv)
    have hh' := (DifferentialGeometry.riemannianEDistOf_le_restrictOpen
      g U (F₀ u) (F₀ v)).trans hh
    rwa [hF₀val u hu, hF₀val v hv] at hh'
  have hidentify (y : E) (hy : y ∈ Ψ.target) :
      y ∈ e.target ∧ F (e.symm y) = Ψ.symm y := by
    have hys : Ψ.symm y ∈ Ψ.source := Ψ.map_target hy
    have hyF : Ψ.symm y ∈ F.target := by
      rw [hFt]
      exact hΨs ▸ hys
    have hinF : F.symm (Ψ.symm y) ∈ F.source := F.map_target hyF
    have hine : F.symm (Ψ.symm y) ∈ e.source := by
      rw [hes, ← hFs]
      exact hinF
    have hevalue : e (F.symm (Ψ.symm y)) = y := by
      rw [he]
      change Φ (framedExpMap g p (F.symm (Ψ.symm y))) = y
      have hback : framedExpMap g p (F.symm (Ψ.symm y)) = Ψ.symm y := by
        rw [← hF]
        exact F.right_inv hyF
      rw [hback]
      exact (hΨΦ hys).symm.trans (Ψ.right_inv hy)
    have hyE : y ∈ e.target := hevalue ▸ e.map_source hine
    have hinverse : e.symm y = F.symm (Ψ.symm y) := by
      have hh := e.left_inv hine
      rw [hevalue] at hh
      exact hh
    refine ⟨hyE, ?_⟩
    rw [hinverse]
    exact F.right_inv hyF
  intro z hz w hw
  obtain ⟨hze, hzinverse⟩ := hidentify z hz
  obtain ⟨hwe, hwinverse⟩ := hidentify w hw
  have hzF : e.symm z ∈ F.source := by
    rw [hFs, ← hes]
    exact e.map_target hze
  have hwF : e.symm w ∈ F.source := by
    rw [hFs, ← hes]
    exact e.map_target hwe
  have hdist : dist (e.symm z) (e.symm w) ≤ (4 / 3 : ℝ) * dist z w := by
    simpa only [NNReal.coe_div, NNReal.coe_ofNat] using heLip.dist_le_mul z hze w hwe
  calc
    riemannianEDistOf g (Ψ.symm z) (Ψ.symm w) =
        riemannianEDistOf g (F (e.symm z)) (F (e.symm w)) := by
      rw [hzinverse, hwinverse]
    _ ≤ ENNReal.ofReal ((161 / 160 : ℝ) * dist (e.symm z) (e.symm w)) :=
      hmetric hzF hwF
    _ ≤ ENNReal.ofReal (2 * dist z w) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [dist_nonneg (x := z) (y := w)]

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section
open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Variation CovariantDerivativeAlong VolumeComparison
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Two actual affine models of the fixed distance coordinates, expressed in
one native frame through the same radial parallel transport. The derivative
discrepancy and the displaced constant term are both derived from geometry. -/
theorem signedSquaredDistanceCoordinates_affine_models_comparison
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ q ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let Φ := signedSquaredDistanceCoordinates g p a
      ∀ x ∈ riemannianBallOf g p (a / 8), ∀ z : E, ‖z‖ ≤ a / 16 →
      let y := framedExpMap g x z
      ∀ A : E ≃ₗᵢ[ℝ] E,
      (∀ w : E, ∃ P : ∀ τ : ℝ, TangentSpace I
          (radialCurve (I := I) g x (normalFrame g x z) τ),
        (P 0 : E) = normalFrame g x w ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
          (chartRepAt (I := I) (radialCurve (I := I) g x (normalFrame g x z)) P τ) τ) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1,
          covDerivAlong (I := I) g (radialCurve (I := I) g x (normalFrame g x z)) P τ = 0) ∧
        (P 1 : E) = normalFrame g y (A w)) →
      let Bx : E →L[ℝ] E := (mvfderiv I Φ x).comp
        (normalFrame g x).toContinuousLinearMap
      let By : E →L[ℝ] E := (mvfderiv I Φ y).comp
        (normalFrame g y).toContinuousLinearMap
      let Hbound := (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a
      (∀ w : E, ‖By (A w) - Bx w‖ ≤ Hbound * ‖z‖ * ‖w‖) ∧
      ‖Φ x - (Φ y - By (A z))‖ ≤ (3 / 2 : ℝ) * Hbound * ‖z‖ ^ 2 := by
  intro ρ p hp a ha haρ
  let Φ := signedSquaredDistanceCoordinates g p a
  change ∀ x ∈ riemannianBallOf g p (a / 8), ∀ z : E, ‖z‖ ≤ a / 16 → _
  intro x hx z hz y A hA
  let Bx : E →L[ℝ] E := (mvfderiv I Φ x).comp
    (normalFrame g x).toContinuousLinearMap
  let By : E →L[ℝ] E := (mvfderiv I Φ y).comp
    (normalFrame g y).toContinuousLinearMap
  let Hbound := (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a
  change (∀ w : E, ‖By (A w) - Bx w‖ ≤ Hbound * ‖z‖ * ‖w‖) ∧ _
  have hlinear (w : E) : ‖By (A w) - Bx w‖ ≤ Hbound * ‖z‖ * ‖w‖ :=
    signedSquaredDistanceCoordinates_differential_sub_parallel_le
      g p₀ hK hι hinj hsec p hp a ha haρ x hx z hz A hA w
  have hv : Real.sqrt (g.inner x (normalFrame g x z) (normalFrame g x z)) ≤ a / 16 := by
    simpa only [normalFrame_sqrt] using hz
  have ht := (signedSquaredDistanceCoordinates_taylor_on_uniform_ball
    g p₀ hK hι hinj hsec p hp a ha haρ x hx (normalFrame g x z) hv).2.2
  rw [normalFrame_normSq] at ht
  have hcoef : (25 / 32 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a =
      Hbound / 2 := by dsimp only [Hbound]; ring
  rw [hcoef] at ht
  change ‖Φ y - (Φ x + Bx z)‖ ≤ (Hbound / 2) * ‖z‖ ^ 2 at ht
  refine ⟨hlinear, ?_⟩
  have hid : Φ x - (Φ y - By (A z)) =
      -(Φ y - (Φ x + Bx z)) + (By (A z) - Bx z) := by abel
  rw [hid]
  calc
    _ ≤ ‖-(Φ y - (Φ x + Bx z))‖ + ‖By (A z) - Bx z‖ := norm_add_le _ _
    _ = ‖Φ y - (Φ x + Bx z)‖ + ‖By (A z) - Bx z‖ := by rw [norm_neg]
    _ ≤ (Hbound / 2) * ‖z‖ ^ 2 + Hbound * ‖z‖ * ‖z‖ := add_le_add ht (hlinear z)
    _ = (3 / 2 : ℝ) * Hbound * ‖z‖ ^ 2 := by ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end

noncomputable section

open Bundle Filter Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

section TargetBuffer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The only sampling-set mechanism: preserve the center through the genuine
inverse law, and use the supplied target buffer and physical inverse bound. -/
private theorem sampling_ball_of_target_buffer
    (g : SmoothRiemannianMetric I M)
    (Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    {x : M} (hx : x ∈ Θ.source) {b t : ℝ} (ht : 0 < t)
    (hbuffer : Metric.closedBall (0 : E) b ⊆ Θ.target)
    (hmargin : ‖Θ x‖ + t ≤ b)
    (hinverse : ∀ z ∈ Θ.target, ∀ w ∈ Θ.target,
      riemannianEDistOf g (Θ.symm z) (Θ.symm w) ≤
        ENNReal.ofReal (2 * dist z w)) :
    Metric.ball (Θ x) t ⊆ Θ.target ∧
      Θ.symm '' Metric.ball (Θ x) t ⊆ riemannianBallOf g x (2 * t) := by
  have hballs : Metric.ball (Θ x) t ⊆ Metric.ball (0 : E) b := by
    apply Metric.ball_subset_ball'
    simpa only [dist_zero_right, add_comm] using hmargin
  have htarget : Metric.ball (Θ x) t ⊆ Θ.target :=
    fun y hy => hbuffer (Metric.ball_subset_closedBall (hballs hy))
  refine ⟨htarget, ?_⟩
  rintro q ⟨y, hy, rfl⟩
  have hd := hinverse (Θ x) (Θ.map_source hx) y (htarget hy)
  have hleft : Θ.symm (Θ x) = x := Θ.left_inv hx
  rw [hleft] at hd
  have hyt : dist (Θ x) y < t := by
    simpa only [Metric.mem_ball, dist_comm] using hy
  exact hd.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * t)).mpr
      (mul_lt_mul_of_pos_left hyt (by norm_num : (0 : ℝ) < 2)))

end TargetBuffer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The literal landmark map has the rootwise forward norm bound on its actual
physical source. The distance is finite there; no global metric conversion or
positive-dimensional assumption is used. -/
theorem norm_signedSquaredDistanceCoordinates_le_riemannianEDistOf
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ q ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let R := a / (4 * max 1 (Real.sqrt (Module.finrank ℝ E)))
      ∀ x ∈ riemannianBallOf g p R,
        ‖signedSquaredDistanceCoordinates g p a x‖ ≤
          (5 / 4 : ℝ) * (riemannianEDistOf g p x).toReal := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ
  let R := a / (4 * max 1 (Real.sqrt (Module.finrank ℝ E)))
  let T := signedSquaredDistanceCoordinates g p a ∘ framedExpMap g p
  change ∀ x ∈ riemannianBallOf g p R,
    ‖signedSquaredDistanceCoordinates g p a x‖ ≤
      (5 / 4 : ℝ) * (riemannianEDistOf g p x).toReal
  obtain ⟨hR, hRa, hTzero, _, hLip, _⟩ :=
    exists_signedSquaredDistanceCoordinates_root_inverse g p₀ hK hι hinj hsec
      p hp a ha haρ
  obtain ⟨hρ, _, hshort⟩ :=
    squaredDistance_hessian_bound_at_short_endpoint_on_buffered_uniform_ball
      g p₀ hK hι hinj hsec
  have hpbuffer : p ∈ riemannianBallOf g p₀ (5 / 4) :=
    hp.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨_, _, _, _, _, _, _, hip, hlp, _, _⟩ :=
    hshort p hpbuffer p 0 le_rfl hρ.le
      (by simp only [riemannianEDistOf_self, ENNReal.ofReal_zero, le_refl])
  have hR4 : R ≤ 4 * ρ := by linarith
  have hsub : Metric.ball (0 : E) R ⊆ Metric.ball (0 : E) (4 * ρ) :=
    Metric.ball_subset_ball hR4
  have hi : InjOn (framedExpMap g p) (Metric.ball (0 : E) R) := hip.mono hsub
  have hl : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R) :=
    fun z => hlp ⟨z, hsub z.2⟩
  have himage := image_framedExpMap_ball_eq_riemannianBallOf g p hR
    (fun z hz => exp_dom_of_inj g p hi hz) hl
  intro x hx
  obtain ⟨z, hz, hzx⟩ := himage.symm ▸ hx
  have hnorm := norm_eq_riemannianEDist_framedExpMap g p hi hl hz
  rw [hzx] at hnorm
  have herror : ‖T z - z‖ ≤ (1 / 4 : ℝ) * ‖z‖ := by
    simpa only [hTzero, sub_zero, sub_self, dist_zero_right,
      NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one] using
      hLip.dist_le_mul z hz 0 (Metric.mem_ball_self hR)
  have htriangle : ‖T z‖ ≤ ‖T z - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (T z - z) z
  have hbound : ‖T z‖ ≤ (5 / 4 : ℝ) * ‖z‖ := by linarith
  simpa only [T, Function.comp_apply, hzx, hnorm] using hbound

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Sampling balls centered at literal landmark values lie in the genuine
target of the same supplied physical chart. Their full inverse images lie in
the original physical ball of twice the sampling radius. The hypotheses derive
the target and native-ball guards required by the arbitrary-root-measure fit. -/
theorem signedSquaredDistanceCoordinates_sampling_ball
    (g : SmoothRiemannianMetric I M) (p₀ : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ q ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let R := a / (4 * max 1 (Real.sqrt (Module.finrank ℝ E)))
      let Φ := signedSquaredDistanceCoordinates g p a
      ∀ Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
        Θ.source = riemannianBallOf g p R → EqOn Θ Φ Θ.source →
        Metric.closedBall (0 : E) (R / 4) ⊆ Θ.target →
        ∀ x ∈ riemannianBallOf g p (R / 8), ∀ t : ℝ, 0 < t → t ≤ R / 16 →
          Metric.ball (Φ x) t ⊆ Θ.target ∧
            Θ.symm '' Metric.ball (Φ x) t ⊆ riemannianBallOf g x (2 * t) := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ
  let R := a / (4 * max 1 (Real.sqrt (Module.finrank ℝ E)))
  let Φ := signedSquaredDistanceCoordinates g p a
  change ∀ Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
    Θ.source = riemannianBallOf g p R → EqOn Θ Φ Θ.source →
    Metric.closedBall (0 : E) (R / 4) ⊆ Θ.target → _
  intro Θ hsource hvalue hbuffer x hx t ht htR
  have hR : 0 < R := by dsimp only [R]; positivity
  have hxR : x ∈ riemannianBallOf g p R :=
    riemannianBallOf_mono g p (by linarith : R / 8 ≤ R) hx
  have hxsource : x ∈ Θ.source := hsource.symm ▸ hxR
  have hfinite : riemannianEDistOf g p x ≠ ⊤ :=
    ne_top_of_lt (hx.trans_le le_top)
  have hdist : (riemannianEDistOf g p x).toReal < R / 8 :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfinite).mp hx
  have hforward := norm_signedSquaredDistanceCoordinates_le_riemannianEDistOf
    g p₀ hK hι hinj hsec p hp a ha haρ x hxR
  have hmargin : ‖Θ x‖ + t ≤ R / 4 := by
    rw [hvalue hxsource]
    change ‖Φ x‖ ≤ (5 / 4 : ℝ) * (riemannianEDistOf g p x).toReal at hforward
    linarith
  have hinverse := riemannianEDistOf_signedSquaredDistanceCoordinates_symm_le
    g p₀ hK hι hinj hsec p hp a ha haρ Θ hsource hvalue
  simpa only [hvalue hxsource] using
    sampling_ball_of_target_buffer g Θ hxsource ht hbuffer hmargin hinverse

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
