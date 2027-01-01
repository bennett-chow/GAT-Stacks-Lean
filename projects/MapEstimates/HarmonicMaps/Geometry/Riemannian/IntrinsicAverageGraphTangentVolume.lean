/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageRetainedAffine
import HarmonicMaps.Geometry.WeightedAffineProjection
import HarmonicMaps.Geometry.Riemannian.NormalTangentVolume
import HarmonicMaps.Geometry.Riemannian.NormalExponentialInverse
import HarmonicMaps.Analysis.InnerProductSpace.GraphDistortion
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageNormalPatch
import HarmonicMaps.Analysis.InnerProductSpace.WeightedProjectionImageNormal
import Mathlib.Analysis.Normed.Affine.Isometry

/-! # Tangent volume of the same intrinsic update on the actual old graph

One coarse family of actual radial transports precedes all fine data. At an
actual graph point, retained affine coherence, height and slope give the
quadratic directional bounds. The retained-affine producer supplies physical
regularity, domains, displacement and operator error for the same full Q.
The private conditional estimate identifies the physical derivative and keeps
both original-metric tangent factors at the physical radius 12*s. The exponent
is the dimension of the actual graph tangent range.

Source: Chow--Jiang--Naber, Chapter6, p:reifenberg:intrinsic_graph_tangent_volume
and e:reifenberg:intrinsic_graph_tangent_volume, working revision V194.
Assigned-family coherence, partial-coverage recurrence, tangent integration
and recursive mass remain separate.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric EuclideanGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem retained_physical_map_chart_chain
    (Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (Q : M → M)
    {z : E} (hz : z ∈ Fb.source)
    (hQ : ContMDiffAt I I 1 Q (Fb z)) (hout : Q (Fb z) ∈ Fb.target) :
    let Sb : E → E := fun w => Fb.symm (Q (Fb w))
    ContDiffAt ℝ 1 Sb z ∧
      ∀ v : E,
        (mfderiv 𝓘(ℝ, E) I Fb (Sb z) (fderiv ℝ Sb z v) : E) =
          mfderiv I I Q (Fb z) (mfderiv 𝓘(ℝ, E) I Fb z v) := by
  let Sb : E → E := fun w => Fb.symm (Q (Fb w))
  have hFb : ContMDiffAt 𝓘(ℝ, E) I 1 Fb z :=
    (Fb.contMDiffOn.contMDiffAt (Fb.open_source.mem_nhds hz)).of_le (by norm_num)
  have hQFb : ContMDiffAt 𝓘(ℝ, E) I 1 (fun w => Q (Fb w)) z :=
    hQ.comp z hFb
  have hSb : ContDiffAt ℝ 1 Sb z :=
    (((Fb.symm.contMDiffOn.contMDiffAt (Fb.open_target.mem_nhds hout)).of_le
      (by norm_num)).comp z hQFb).contDiffAt
  have hSbsource : Sb z ∈ Fb.source := Fb.map_target hout
  have heq : (fun w => Fb (Sb w)) =ᶠ[𝓝 z] (fun w => Q (Fb w)) := by
    filter_upwards [hQFb.continuousAt.preimage_mem_nhds
      (Fb.open_target.mem_nhds hout)] with w hw
    exact Fb.right_inv hw
  refine ⟨hSb, ?_⟩
  intro v
  have hleft := mfderiv_comp_apply z
    (Fb.mdifferentiableAt (by norm_num) hSbsource)
    (hSb.contMDiffAt.mdifferentiableAt (by norm_num)) v
  rw [mfderiv_eq_fderiv] at hleft
  have hright := mfderiv_comp_apply z
    (hQ.mdifferentiableAt (by norm_num)) (hFb.mdifferentiableAt (by norm_num)) v
  have hsame := congrArg (fun D => D v)
    (heq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := I))
  change (mfderiv 𝓘(ℝ, E) I (fun w => Fb (Sb w)) z v : E) =
    mfderiv 𝓘(ℝ, E) I (fun w => Q (Fb w)) z v at hsame
  exact hleft.symm.trans (hsame.trans hright)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual retained update has physical-scale tangent-volume bounds once
its retained affine comparator has horizontal and normal directional bounds.
The output domain, coordinate norm, actual physical chain identity, and length
error are derived. The input tangent plane and every affine comparator remain
the supplied ones. -/
private theorem retained_normal_patch_tangent_normDet_bounds
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hsec : ∀ x ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I x,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ b ∈ riemannianBallOf g p (3 / 4), ∀ s : ℝ, 0 < s → 48 * s ≤ ρ →
    ∀ Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
    Fb.source = ball (0 : E) (2 * ρ) →
    Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
    ∀ {α : Type*} (J : Finset α) (xi : α → M) (A : α → E ≃ₗᵢ[ℝ] E)
      (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)]
      (φ : α → M → ℝ) (Q : M → M) (M₀ : ℝ) (z : E),
    z ∈ closedBall (0 : E) s →
    ContMDiffAt I I 1 Q (Fb z) →
    riemannianEDistOf g (Fb z) (Q (Fb z)) ≤ ENNReal.ofReal (10 * s) →
    let Sb : E → E := fun w => Fb.symm (Q (Fb w))
    let a : α → E := fun i => Fb.symm (xi i)
    let ell : α → E → E := fun i w => a i + (A i).symm
      (orthogonalProjection (planes i) (A i (w - a i)) : E)
    let σ₀ : E → E := fun w => w + ∑ i ∈ J, φ i (Fb w) • (ell i w - w)
    ‖fderiv ℝ Sb z - fderiv ℝ σ₀ z‖ ≤ 300000 * (1 + M₀) * K ^ 2 * s ^ 2 →
    ∀ (P Horz : Submodule ℝ E) (c ε η : ℝ), 0 ≤ c →
    (∀ v : P, ‖Horz.starProjection (fderiv ℝ σ₀ z v - (v : E))‖ ≤
      c * ‖Horz.starProjection (v : E)‖) →
    (∀ v : P, ‖Horzᗮ.starProjection (v : E)‖ ≤
      ε * ‖Horz.starProjection (v : E)‖) →
    (∀ v : P, ‖Horzᗮ.starProjection (fderiv ℝ σ₀ z v)‖ ≤
      η * ‖Horz.starProjection (v : E)‖) →
    let q := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 +
      300000 * (1 + M₀) * K ^ 2 * s ^ 2
    q ≤ 1 →
    let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
    let T : E → E →ₗ[ℝ] E := fun w =>
      (normalFrame g (Fb w)).symm.toLinearMap.comp
        (mfderiv 𝓘(ℝ, E) I Fb w).toLinearMap
    let input := (T z).comp P.subtype
    let output := (T (Sb z)).comp ((fderiv ℝ Sb z).toLinearMap.comp P.subtype)
    Q (Fb z) ∈ Fb.target ∧ Fb (Sb z) = Q (Fb z) ∧ ‖Sb z‖ ≤ 11 * s ∧
      z ∈ ball (0 : E) (12 * s) ∧ Sb z ∈ ball (0 : E) (12 * s) ∧
      ContDiffAt ℝ 1 Sb z ∧
      (∀ v : E,
        (mfderiv 𝓘(ℝ, E) I Fb (Sb z) (fderiv ℝ Sb z v) : E) =
          mfderiv I I Q (Fb z) (mfderiv 𝓘(ℝ, E) I Fb z v)) ∧
      (∀ v : P, |‖fderiv ℝ Sb z v‖ - ‖(v : E)‖| ≤ q * ‖(v : E)‖) ∧
      0 < input.normDet ∧
      (((1 - δ) * (1 - q)) / (1 + δ)) ^ Module.finrank ℝ P * input.normDet ≤
        output.normDet ∧
      output.normDet ≤
        (((1 + δ) * (1 + q)) / (1 - δ)) ^ Module.finrank ℝ P * input.normDet := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ ≤ 1 / 16 := min_le_left _ _
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hKρ : K * ρ ≤ 1 / 16 := by
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hc := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  dsimp only
  intro b hb s hs hsρ Fb hsrc htgt hFb α J xi A planes hplanes φ Q M₀ z hz hQ hmove
  let Sb : E → E := fun w => Fb.symm (Q (Fb w))
  let a : α → E := fun i => Fb.symm (xi i)
  let ell : α → E → E := fun i w => a i + (A i).symm
    (orthogonalProjection (planes i) (A i (w - a i)) : E)
  let σ₀ : E → E := fun w => w + ∑ i ∈ J, φ i (Fb w) • (ell i w - w)
  intro hD P Horz c ε η hc hh hu hv
  let e := 300000 * (1 + M₀) * K ^ 2 * s ^ 2
  let q := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 + e
  intro hq
  change ‖fderiv ℝ Sb z - fderiv ℝ σ₀ z‖ ≤ e at hD
  have he : 0 ≤ e := (norm_nonneg _).trans hD
  have hq₀ : 0 ≤ q := by dsimp only [q]; positivity
  have hlength (v : P) : |‖fderiv ℝ Sb z v‖ - ‖(v : E)‖| ≤ q * ‖(v : E)‖ := by
    exact Horz.abs_norm_apply_sub_norm_le_of_projection_bounds
      (fderiv ℝ Sb z) (fderiv ℝ σ₀ z) hc hD (hh v) (hu v) (hv v)
  have hzn : ‖z‖ ≤ s := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hs12 : 12 * s ≤ ρ / 4 := by linarith
  have hzsrc : z ∈ Fb.source := by
    rw [hsrc, mem_ball, dist_zero_right]
    exact hzn.trans_lt (by linarith : s < 2 * ρ)
  have hinj₂ : InjOn (framedExpMap g b) (ball (0 : E) (2 * ρ)) := by
    rw [← hsrc, ← hFb]
    exact Fb.injOn
  have hbz : riemannianEDistOf g b (Fb z) ≤ ENNReal.ofReal s := by
    have hd := riemannianEDistOf_expMap_le g b
      (exp_dom_of_inj g b hinj₂ (hsrc ▸ hzsrc))
    rw [normalFrame_sqrt] at hd
    change riemannianEDistOf g b (framedExpMap g b z) ≤ _ at hd
    rw [← hFb] at hd
    exact hd.trans (ENNReal.ofReal_le_ofReal hzn)
  have hbQ : riemannianEDistOf g b (Q (Fb z)) ≤ ENNReal.ofReal (11 * s) := by
    calc
      _ ≤ riemannianEDistOf g b (Fb z) + riemannianEDistOf g (Fb z) (Q (Fb z)) :=
        riemannianEDistOf_triangle g b (Fb z) (Q (Fb z))
      _ ≤ ENNReal.ofReal s + ENNReal.ofReal (10 * s) := add_le_add hbz hmove
      _ = ENNReal.ofReal (11 * s) := by
        rw [← ENNReal.ofReal_add hs.le (by positivity : 0 ≤ 10 * s)]
        congr 1
        ring
  have hQtgt : Q (Fb z) ∈ Fb.target := by
    rw [htgt]
    exact hbQ.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * ρ)).mpr
      (by linarith : 11 * s < 2 * ρ))
  have hout : Fb (Sb z) = Q (Fb z) := Fb.right_inv hQtgt
  have hSsrc : Sb z ∈ Fb.source := Fb.map_target hQtgt
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g b) (ball (0 : E) (2 * ρ)) := by
    intro w
    rw [← hFb]
    exact Fb.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (hsrc.symm ▸ w.2)
  have hSnorm : ‖Sb z‖ = (riemannianEDistOf g b (Q (Fb z))).toReal := by
    have hn := norm_eq_riemannianEDist_framedExpMap g b hinj₂ hloc (hsrc ▸ hSsrc)
    change ‖Sb z‖ = (riemannianEDistOf g b (framedExpMap g b (Sb z))).toReal at hn
    rwa [← hFb, hout] at hn
  have hSbound : ‖Sb z‖ ≤ 11 * s := by
    rw [hSnorm]
    have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbQ
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 11 * s)] using hd
  have hz12 : z ∈ ball (0 : E) (12 * s) := by
    rw [mem_ball, dist_zero_right]
    exact hzn.trans_lt (by linarith)
  have hS12 : Sb z ∈ ball (0 : E) (12 * s) := by
    rw [mem_ball, dist_zero_right]
    exact hSbound.trans_lt (by linarith)
  obtain ⟨hSb, hchain⟩ := retained_physical_map_chart_chain Fb Q hzsrc hQ hQtgt
  have hinj12 : InjOn (framedExpMap g b) (ball (0 : E) (12 * s)) :=
    hinj₂.mono (ball_subset_ball (by linarith : 12 * s ≤ 2 * ρ))
  have hK12 : K * (12 * s) ≤ 1 / 64 := by
    have hm := mul_le_mul_of_nonneg_left hs12 hK
    nlinarith
  have hsmall : K ^ 2 * (12 * s) ^ 2 ≤ 1 / 2 := by
    have hsquare := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 12 * s))
      (by norm_num : (0 : ℝ) ≤ 1 / 64)).mpr hK12
    nlinarith
  have hsec12 : ∀ x ∈ riemannianBallOf g b (12 * s), ∀ v w : TangentSpace I x,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K ^ 2 := by
    intro x hx v w hvw
    apply hsec x ?_ v w hvw
    calc riemannianEDistOf g p x
        ≤ riemannianEDistOf g p b + riemannianEDistOf g b x :=
          riemannianEDistOf_triangle g p b x
      _ ≤ ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (12 * s) := add_le_add hb.le hx.le
      _ = ENNReal.ofReal (3 / 4 + 12 * s) :=
        (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by positivity)).symm
      _ < ENNReal.ofReal (2 : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  refine ⟨hQtgt, hout, hSbound, hz12, hS12, hSb, hchain, hlength, ?_⟩
  have hvolume := framedExpMap_tangent_normDet_bounds g b hinj12 hsmall hsec12
    z (Sb z) hz12 hS12 P (fderiv ℝ Sb z) hq₀ hq hlength
  dsimp only at hvolume
  change (Fb : E → M) = framedExpMap g b at hFb
  rw [← hFb] at hvolume
  exact hvolume

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric EuclideanGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same retained intrinsic average has physical tangent-volume bounds on
an actual graph tangent range. Retained affine coherence and old height/slope
supply the directional bounds; the genuine geometric producer supplies Q.
Only the final scalar smallness is retained as an explicit condition. -/
theorem exists_retained_intrinsic_average_graph_tangent_normDet_bounds
    {α : Type*} (J : Finset α)
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ (Φ : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
      (L : (x : M) → M → TangentSpace I x),
      Φ.source = {v | v.proj ∈ riemannianBallOf g p (3 / 2) ∧
        Real.sqrt (g.inner v.proj v.snd v.snd) < 4 * ρ} →
      Φ.target = {c | c.1 ∈ riemannianBallOf g p (3 / 2) ∧
        riemannianEDistOf g c.1 c.2 < ENNReal.ofReal (4 * ρ)} →
      (∀ v ∈ Φ.source, Φ v = (v.proj, expMap (I := I) g v.proj v.snd)) →
      (∀ c ∈ Φ.target,
        (⟨c.1, L c.1 c.2⟩ : TangentBundle I M) = Φ.symm c) →
      ∀ b ∈ riemannianBallOf g p (3 / 4), ∀ xi : α → M,
      (∀ i ∈ J, xi i ∈ riemannianClosedBallOf g b (ρ / 4)) →
      ∀ Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      ∀ Fi : α → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
        Fb.source = ball (0 : E) (2 * ρ) →
        Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
        (∀ i ∈ J, (Fi i).source = ball (0 : E) (2 * ρ) ∧
          (Fi i).target = riemannianBallOf g (xi i) (2 * ρ) ∧
          (Fi i).toFun = framedExpMap g (xi i)) →
        let a : α → E := fun i => Fb.symm (xi i)
        let T := fun i => Fb.trans (Fi i).symm
        ∃ A : α → E ≃ₗᵢ[ℝ] E,
          (∀ i, i ∉ J → A i = LinearIsometryEquiv.refl ℝ E) ∧
          (∀ i ∈ J,
            (∀ w : E,
              ∃ W : ∀ t : ℝ, TangentSpace I
                  (radialCurve (I := I) g b (normalFrame g b (a i)) t),
                (W 0 : E) = normalFrame g b w ∧
                (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
                  (chartRepAt (I := I)
                    (radialCurve (I := I) g b (normalFrame g b (a i))) W t) t) ∧
                (∀ t ∈ Icc (0 : ℝ) 1,
                  covDerivAlong (I := I) g
                    (radialCurve (I := I) g b (normalFrame g b (a i))) W t = 0) ∧
                (W 1 : E) = normalFrame g (xi i) (A i w)) ∧
            ‖a i‖ = (riemannianEDistOf g b (xi i)).toReal ∧
            a i ∈ (T i).source ∧ T i (a i) = 0) ∧
          ∀ s : ℝ, 0 < s → 48 * s ≤ ρ →
          ∀ (planes : α → AffineSubspace ℝ E) [∀ i, Nonempty (planes i)],
          ∀ (φ : α → M → ℝ) (M₀ : ℝ),
          let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
          let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
          let V : (x : M) → TangentSpace I x :=
            fun x => ∑ i ∈ J, φ i x • L x (P i x)
          let Q : M → M := fun x => expMap (I := I) g x (V x)
          let Sb : E → E := fun w => Fb.symm (Q (Fb w))
          let ell : α → E → E :=
            fun i w => a i + (A i).symm (piL i (A i (w - a i)))
          let σ₀ : E → E := fun w => w + ∑ i ∈ J, φ i (Fb w) • (ell i w - w)
          ∀ (Horz : Submodule ℝ E) (q₀ : E) (u : Horz → Horzᗮ) (h : Horz) (γ ε : ℝ),
          let R : Horz → E := fun v => q₀ + (v : E) + (u v : E)
          let z := R h
          DifferentiableAt ℝ u h → 0 ≤ γ → 0 ≤ ε → z ∈ closedBall (0 : E) s →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb z)) →
          (∀ i ∈ J, 0 ≤ φ i (Fb z)) →
          (∑ i ∈ J, φ i (Fb z) ≤ 1) →
          s * (∑ i ∈ J, ‖fderiv ℝ (fun w => φ i (Fb w)) z‖) ≤ M₀ →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            let F := (A i).symm.toAffineIsometryEquiv.trans
              (AffineIsometryEquiv.constVAdd ℝ E (a i))
            ‖Horz.starProjection -
              ((planes i).map F.toAffineIsometry.toAffineMap).direction.starProjection‖ ≤ γ) →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) → ‖ell i q₀ - q₀‖ ≤ γ * s) →
          ‖h‖ ≤ s → ‖u h‖ ≤ ε * s → ‖fderiv ℝ u h‖ ≤ ε →
          let Tang := LinearMap.range (fderiv ℝ R h).toLinearMap
          let c := γ ^ 2 + γ * ε + M₀ * (1 + ε) * (2 * γ ^ 2 + γ * ε)
          let η := ε + γ + γ ^ 2 * ε +
            M₀ * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
          let err := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 +
            300000 * (1 + M₀) * K ^ 2 * s ^ 2
          err ≤ 1 →
          let δ := (2 / 5 : ℝ) * (K ^ 2 * (12 * s) ^ 2)
          let frameD : E → E →ₗ[ℝ] E := fun w =>
            (normalFrame g (Fb w)).symm.toLinearMap.comp
              (mfderiv 𝓘(ℝ, E) I Fb w).toLinearMap
          let input := (frameD z).comp Tang.subtype
          let output := (frameD (Sb z)).comp ((fderiv ℝ Sb z).toLinearMap.comp Tang.subtype)
          Fb z ∈ riemannianBallOf g p 1 ∧ z ∈ Fb.source ∧
            ContMDiffAt I I 1 Q (Fb z) ∧
            riemannianEDistOf g (Fb z) (Q (Fb z)) ≤ ENNReal.ofReal (10 * s) ∧
            ‖Sb z - σ₀ z‖ ≤ 300000 * K ^ 2 * s ^ 3 ∧
            ‖fderiv ℝ Sb z - fderiv ℝ σ₀ z‖ ≤
              300000 * (1 + M₀) * K ^ 2 * s ^ 2 ∧
            Q (Fb z) ∈ Fb.target ∧ Fb (Sb z) = Q (Fb z) ∧ ‖Sb z‖ ≤ 11 * s ∧
            z ∈ ball (0 : E) (12 * s) ∧ Sb z ∈ ball (0 : E) (12 * s) ∧
            ContDiffAt ℝ 1 Sb z ∧
            (∀ v : E,
              (mfderiv 𝓘(ℝ, E) I Fb (Sb z) (fderiv ℝ Sb z v) : E) =
                mfderiv I I Q (Fb z) (mfderiv 𝓘(ℝ, E) I Fb z v)) ∧
            (∀ v : Tang, |‖fderiv ℝ Sb z v‖ - ‖(v : E)‖| ≤ err * ‖(v : E)‖) ∧
            0 < input.normDet ∧
            (((1 - δ) * (1 - err)) / (1 + δ)) ^ Module.finrank ℝ Tang * input.normDet ≤
              output.normDet ∧
            output.normDet ≤
              (((1 + δ) * (1 + err)) / (1 - δ)) ^ Module.finrank ℝ Tang * input.normDet := by
  classical
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hbsrc hbtgt hFb hFi
  let a : α → E := fun i => Fb.symm (xi i)
  obtain ⟨A, hAoutside, hprovenance, hcomparison⟩ :=
    exists_retained_intrinsic_average_affine_comparison J g p hK hι hinj hsec
      Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hbsrc hbtgt hFb hFi
  refine ⟨A, hAoutside, hprovenance, ?_⟩
  intro s hs hsρ planes hplanes φ M₀
  let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
  let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ J, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let Sb : E → E := fun w => Fb.symm (Q (Fb w))
  let ell : α → E → E := fun i w => a i + (A i).symm (piL i (A i (w - a i)))
  let σ₀ : E → E := fun w => w + ∑ i ∈ J, φ i (Fb w) • (ell i w - w)
  intro Horz q₀ u h γ ε
  let R : Horz → E := fun v => q₀ + (v : E) + (u v : E)
  let z := R h
  intro hu hγ hε hz hclose hoff hφ ha hsum hcut hgap hres hh hheight hslope
  let Tang := LinearMap.range (fderiv ℝ R h).toLinearMap
  let c := γ ^ 2 + γ * ε + M₀ * (1 + ε) * (2 * γ ^ 2 + γ * ε)
  let η := ε + γ + γ ^ 2 * ε + M₀ * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)
  let err := 2 * c + c ^ 2 + ε ^ 2 + η ^ 2 +
    300000 * (1 + M₀) * K ^ 2 * s ^ 2
  intro hsmall
  change err ≤ 1 at hsmall
  obtain ⟨hq1, hzFb, _, _, _, hQdist, hQC1, _, _, _, hvalue, hderiv⟩ :=
    hcomparison s hs hsρ planes φ M₀ z hz hclose hoff hφ ha hsum hcut
  change ContMDiffAt I I 1 Q (Fb z) at hQC1
  change riemannianEDistOf g (Fb z) (Q (Fb z)) ≤ ENNReal.ofReal (10 * s) at hQdist
  change ‖Sb z - σ₀ z‖ ≤ 300000 * K ^ 2 * s ^ 3 at hvalue
  change ‖fderiv ℝ Sb z - fderiv ℝ σ₀ z‖ ≤
    300000 * (1 + M₀) * K ^ 2 * s ^ 2 at hderiv
  let ψ : α → E → ℝ := fun i w => φ i (Fb w)
  have hchart : ContMDiffAt 𝓘(ℝ, E) I 1 Fb z :=
    (Fb.contMDiffOn.contMDiffAt (Fb.open_source.mem_nhds hzFb)).of_le (by norm_num)
  have hactive (i : α) (hi : z ∈ tsupport (ψ i)) : Fb z ∈ tsupport (φ i) := by
    by_contra hn
    have hzero := hchart.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
    change ∀ᶠ w in nhds z, ψ i w = 0 at hzero
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hi
  have hψ (i : α) (hi : i ∈ J) (hzi : z ∈ tsupport (ψ i)) :
      DifferentiableAt ℝ (ψ i) z :=
    ((hφ i hi (hactive i hzi)).comp z hchart).contDiffAt.differentiableAt (by norm_num)
  obtain ⟨hc, hblocks⟩ :=
    WeightedAffineProjection.retained_affine_graph_fderiv_projection_bounds
      (r := s) (B := M₀) J a A planes ψ Horz q₀ u h hu (z := z) rfl hγ hε
      (fun i hi hzi => hgap i hi (hactive i hzi))
      (fun i hi hzi => hres i hi (hactive i hzi)) hψ ha hsum hcut hh hheight hslope
  change 0 ≤ c at hc
  change ∀ v : Tang,
    ‖Horz.starProjection (fderiv ℝ σ₀ z v - (v : E))‖ ≤ c * ‖Horz.starProjection v‖ ∧
    ‖Horzᗮ.starProjection (v : E)‖ ≤ ε * ‖Horz.starProjection v‖ ∧
    ‖Horzᗮ.starProjection (fderiv ℝ σ₀ z v)‖ ≤ η * ‖Horz.starProjection v‖ at hblocks
  have hvolume := retained_normal_patch_tangent_normDet_bounds
    g p hK hι hsec b hb s hs hsρ Fb hbsrc hbtgt hFb J xi A planes φ Q M₀ z
    hz hQC1 hQdist hderiv Tang Horz c ε η hc
    (fun v => (hblocks v).1) (fun v => (hblocks v).2.1) (fun v => (hblocks v).2.2) hsmall
  exact ⟨hq1, hzFb, hQC1, hQdist, hvalue, hderiv, hvolume⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
