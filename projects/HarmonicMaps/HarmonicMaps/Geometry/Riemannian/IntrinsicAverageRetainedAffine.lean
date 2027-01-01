/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.NormalConjugatedProjection
import HarmonicMaps.Analysis.WeightedMapPerturbation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageRegularity
import HarmonicMaps.Geometry.Riemannian.IntrinsicAverageNormalPatch

/-! # Pointwise comparison with one retained affine family

Actual radial parallel transports are chosen before fine scales, planes,
weights and evaluation points. The full intrinsic update and full affine
weighted comparator use the same retained family. Fine geometric assumptions
are needed only at the queried closed-active supports, permitting a genuine
buffer between cutoff support and the queried region. Physical C1 regularity
and value/derivative errors are derived for the same map.

Source: Chow--Jiang--Naber, Chapter6, p:reifenberg:retained_intrinsic_affine,
complete working revision V193. The private weighted comparison is used by
the public intrinsic comparison; neither proves recursive coherence or mass.
-/

noncomputable section

open Bundle Manifold Set DifferentialGeometry Metric EuclideanGeometry ContinuousLinearMap
open scoped Manifold ContDiff Topology ENNReal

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
/-- A finite family of actual retained-chart projections has a single choice
of transport isometries, independent of the subsequent scale, planes, weights,
and point. Its literal weighted coordinate update is C¹ and differs from the
literal retained affine update by the stated value and derivative errors.
The physical inverse domains and smooth physical projections are derived on
closed active supports. Coarse transport choices remain fixed before scales,
planes, weights, and query points. -/
private theorem exists_retained_normal_weighted_affine_comparison
    {κ : Type*} (J : Finset κ)
    (g : SmoothRiemannianMetric I M) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ x ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I x,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g x v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ b ∈ riemannianBallOf g p 1, ∀ xi : κ → M,
    (∀ i ∈ J, xi i ∈ riemannianClosedBallOf g b (ρ / 4)) →
    ∀ Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
    ∀ Fi : κ → PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
    Fb.source = ball (0 : E) (2 * ρ) →
    Fb.target = riemannianBallOf g b (2 * ρ) → Fb.toFun = framedExpMap g b →
    (∀ i ∈ J, (Fi i).source = ball (0 : E) (2 * ρ) ∧
      (Fi i).target = riemannianBallOf g (xi i) (2 * ρ) ∧
      (Fi i).toFun = framedExpMap g (xi i)) →
    let a : κ → E := fun i => Fb.symm (xi i)
    let T := fun i => Fb.trans (Fi i).symm
    ∃ A : κ → E ≃ₗᵢ[ℝ] E,
      (∀ i, i ∉ J → A i = LinearIsometryEquiv.refl ℝ E) ∧
      (∀ i ∈ J,
        (∀ w : E,
          ∃ P : ∀ t : ℝ, TangentSpace I
              (radialCurve (I := I) g b (normalFrame g b (a i)) t),
            (P 0 : E) = normalFrame g b w ∧
            (∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ
              (chartRepAt (I := I)
                (radialCurve (I := I) g b (normalFrame g b (a i))) P t) t) ∧
            (∀ t ∈ Icc (0 : ℝ) 1,
              covDerivAlong (I := I) g
                (radialCurve (I := I) g b (normalFrame g b (a i))) P t = 0) ∧
            (P 1 : E) = normalFrame g (xi i) (A i w)) ∧
        ‖a i‖ = (riemannianEDistOf g b (xi i)).toReal ∧
        a i ∈ (T i).source ∧ T i (a i) = 0) ∧
      ∀ s : ℝ, 0 < s → 36 * s ≤ ρ →
      ∀ (L : κ → AffineSubspace ℝ E) [∀ i, Nonempty (L i)],
      ∀ (φ : κ → M → ℝ) (B : ℝ),
      let η := 5184 * K ^ 2 * s ^ 2
      let piL : κ → E → E := fun i w => (orthogonalProjection (L i) w : E)
      let P : κ → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
      let ψ : κ → E → ℝ := fun i w => φ i (Fb w)
      let proj : κ → E → E := fun i w => Fb.symm (P i (Fb w))
      let ell : κ → E → E := fun i w => a i + (A i).symm (piL i (A i (w - a i)))
      let σb : E → E := fun w => w + ∑ i ∈ J, ψ i w • (proj i w - w)
      let σ₀ : E → E := fun w => w + ∑ i ∈ J, ψ i w • (ell i w - w)
      ∀ z ∈ closedBall (0 : E) s,
      (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
        riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
      (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
        ‖(orthogonalProjection (L i) (0 : E) : E)‖ ≤ s) →
      (∀ i ∈ J, Fb z ∈ tsupport (φ i) → ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb z)) →
      (∀ i ∈ J, 0 ≤ φ i (Fb z)) → (∑ i ∈ J, φ i (Fb z)) ≤ 1 →
      s * (∑ i ∈ J, ‖fderiv ℝ (ψ i) z‖) ≤ B →
      0 ≤ η ∧ η ≤ 1 / 64 ∧ z ∈ Fb.source ∧
      (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
        Fb z ∈ (Fi i).target ∧ (Fi i).symm (Fb z) ∈ (Fi i).source ∧
        piL i ((Fi i).symm (Fb z)) ∈ (Fi i).source ∧
        P i (Fb z) ∈ (Fi i).target ∧ P i (Fb z) ∈ Fb.target ∧
        (Fi i).symm (P i (Fb z)) = piL i ((Fi i).symm (Fb z)) ∧
        proj i z = (T i).symm (piL i (T i z)) ∧ Fb (proj i z) = P i (Fb z) ∧
        ContMDiffAt I I ∞ (P i) (Fb z)) ∧
      ContDiffAt ℝ 1 σb z ∧ ContDiffAt ℝ 1 σ₀ z ∧
      ‖σb z - σ₀ z‖ ≤ (6 * η / (1 - η)) * s ∧
      ‖fderiv ℝ σb z - fderiv ℝ σ₀ z‖ ≤
        2 * η / (1 - η) + B * (6 * η / (1 - η)) := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hmax : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hKρ : K * ρ ≤ 1 / 16 := by
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hmax)).mp hρK
    have hc := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  dsimp only
  intro b hb xi hxi Fb Fi hbsrc hbtgt hFb hFi
  let a : κ → E := fun i => Fb.symm (xi i)
  let T := fun i => Fb.trans (Fi i).symm
  have hpair (i : κ) (hi : i ∈ J) :=
    exists_retained_uniform_normal_conjugated_affineProjection_bounds
      g p hK hι hinj hsec b hb (xi i) (hxi i hi) Fb (Fi i)
      hbsrc hbtgt hFb (hFi i hi).1 (hFi i hi).2.1 (hFi i hi).2.2
  let A : κ → E ≃ₗᵢ[ℝ] E := fun i =>
    if hi : i ∈ J then Classical.choose (hpair i hi) else LinearIsometryEquiv.refl ℝ E
  have hchosen (i : κ) (hi : i ∈ J) : A i = Classical.choose (hpair i hi) := by
    simp only [A, dite_eq_left hi]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i hi
    simp only [A, dite_eq_right hi]
  · intro i hi
    have h := Classical.choose_spec (hpair i hi)
    rw [← hchosen i hi] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro s hs hsρ L hL φ B
    let η : ℝ := 5184 * K ^ 2 * s ^ 2
    let piL : κ → E → E := fun i w => (orthogonalProjection (L i) w : E)
    let P : κ → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
    let ψ : κ → E → ℝ := fun i w => φ i (Fb w)
    let proj : κ → E → E := fun i w => Fb.symm (P i (Fb w))
    let ell : κ → E → E := fun i w => a i + (A i).symm (piL i (A i (w - a i)))
    let D : κ → E →L[ℝ] E := fun i =>
      (A i).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((L i).direction.starProjection.comp (A i).toContinuousLinearEquiv.toContinuousLinearMap)
    have hη₀ : 0 ≤ η := by dsimp only [η]; positivity
    have hK9s : K * (9 * s) ≤ 1 / 64 := by
      have hm := mul_le_mul_of_nonneg_left (show 9 * s ≤ ρ / 4 by linarith) hK
      nlinarith
    have hη : η ≤ 1 / 64 := by
      have hb := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 9 * s))
        (by norm_num : (0 : ℝ) ≤ 1 / 64)).mpr hK9s
      have heq : η = 64 * (K * (9 * s)) ^ 2 := by dsimp only [η]; ring
      rw [heq]
      nlinarith
    have hpos : 0 < 1 - η := by linarith
    intro z hz hclose hoff hφ hweight hsum hcut
    have hzFb : z ∈ Fb.source := by
      rw [hbsrc]
      exact (closedBall_subset_ball (by linarith : s < 2 * ρ)) hz
    have hchart : ContMDiffAt 𝓘(ℝ, E) I 1 Fb z :=
      (Fb.contMDiffOn.contMDiffAt (Fb.open_source.mem_nhds hzFb)).of_le (by norm_num)
    have hactive (i : κ) (hi : z ∈ tsupport (ψ i)) : Fb z ∈ tsupport (φ i) := by
      by_contra hn
      have hzero := hchart.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hn)
      change ∀ᶠ w in nhds z, ψ i w = 0 at hzero
      exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hi
    have hlocal (i : κ) (hi : i ∈ J) (hqi : Fb z ∈ tsupport (φ i)) :
        z ∈ (T i).source ∧ piL i (T i z) ∈ (T i).target ∧
        proj i z ∈ ball (a i) (8 * s) ∧
        T i (proj i z) = piL i (T i z) ∧ ContDiffAt ℝ 1 (proj i) z ∧
        ‖proj i z - ell i z‖ ≤ (6 * η / (1 - η)) * s ∧
        ‖fderiv ℝ (proj i) z - D i‖ ≤ 2 * η / (1 - η) := by
      have h := Classical.choose_spec (hpair i hi)
      rw [← hchosen i hi] at h
      have hreal : (riemannianEDistOf g b (xi i)).toReal ≤ s := by
        have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hclose i hi hqi)
        simpa only [ENNReal.toReal_ofReal hs.le] using ht
      obtain ⟨_, _, _, _, hprojection⟩ := h.2.2.2.2 s hs hsρ hreal
      obtain ⟨ht, hd, he, hi', hc, _, hv, hD⟩ := hprojection (L i) (hoff i hi hqi) z hz
      exact ⟨ht, hd, he, hi', hc, hv, hD⟩
    have hell_eq (i : κ) : ell i = fun w => D i w +
        (a i + (A i).symm (orthogonalProjection (L i) (0 : E) : E) - D i (a i)) := by
      funext w
      change a i + (A i).symm (piL i (A i (w - a i))) = _
      rw [show piL i (A i (w - a i)) =
        (L i).direction.starProjection (A i (w - a i)) +
          (orthogonalProjection (L i) (0 : E) : E) from
            (L i).orthogonalProjection_eq_starProjection_add _]
      change a i + (A i).symm ((L i).direction.starProjection (A i (w - a i)) +
        (orthogonalProjection (L i) (0 : E) : E)) =
        (A i).symm ((L i).direction.starProjection (A i w)) +
          (a i + (A i).symm (orthogonalProjection (L i) (0 : E) : E) -
            (A i).symm ((L i).direction.starProjection (A i (a i))))
      simp only [map_add, map_sub]
      abel
    have hellc (i : κ) : ContDiffAt ℝ 1 (ell i) z := by
      rw [hell_eq]
      exact ((D i).contDiff.add contDiff_const).contDiffAt
    have hellD (i : κ) : fderiv ℝ (ell i) z = D i := by
      rw [hell_eq, fderiv_add_const, (D i).fderiv]
    have hψ (i : κ) (hi : i ∈ J) : ContDiffAt ℝ 1 (ψ i) z := by
      have hφphysical : ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb z) := by
        by_cases hx : Fb z ∈ tsupport (φ i)
        · exact hφ i hi hx
        · have hzero : ContMDiffAt I 𝓘(ℝ, ℝ) 1 (fun _ : M => (0 : ℝ)) (Fb z) :=
            contMDiffAt_const
          exact hzero.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
      exact (hφphysical.comp z hchart).contDiffAt
    have hcutDiv : ∑ i ∈ J, ‖fderiv ℝ (ψ i) z‖ ≤ B / s :=
      (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hcut)
    obtain ⟨hσb, hσ₀, hv, hd⟩ := weighted_map_perturbation_bounds J ψ proj ell z hs
      (a := 6 * η / (1 - η)) (b := 2 * η / (1 - η))
      (div_nonneg (by positivity) hpos.le) (div_nonneg (by positivity) hpos.le)
      hψ hweight hsum hcutDiv
      (fun i hi hx => (hlocal i hi (hactive i hx)).2.2.2.2.1)
      (fun i _hi _hx => hellc i)
      (fun i hi hx => (hlocal i hi (hactive i hx)).2.2.2.2.2.1)
      (fun i hi hx => by
        rw [hellD]
        exact (hlocal i hi (hactive i hx)).2.2.2.2.2.2)
    refine ⟨hη₀, hη, hzFb, ?_, hσb, hσ₀, hv, hd⟩
    intro i hi hqi
    have h := hlocal i hi hqi
    have hqFi : Fb z ∈ (Fi i).target := h.1.2
    have hdom : piL i ((Fi i).symm (Fb z)) ∈ (Fi i).source ∧ P i (Fb z) ∈ Fb.target :=
      h.2.1
    have hpiL : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (piL i) :=
      ((L i).subtypeA.comp (orthogonalProjection (L i))).contDiff.contMDiff
    have hPinv : ContMDiffAt I 𝓘(ℝ, E) ∞ (Fi i).symm (Fb z) :=
      (Fi i).symm.contMDiffOn.contMDiffAt ((Fi i).open_target.mem_nhds hqFi)
    have hPforward : ContMDiffAt 𝓘(ℝ, E) I ∞ (Fi i)
        (piL i ((Fi i).symm (Fb z))) :=
      (Fi i).contMDiffOn.contMDiffAt ((Fi i).open_source.mem_nhds hdom.1)
    have hPsmooth : ContMDiffAt I I ∞ (P i) (Fb z) :=
      hPforward.comp (Fb z) (hpiL.contMDiffAt.comp (Fb z) hPinv)
    exact ⟨hqFi, (Fi i).map_target hqFi, hdom.1, (Fi i).map_source hdom.1,
      hdom.2, (Fi i).left_inv hdom.1, rfl, Fb.right_inv hdom.2, hPsmooth⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end

noncomputable section

open Bundle Manifold Set DifferentialGeometry Metric EuclideanGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential Variation VolumeComparison CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature

private theorem retained_affine_combined_errors_le
    {κ s M₀ ηp : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hM : 0 ≤ M₀)
    (hηp₀ : 0 ≤ ηp) (hηp : ηp ≤ 1 / 64) (hηeq : ηp = 5184 * κ) :
    (200000 * κ * s + (6 * ηp / (1 - ηp)) * s ≤ 300000 * κ * s) ∧
      (200000 * (1 + M₀) * κ +
        (2 * ηp / (1 - ηp) + M₀ * (6 * ηp / (1 - ηp))) ≤
          300000 * (1 + M₀) * κ) := by
  have hden : 0 < 1 - ηp := by linarith
  have hp := mul_nonneg hηp₀ (show 0 ≤ 1 - 2 * ηp by linarith)
  have h6 : 6 * ηp / (1 - ηp) ≤ 12 * ηp := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have h2 : 2 * ηp / (1 - ηp) ≤ 4 * ηp := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  constructor
  · calc
      200000 * κ * s + (6 * ηp / (1 - ηp)) * s
          ≤ 200000 * κ * s + (12 * ηp) * s :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right h6 hs)
      _ ≤ 300000 * κ * s := by
        rw [hηeq]
        nlinarith [mul_nonneg hκ hs]
  · calc
      200000 * (1 + M₀) * κ +
          (2 * ηp / (1 - ηp) + M₀ * (6 * ηp / (1 - ηp)))
          ≤ 200000 * (1 + M₀) * κ + (4 * ηp + M₀ * (12 * ηp)) :=
        add_le_add le_rfl (add_le_add h2 (mul_le_mul_of_nonneg_left h6 hM))
      _ ≤ 300000 * (1 + M₀) * κ := by
        rw [hηeq]
        nlinarith [mul_nonneg hM hκ]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- One retained transport family compares the actual full intrinsic average
to its literal affine weighted update at every admissible queried point.
The family and its actual radial realization precede scales, planes, weights,
and evaluation points. Coarse chart geometry is required for the supplied
finite family. Fine center/offset geometry and weight regularity are required
only on physical closed active supports; the full finite sums are unchanged.
Physical C¹ regularity of Q is retained also at closed-ball boundary points. -/
theorem exists_retained_intrinsic_average_affine_comparison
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
          let proj : α → E → E := fun i w => Fb.symm (P i (Fb w))
          let ell : α → E → E :=
            fun i w => a i + (A i).symm (piL i (A i (w - a i)))
          let σb : E → E := fun w => w + ∑ i ∈ J, φ i (Fb w) • (proj i w - w)
          let σ₀ : E → E := fun w => w + ∑ i ∈ J, φ i (Fb w) • (ell i w - w)
          ∀ z ∈ closedBall (0 : E) s,
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            riemannianEDistOf g b (xi i) ≤ ENNReal.ofReal s) →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            ‖(orthogonalProjection (planes i) (0 : E) : E)‖ ≤ s) →
          (∀ i ∈ J, Fb z ∈ tsupport (φ i) →
            ContMDiffAt I 𝓘(ℝ, ℝ) 1 (φ i) (Fb z)) →
          (∀ i ∈ J, 0 ≤ φ i (Fb z)) →
          (∑ i ∈ J, φ i (Fb z) ≤ 1) →
          s * (∑ i ∈ J, ‖fderiv ℝ (fun w => φ i (Fb w)) z‖) ≤ M₀ →
            let q := Fb z
            q ∈ riemannianBallOf g p 1 ∧ z ∈ Fb.source ∧
              (∀ i ∈ J, q ∈ tsupport (φ i) →
                q ∈ (Fi i).target ∧ (Fi i).symm q ∈ (Fi i).source ∧
                piL i ((Fi i).symm q) ∈ (Fi i).source ∧
                P i q ∈ (Fi i).target ∧ P i q ∈ Fb.target ∧
                (Fi i).symm (P i q) = piL i ((Fi i).symm q) ∧
                proj i z = (T i).symm (piL i (T i z)) ∧ Fb (proj i z) = P i q ∧
                ContMDiffAt I I ∞ (P i) q) ∧
              Q q ∈ Fb.target ∧ Q q ∈ riemannianBallOf g q (2 * ρ) ∧
              riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal (10 * s) ∧
              ContMDiffAt I I 1 Q q ∧ ContDiffAt ℝ 1 Sb z ∧
              ContDiffAt ℝ 1 σb z ∧ ContDiffAt ℝ 1 σ₀ z ∧
              ‖Sb z - σ₀ z‖ ≤ 300000 * K ^ 2 * s ^ 3 ∧
              ‖fderiv ℝ Sb z - fderiv ℝ σ₀ z‖ ≤
                300000 * (1 + M₀) * K ^ 2 * s ^ 2 := by
  classical
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  dsimp only
  intro Φ L hsource htarget hforward htotal b hb xi hnear Fb Fi hbsrc hbtgt hFb hFi
  let a : α → E := fun i => Fb.symm (xi i)
  let T := fun i => Fb.trans (Fi i).symm
  have hb1 : b ∈ riemannianBallOf g p 1 :=
    hb.trans_le (ENNReal.ofReal_le_ofReal (by norm_num : (3 / 4 : ℝ) ≤ 1))
  obtain ⟨A, hAoutside, hprovenance, hweighted⟩ :=
    exists_retained_normal_weighted_affine_comparison
      J g p hK hι hinj hsec b hb1 xi hnear Fb Fi hbsrc hbtgt hFb hFi
  refine ⟨A, hAoutside, hprovenance, ?_⟩
  intro s hs hsρ planes hplanes φ M₀
  let piL : α → E → E := fun i w => (orthogonalProjection (planes i) w : E)
  let P : α → M → M := fun i x => Fi i (piL i ((Fi i).symm x))
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ J, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let Sb : E → E := fun w => Fb.symm (Q (Fb w))
  let proj : α → E → E := fun i w => Fb.symm (P i (Fb w))
  let ell : α → E → E := fun i w => a i + (A i).symm (piL i (A i (w - a i)))
  let σb : E → E := fun w => w + ∑ i ∈ J, φ i (Fb w) • (proj i w - w)
  let σ₀ : E → E := fun w => w + ∑ i ∈ J, φ i (Fb w) • (ell i w - w)
  let ηp := 5184 * K ^ 2 * s ^ 2
  let κ := K ^ 2 * s ^ 2
  have hκ : 0 ≤ κ := mul_nonneg (sq_nonneg K) (sq_nonneg s)
  have hηeq : ηp = 5184 * κ := by dsimp only [ηp, κ]; ring
  intro z hz hclose hoff hφ ha hsum hcutoff
  have hM : 0 ≤ M₀ :=
    (mul_nonneg hs.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans hcutoff
  obtain ⟨hq1, hzFb, _hphysicalActive, hQb, hQball, hQdist, hQC1, hSb, hvalue, hderiv⟩ :=
    finite_log_average_normal_patch_bounds_at_of_tsupport
      g p hK hι hinj hsec Φ L hsource htarget hforward htotal
      b hb s hs hsρ Fb hbsrc hbtgt hFb J φ xi Fi planes M₀ z hz
      hclose (fun i hi _ => hFi i hi) hoff hφ (fun i hi _ => ha i hi) hsum hcutoff
  obtain ⟨hηp₀, hηp, _, hphysical, hσb, hσ₀, hweightValue, hweightDeriv⟩ :=
    hweighted s hs (by linarith : 36 * s ≤ ρ) planes φ M₀ z hz
      hclose hoff hφ ha hsum hcutoff
  change 0 ≤ ηp at hηp₀
  change ηp ≤ 1 / 64 at hηp
  change ContDiffAt ℝ 1 σb z at hσb
  change ContDiffAt ℝ 1 σ₀ z at hσ₀
  change ‖Sb z - σb z‖ ≤ 200000 * K ^ 2 * s ^ 3 at hvalue
  change ‖fderiv ℝ Sb z - fderiv ℝ σb z‖ ≤
    200000 * (1 + M₀) * K ^ 2 * s ^ 2 at hderiv
  change ‖σb z - σ₀ z‖ ≤ (6 * ηp / (1 - ηp)) * s at hweightValue
  change ‖fderiv ℝ σb z - fderiv ℝ σ₀ z‖ ≤
    2 * ηp / (1 - ηp) + M₀ * (6 * ηp / (1 - ηp)) at hweightDeriv
  obtain ⟨hscalarValue, hscalarDeriv⟩ :=
    retained_affine_combined_errors_le hκ hs.le hM hηp₀ hηp hηeq
  have hbaseValue : 200000 * K ^ 2 * s ^ 3 = 200000 * κ * s := by
    dsimp only [κ]
    ring
  have hbaseDeriv :
      200000 * (1 + M₀) * K ^ 2 * s ^ 2 = 200000 * (1 + M₀) * κ := by
    dsimp only [κ]
    ring
  rw [hbaseValue] at hvalue
  rw [hbaseDeriv] at hderiv
  refine ⟨hq1, hzFb, hphysical, hQb, hQball, hQdist, hQC1, hSb, hσb, hσ₀, ?_, ?_⟩
  · calc
      ‖Sb z - σ₀ z‖ ≤ ‖Sb z - σb z‖ + ‖σb z - σ₀ z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 200000 * κ * s + (6 * ηp / (1 - ηp)) * s :=
        add_le_add hvalue hweightValue
      _ ≤ 300000 * κ * s := hscalarValue
      _ = 300000 * K ^ 2 * s ^ 3 := by dsimp only [κ]; ring
  · calc
      ‖fderiv ℝ Sb z - fderiv ℝ σ₀ z‖
          ≤ ‖fderiv ℝ Sb z - fderiv ℝ σb z‖ +
              ‖fderiv ℝ σb z - fderiv ℝ σ₀ z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 200000 * (1 + M₀) * κ +
          (2 * ηp / (1 - ηp) + M₀ * (6 * ηp / (1 - ηp))) :=
        add_le_add hderiv hweightDeriv
      _ ≤ 300000 * (1 + M₀) * κ := hscalarDeriv
      _ = 300000 * (1 + M₀) * K ^ 2 * s ^ 2 := by dsimp only [κ]; ring

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
