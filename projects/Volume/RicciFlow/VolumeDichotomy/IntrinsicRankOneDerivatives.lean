/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.RankOneLimitConclusion
import RicciFlow.VolumeDichotomy.SectionalClusterGeometry
import RicciFlow.VolumeDichotomy.LocalSignCanonical
import Mathlib.Topology.Order.LiminfLimsup

/-! Proposition 2.2 from actual intrinsic curvature norms. No round-flat
chart is assumed. The top projector is the actual spectral projector;
`topLineProjection_conjugate` gives its covariance under arbitrary orthogonal
changes of coordinates, including either orientation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem intrinsic_unscale_projection_evaluation (g : SmoothRiemannianMetric I M)
    (q : ℝ) (hq : 0 < q) (Y : Fin 3 → SmoothTangentField (I := I) (M := M))
    (y : M) (u w : TangentSpace I y) :
    q⁻¹ * (∑ i, ∑ j, topLineProjection (horizontalHodgeSectionalMatrix (scaleMetric q hq g) Y y)
      i j * ((scaleMetric q hq g).inner y (Y i y) u * (scaleMetric q hq g).inner y (Y j y) w)) =
    ∑ i, ∑ j, topLineProjection (horizontalHodgeSectionalMatrix g
      (fun k => Real.sqrt q • Y k) y) i j *
      (g.inner y (Real.sqrt q • Y i y) u * g.inner y (Real.sqrt q • Y j y) w) := by
  rw [horizontalHodgeSectionalMatrix_unscale_frame g q hq, topLineProjection_pos_smul _ hq]
  simp only [scaleMetric_inner, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  field_simp
  ring_nf
  rw [Real.sq_sqrt hq.le]
  ring

omit [BoundarylessManifold I M] in
/-- Actual intrinsic curvature bounds and positive-order norm decay give both
manuscript conclusions, on the original metric and its actual centers. -/
theorem rankOne_limits_of_intrinsic_curvature_jets
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (x : ℕ → M)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
    (hdim : Module.finrank ℝ E = 4)
    (hratio : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    let Q := fun n => metricScalarAt g (x n)
    let G := fun n => scaleMetric (Q n) (hm.trans_le (hfloor n)) g
    ∀ (b : ∀ n, Module.Basis (Fin 4) ℝ (TangentSpace I (x n)))
      (_ : ∀ n i j, (G n).inner (x n) (b n i) (b n j) = if i = j then 1 else 0)
      (_ : ∀ᶠ n in atTop, b n 0 = potentialUnitNormal (G n) f (x n))
      {A₀ : Matrix (Fin 3) (Fin 3) ℝ} (_ : A₀.PosSemidef) (_ : A₀.rank = 1)
      (_ : Tendsto (fun n => pointwiseHorizontalHodgeMatrix (G n) (x n)
        (fun i => b n i.succ)) atTop (𝓝 A₀))
      {B : ℝ} (_ : ∀ n, curvDerivNorm 0 (G n) (x n) ≤ B)
      (_ : ∀ j : ℕ, Tendsto (fun n => curvDerivNorm (j+1) (G n) (x n)) atTop (𝓝 0)),
    (∀ j : ℕ, 1 ≤ j → Tendsto (fun n => (Q n)^(-(1 : ℝ)-(j : ℝ)/2) *
      curvDerivNorm j g (x n)) atTop (𝓝 0)) ∧
      ∃ P : ℕ → Tensor0SField (I := I) (M := M) ∞ 2,
        (∀ᶠ n in atTop, IsReferenceTopProjectionGerm g f (Q n)
          (hm.trans_le (hfloor n)) (x n) (P n)) ∧
        Tendsto (fun n => Real.sqrt (normSq0S g (x n) 3 (metricNabla0S g (P n) (x n))) /
          Real.sqrt (Q n)) atTop (𝓝 0) := by
  intro Q G b hb hv A₀ hA hr hlim B hB hjet
  constructor
  · intro j hj
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
    rw [show j = k+1 by omega]
    apply (hjet k).congr'
    exact Eventually.of_forall fun n => curvatureDerivativeNorm_scale_rpow _ _ _ _ _
  have hreg : ∀ᶠ n in atTop, 0 < normGradSqFun (G n) f (x n) := by
    filter_upwards [hv] with n hn₀
    by_contra! h
    have hz := le_antisymm h (normGradSqFun_nonneg (G n) f (x n))
    have hunit := hb n 0 0
    rw [hn₀, potentialUnitNormal, hz] at hunit
    simp at hunit
  obtain ⟨v, Y, hON, hframe, hsync, hnormal, hhodge⟩ :=
    exists_eventually_potential_frame_sequence G (fun _ => f) x hreg b hb hv
  let A n := horizontalHodgeSectionalMatrix (G n) (Y n)
  have hC (n) : ContMDiff I 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞ (A n) :=
    horizontalHodgeSectionalMatrix_contMDiffAt _ _
  have hcenter : Tendsto (fun n => A n (x n)) atTop (𝓝 A₀) :=
    hlim.congr' (Eventually.of_forall fun n => (hhodge n).symm)
  have hdom := posSemidef_rankOne_mem_simpleTopProjectionDomain hA hr
  let T n := loweredTopLineGerm (G n) (Y n) (A n) (hC n) hdom
  let P n := (Q n)⁻¹ • T n
  refine ⟨P, ?_, ?_⟩
  · have heq := loweredTopLineGerm_eventually_actual G Y A hC x hdom hcenter
    have hnhood := isOpen_interior.mem_nhds hdom
    filter_upwards [heq, hcenter.eventually hnhood, hnormal] with n hrep hat hactual
    refine ⟨v n, Y n, ?_⟩
    have hnear := (hC n).continuous.continuousAt.eventually (isOpen_interior.mem_nhds hat)
    filter_upwards [hrep, hnear, hactual, hON n]
      with y hy hsimple hvy hONy
    obtain ⟨l, w, hw⟩ := (interior_subset hsimple).2
    have hq := hm.trans_le (hfloor n)
    refine ⟨hvy, hONy, ?_, ?_⟩
    · rw [horizontalHodgeSectionalMatrix_unscale_frame g (Q n) hq]
      exact ⟨_, _, hw.pos_smul hq⟩
    · intro u w
      change (Q n)⁻¹ * (T n y ![u,w]) = _
      rw [show T n y ![u,w] = _ from hy u w]
      exact intrinsic_unscale_projection_evaluation g (Q n) hq (Y n) y u w
  · have hrad := potentialNormal_jet_in_adapted_frame (fun _ => g) x (fun _ => f) hm hfloor hdim
      (fun n => hn.2.2 (x n)) (fun n => hn.2.1 (x n)) hratio v Y
      (fun n => (hON n).self_of_nhds) hnormal hB
    have h := loweredTopLineGerm_nabla_norm_tendsto_zero G v Y x
      hON b (fun n i => (hframe n i).symm)
      (fun n d => hsync n (normalHorizontalFrame (v n) (Y n) d (x n))) hrad hB
      (hjet 0) hdom hcenter
    apply h.congr'
    filter_upwards with n
    have hq : 0 < Q n := hm.trans_le (hfloor n)
    have he : Q n • P n = T n := by
      change Q n • ((Q n)⁻¹ • T n) = T n
      rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
    have hs := loweredProjection_nabla_norm_scale g (Q n) (hm.trans_le (hfloor n)) (P n) (x n)
    rw [he] at hs
    exact hs

/-- Both intrinsic conclusions for the prescribed scalar-normalized frames.
The projector is a genuine smooth covariant tensor on the original metric. -/
def IntrinsicRankOneDerivativeDecay
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (p : ℕ → ScalarSectionalFrame g f) : Prop :=
  (∀ j : ℕ, 1 ≤ j → Tendsto (fun n =>
    (metricScalarAt g (p n).center) ^ (-(1 : ℝ) - (j : ℝ) / 2) *
      curvDerivNorm j g (p n).center) atTop (𝓝 0)) ∧
  ∃ P : ℕ → Tensor0SField (I := I) (M := M) ∞ 2,
    (∀ᶠ n in atTop, IsReferenceTopProjectionGerm g f (metricScalarAt g (p n).center)
      (p n).scalar_pos (p n).center (P n)) ∧
    Tendsto (fun n => Real.sqrt (normSq0S g (p n).center 3
      (metricNabla0S g (P n) (p n).center)) / Real.sqrt (metricScalarAt g (p n).center))
      atTop (𝓝 0)

omit [BoundarylessManifold I M] in
/-- The actual frame sequence supplies every orthonormality and normal
hypothesis; only intrinsic curvature norm bounds and decay are needed. -/
theorem scalarSectionalFrames_intrinsic_rankOne_derivative_decay
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → ScalarSectionalFrame g f)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (p n).center)
    (hdim : Module.finrank ℝ E = 4)
    (hratio : Tendsto (fun n => metricScalarAt g (p n).center / f (p n).center) atTop (𝓝 0))
    {A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hA : A₀.PosSemidef) (hr : A₀.rank = 1)
    (hlim : Tendsto (fun n => (p n).matrix) atTop (𝓝 A₀))
    {B : ℝ} (hB : ∀ n, curvDerivNorm 0
      (scaleMetric _ (p n).scalar_pos g) (p n).center ≤ B)
    (hjet : ∀ j : ℕ, 1 ≤ j → Tendsto (fun n => curvDerivNorm j
      (scaleMetric _ (p n).scalar_pos g) (p n).center) atTop (𝓝 0)) :
    IntrinsicRankOneDerivativeDecay p := by
  exact rankOne_limits_of_intrinsic_curvature_jets g f hn (fun n => (p n).center)
    hm hfloor hdim hratio (fun n => (p n).basis) (fun n => (p n).orthonormal)
    (Eventually.of_forall fun n => (p n).normal) hA hr hlim hB
    (fun j => hjet (j+1) (by omega))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

omit [BoundarylessManifold I M] in
/-- A captured center with convergence of all actual curvature norms and
vanishing positive-order curvature tensors gives the intrinsic conclusion.
No common convergence chart or locally symmetric neighborhood is assumed. -/
theorem scalarSectionalFrames_rankOne_derivative_decay_of_center_norms
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → ScalarSectionalFrame g f)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (p n).center)
    (hdim : Module.finrank ℝ E = 4)
    (hratio : Tendsto (fun n => metricScalarAt g (p n).center / f (p n).center) atTop (𝓝 0))
    {A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hA : A₀.PosSemidef) (hr : A₀.rank = 1)
    (hlim : Tendsto (fun n => (p n).matrix) atTop (𝓝 A₀))
    (g₀ : SmoothRiemannianMetric J N) (z₀ : N)
    (hcenter : ∀ j : ℕ, Tendsto (fun n => curvDerivNorm j
      (scaleMetric _ (p n).scalar_pos g) (p n).center) atTop
        (𝓝 (curvDerivNorm j g₀ z₀)))
    (hzero : ∀ j : ℕ, curvCovDeriv g₀ (j+1) z₀ = 0) :
    IntrinsicRankOneDerivativeDecay p := by
  obtain ⟨B,hB⟩ := (hcenter 0).bddAbove_range
  apply scalarSectionalFrames_intrinsic_rankOne_derivative_decay g f hn p hm hfloor hdim
    hratio hA hr hlim (fun n => hB ⟨n,rfl⟩)
  intro j hj
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  have he : j = k+1 := by omega
  have hz : curvDerivNorm (k+1) g₀ z₀ = 0 := by
    unfold curvDerivNorm curvDerivNormSq
    rw [hzero k]
    have hn := (normSq0S_eq_zero_iff g₀ z₀ ((k+1)+4) 0).2 rfl
    rw [hn,Real.sqrt_zero]
  simpa only [he,hz] using hcenter (k+1)

section CanonicalCenter
open DifferentialGeometry.PDE.RicciFlow.Soliton
variable [T2Space (TangentBundle I M)] [ConnectedSpace M]

omit [BoundarylessManifold I M] in
/-- The literal captured canonical time-zero norms along a strictly increasing
subsequence suffice. Both scalar/matrix limits and the scalar floor are
transported from the original frame sequence, without changing its centers. -/
theorem scalarSectionalFrames_rankOne_derivative_decay_of_canonical_center_norms
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → ScalarSectionalFrame g f)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (p n).center)
    (hdim : Module.finrank ℝ E = 4)
    (hratio : Tendsto (fun n => metricScalarAt g (p n).center / f (p n).center) atTop (𝓝 0))
    {A₀ : Matrix (Fin 3) (Fin 3) ℝ} (hA : A₀.PosSemidef) (hr : A₀.rank = 1)
    (hlim : Tendsto (fun n => (p n).matrix) atTop (𝓝 A₀))
    (rn : ℕ → ℕ) (hrn : StrictMono rn)
    (g₀ : SmoothRiemannianMetric J N) (z₀ : N)
    (hcenter : ∀ j : ℕ, Tendsto (fun n => curvDerivNorm j
      (localSignScaledMetric hn (metricScalarAt g (p (rn n)).center)
        (p (rn n)).scalar_pos 0) (p (rn n)).center) atTop
          (𝓝 (curvDerivNorm j g₀ z₀)))
    (hzero : ∀ j : ℕ, curvCovDeriv g₀ (j+1) z₀ = 0) :
    IntrinsicRankOneDerivativeDecay (fun n => p (rn n)) := by
  apply scalarSectionalFrames_rankOne_derivative_decay_of_center_norms g f hn
    (fun n => p (rn n)) hm (fun n => hfloor (rn n)) hdim
    (hratio.comp hrn.tendsto_atTop) hA hr (hlim.comp hrn.tendsto_atTop) g₀ z₀ _ hzero
  intro j
  simpa only [localSignScaledMetric,zero_div,scalarCanonicalMetric,canonicalMetricFamily_zero]
    using hcenter j
end CanonicalCenter

end RicciFlow.VolumeDichotomy
