import RicciFlow.VolumeDichotomy.RankOneLimit
import RicciFlow.VolumeDichotomy.RankOneCoordinates
import RicciFlow.VolumeDichotomy.LocalTopLineGerm
import RicciFlow.VolumeDichotomy.ScalarNormalizedProjection

/-! # The two conclusions of Proposition 2.2 at the original shrinker centers -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

/-- The covariant tensor on the original metric which represents the actual
orthogonal projection near x. The first axis is the potential normal for qg.
The other axes, multiplied by √q, are g-orthonormal. All displayed operator
coefficients and tangent-vector pairings in the last identity are for g. -/
def IsReferenceTopProjectionGerm (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (q : ℝ) (hq : 0 < q) (x : M) (P : Tensor0SField (I := I) (M := M) ∞ 2) : Prop :=
  ∃ (v : SmoothTangentField (I := I) (M := M)) (Y : Fin 3 → SmoothTangentField (I := I) (M := M)),
    ∀ᶠ y in 𝓝 x,
      v y = potentialUnitNormal (scaleMetric q hq g) f y ∧
      HorizontalOrthonormalFrameAt (scaleMetric q hq g) v Y y ∧
      (∃ l w, IsSimpleTopLine
        (horizontalHodgeSectionalMatrix g (fun i => Real.sqrt q • Y i) y) l w) ∧
      ∀ u w : TangentSpace I y, P y ![u,w] =
        ∑ i, ∑ j, topLineProjection (horizontalHodgeSectionalMatrix g
          (fun k => Real.sqrt q • Y k) y) i j *
          (g.inner y (Real.sqrt q • Y i y) u * g.inner y (Real.sqrt q • Y j y) w)

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem unscale_projection_evaluation (g : SmoothRiemannianMetric I M)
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

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by decide)

/-- The rank-one derivative conclusion on the original shrinker. The input
from geometric recovery is smooth pointed convergence of the rescaled metrics
to a round-flat chart. The input about sectional curvature is pointwise: a
nonnegative rank-one limiting matrix in the specified orthonormal bases.
No curvature, normal or projection derivative convergence is assumed. -/
theorem rankOne_limits_of_recovered_roundFlat_chart
    (g : SmoothRiemannianMetric J N) (f : C^∞⟮J, N; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f)
    (φ : ℕ → M → N) (hφ : ∀ n, IsLocalDiffeomorph I J ∞ (φ n)) (z : ℕ → M)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (φ n (z n)))
    (hdim : Module.finrank ℝ F = 4)
    (hratio : Tendsto (fun n => metricScalarAt g (φ n (z n)) / f (φ n (z n))) atTop (𝓝 0)) :
    let x := fun n => φ n (z n)
    let Q := fun n => metricScalarAt g (x n)
    let G := fun n => scaleMetric (Q n) (hm.trans_le (hfloor n)) g
    ∀ (_ : SmoothRoundFlatLimitChart (fun n => localPullMetric (G n) (φ n) (hφ n)) z)
      (b : ∀ n, Module.Basis (Fin 4) ℝ (TangentSpace J (x n)))
      (_ : ∀ n i j, (G n).inner (x n) (b n i) (b n j) = if i = j then 1 else 0)
      (_ : ∀ᶠ n in atTop, b n 0 = potentialUnitNormal (G n) f (x n))
      {A₀ : Matrix (Fin 3) (Fin 3) ℝ} (_ : A₀.PosSemidef) (_ : A₀.rank = 1)
      (_ : Tendsto (fun n => pointwiseHorizontalHodgeMatrix (G n) (x n) (fun i => b n i.succ))
        atTop (𝓝 A₀)),
    (∀ j : ℕ, 1 ≤ j → Tendsto (fun n => (Q n)^(-(1 : ℝ)-(j : ℝ)/2) *
      curvDerivNorm j g (x n)) atTop (𝓝 0)) ∧
      ∃ P : ℕ → Tensor0SField (I := J) (M := N) ∞ 2,
        (∀ᶠ n in atTop, IsReferenceTopProjectionGerm g f (Q n)
          (hm.trans_le (hfloor n)) (x n) (P n)) ∧
        Tendsto (fun n => Real.sqrt (normSq0S g (x n) 3 (metricNabla0S g (P n) (x n))) /
          Real.sqrt (Q n)) atTop (𝓝 0) := by
  intro x Q G chart b hb hv A₀ hA hr hlim
  obtain ⟨⟨B, hB'⟩, hjet'⟩ := chart.curvature_jets
  have hB (n : ℕ) : curvDerivNorm 0 (G n) (x n) ≤ B := by
    simpa only [curvDerivNorm_localPullMetric] using hB' n
  have hjet (j : ℕ) : Tendsto (fun n => curvDerivNorm (j+1) (G n) (x n)) atTop (𝓝 0) := by
    simpa only [curvDerivNorm_localPullMetric] using hjet' j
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
  have hC (n) : ContMDiff J 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞ (A n) :=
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
      exact unscale_projection_evaluation g (Q n) hq (Y n) y u w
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

end RicciFlow.VolumeDichotomy
