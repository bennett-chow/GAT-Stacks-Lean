/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Geometry.Flow.RicciFlow.MovingBall
import RicciFlow.Geometry.Metric.BallCollar

/-!
# Uniform curvature collars from actual curvature radii

ER-REG-curvature-collar, integrated EntropyRevision iteration136,
lem:curvature-collar. Explicit dimensional constant, exact past-time buffer,
zero spatial radius and singleton time slab. No heat-kernel or pseudolocality input.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Tensor0SBundle
open scoped ContDiff ENNReal Manifold Topology BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] {D : RealTimeInterval}

/-- A positive dimensional constant for the uniform curvature collar. -/
def curvatureCollarConstant (n : ℕ) : ℝ := 4 * ((n : ℝ) ^ 2 + 1)

/-- The dimensional collar constant is positive also in dimension zero. -/
theorem curvatureCollarConstant_pos (n : ℕ) : 0 < curvatureCollarConstant n := by
  unfold curvatureCollarConstant
  positivity

/-- A radius lower bound gives the actual curvature estimate at every nearby fixed worldline,
including the prescribed past-time buffer. -/
theorem curvature_bound_near_worldline
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b ρ : ℝ} (hab : a ≤ b) (hρ : 0 < ρ) (q z : M)
    (hslab : Icc (a - ρ ^ 2 / 16) b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hrad : ∀ t ∈ Icc a b, ENNReal.ofReal ρ ≤ curvatureRadius S q t)
    (hz : riemannianEDistOf (S.base.metric b) q z < ENNReal.ofReal
      (ρ / 16 * Real.exp (-curvatureCollarConstant (Module.finrank ℝ E) * (b - a) / ρ ^ 2))) :
    ∀ t ∈ Icc (a - ρ ^ 2 / 16) b,
      Real.sqrt (normSq0S (S.base.metric t) z 4 (S.base.rm04 t z)) ≤ 4 / ρ ^ 2 := by
  let c := curvatureCollarConstant (Module.finrank ℝ E)
  let K := c / ρ ^ 2
  have hc : 0 < c := curvatureCollarConstant_pos _
  have hK : 0 < K := div_pos hc (sq_pos_of_pos hρ)
  have hsub : Icc a b ⊆ Icc (a - ρ ^ 2 / 16) b :=
    Icc_subset_Icc (by nlinarith [sq_nonneg ρ]) le_rfl
  have hcap (s : ℝ) (hs : s ∈ Icc a b) : IsCurvatureRadius S q s (ρ / 2) := by
    apply isCurvatureRadius_of_lt S (half_pos hρ)
    exact ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith)).trans_le (hrad s hs)
  have hinv : (ρ / 2)⁻¹ ^ 2 = 4 / ρ ^ 2 := by field_simp; ring
  have hlocal (s : ℝ) (hs : s ∈ Icc a b) (y : M)
      (hy : riemannianEDistOf (S.base.metric s) q y < ENNReal.ofReal (ρ / 2)) :
      Real.sqrt (normSq0S (S.base.metric s) y 4 (S.base.rm04 s y)) ≤ 4 / ρ ^ 2 := by
    have h := (hcap s hs).2 s (hslab (hsub hs)) (by simp [sq_nonneg]) y hy
    rwa [hinv] at h
  have hRic (s : ℝ) (hs : s ∈ Icc a b) (y : M)
      (hy : riemannianEDistOf (S.base.metric s) q y ≤ ENNReal.ofReal (ρ / 4))
      (v : TangentSpace I y) :
      |ricciTensor (S.base.metric s) y v v| ≤ K * (S.base.metric s).inner y v v := by
    have hy' := hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos hρ)).mpr (by linarith))
    apply (ricci_quadratic_form_le_dim_sq_rm S s y v).trans
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg _ _ _)
    have hb := mul_le_mul_of_nonneg_left (hlocal s hs y hy') (sq_nonneg (Module.finrank ℝ E : ℝ))
    apply hb.trans
    dsimp [K, c, curvatureCollarConstant]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg ρ)
    nlinarith
  have hradsmall : ρ / 16 * Real.exp (-c * (b - a) / ρ ^ 2) ≤
      Real.exp (-(K * (b - a))) * (ρ / 4) := by
    have he : -c * (b - a) / ρ ^ 2 = -(K * (b - a)) := by dsimp [K]; ring
    rw [he]
    nlinarith [Real.exp_pos (-(K * (b - a)))]
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_riemannianPathELength_lt (S.base.metric b) q z _ hz
  have hstay := path_stays_in_moving_ball S hS hK.le (by positivity : 0 < ρ / 4) q
    (hsub.trans hslab) hreg (continuousOn_edist_of_compact_flow S hS (hsub.trans hslab) hreg q)
    hRic γ (.of_contMDiffOn hγ.contMDiffOn) h0
    (hlen.trans_le (ENNReal.ofReal_le_ofReal hradsmall))
  have hzball (s : ℝ) (hs : s ∈ Icc a b) :
      riemannianEDistOf (S.base.metric s) q z < ENNReal.ofReal (ρ / 2) := by
    have h := hstay s hs 1 ⟨zero_le_one, le_rfl⟩
    rw [h1] at h
    exact h.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  intro t ht
  by_cases hat : a ≤ t
  · exact hlocal t ⟨hat, ht.2⟩ z (hzball t ⟨hat, ht.2⟩)
  · have htime : |t - a| ≤ (ρ / 2) ^ 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hat))]
      nlinarith [ht.1, sq_nonneg ρ]
    have h := (hcap a ⟨le_rfl, hab⟩).2 t (hslab ht) htime z (hzball a ⟨le_rfl, hab⟩)
    rwa [hinv] at h

/-- The exact uniform curvature collar from the Bamler blueprint, including A=0 and a=b.
The coefficient is explicitly dimensional and independent of the flow and spatial radius. -/
theorem curvature_bound_on_collar
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b ρ A : ℝ} (hab : a ≤ b) (hρ : 0 < ρ) (hA : 0 ≤ A) (x : M)
    (hslab : Icc (a - ρ ^ 2 / 16) b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hrad : ∀ q, riemannianEDistOf (S.base.metric b) x q ≤ ENNReal.ofReal A →
      ∀ t ∈ Icc a b, ENNReal.ofReal ρ ≤ curvatureRadius S q t) :
    let d := ρ / 16 * Real.exp (-curvatureCollarConstant (Module.finrank ℝ E) * (b - a) / ρ ^ 2)
    0 < d ∧ ∀ z, riemannianEDistOf (S.base.metric b) x z < ENNReal.ofReal (A + d) →
      ∀ t ∈ Icc (a - ρ ^ 2 / 16) b,
        Real.sqrt (normSq0S (S.base.metric t) z 4 (S.base.rm04 t z)) ≤ 4 / ρ ^ 2 := by
  dsimp only
  have hd : 0 < ρ / 16 * Real.exp
      (-curvatureCollarConstant (Module.finrank ℝ E) * (b - a) / ρ ^ 2) := by
    positivity
  refine ⟨hd, ?_⟩
  intro z hz
  obtain ⟨q, hq, hqz⟩ := exists_near_closed_ball_of_mem_enlarged_ball (S.base.metric b) x z hA hd hz
  exact curvature_bound_near_worldline S hS hab hρ q z hslab hreg (hrad q hq) hqz

end DifferentialGeometry.PDE.RicciFlow
