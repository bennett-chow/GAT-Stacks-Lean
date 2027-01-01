/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CompactRepresentative

/-! # Identification of a compactly supported very weak solution

For compact data the smooth Dirichlet inverse furnishes an admissible dual test.
A raw compactly supported field satisfying the transposed equation therefore
agrees with a smooth solution wherever the field already has a local smooth
representative. This argument applies even when the field has no known
Sobolev derivative at the deleted center.
-/

noncomputable section
open Bundle Set Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] [Nonempty M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "D" => dirichletTestFields (univ : Set M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [Nonempty M] in
/-- Compact supports of the data and the raw solution allow an arbitrary
smooth section to be used as an adjoint test. -/
theorem transposition_test_unrestricted (Q : D) (V : (x : M) → TangentSpace I₄ x)
    {K : Set M} (hK : IsCompact K) (hV : ∀ x ∉ K, V x = 0)
    (heq : ∀ W : Vec, HasCompactSupport W →
      (∫ x, Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) ∂μ) =
        ∫ x, Real.exp (f x) * g.inner x (Q.val x) (W x) ∂μ) (W : Vec) :
    (∫ x, Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) ∂μ) =
      ∫ x, Real.exp (f x) * g.inner x (Q.val x) (W x) ∂μ := by
  let T := K ∪ tsupport Q.val
  have hT := hK.union (dirichletTestFields_hasCompactSupport Q)
  obtain ⟨P, hP, hPW⟩ := W.exists_compactly_supported_eq_nhdsSet hT
  refine (integral_congr_ae (.of_forall fun x => ?_)).trans
    ((heq P hP).trans (integral_congr_ae (.of_forall fun x => ?_)))
  · by_cases hx : x ∈ K
    · have he := (nhds_le_nhdsSet (show x ∈ T from Or.inl hx)) hPW
      rw [← weightedVectorLaplacian_congr_locally (-f) P W he]
    · simp [hV x hx]
  · change Real.exp (f x) * g.inner x (Q.val x) (P x) = _
    by_cases hx : x ∈ tsupport Q.val
    · have he : ∀ᶠ y in 𝓝 x, P y = W y :=
        (nhds_le_nhdsSet (show x ∈ T from Or.inr hx)) hPW
      rw [he.self_of_nhds]
    · change Real.exp (f x) * g.inner x (Q.val x) (P x) =
        Real.exp (f x) * g.inner x (Q.val x) (W x)
      have he0 : Q.val x = (0 : TangentSpace I₄ x) := image_eq_zero_of_notMem_tsupport hx
      have hv (a : TangentSpace I₄ x) : g.inner x (Q.val x) a = 0 :=
        (g.symm x _ _).trans ((congrArg (g.inner x a) he0).trans (map_zero _))
      exact congrArg (Real.exp (f x) * ·) ((hv (P x)).trans (hv (W x)).symm)

/-- A smooth Dirichlet solution coincides with the raw distributional solution
at every point where the latter has a smooth representative in a neighborhood. -/
theorem PositiveSolitonChart.smooth_from_compact_transposition (h : PositiveSolitonChart g f)
    (Q : D) (V : (x : M) → TangentSpace I₄ x) {K : Set M} (hK : IsCompact K)
    (hV : ∀ x ∉ K, V x = 0)
    (heq : ∀ W : Vec, HasCompactSupport W →
      (∫ x, Real.exp (f x) * g.inner x (V x) (weightedVectorLaplacian g (-f) W x) ∂μ) =
        ∫ x, Real.exp (f x) * g.inner x (Q.val x) (W x) ∂μ) :
    ∃ Z : Vec, (∀ x, weightedVectorLaplacian g (-f) Z x = Q.val x) ∧
      ∀ (x : M) (U : Vec), (∀ᶠ y in 𝓝 x, V y = U y) → V x = Z x := by
  obtain ⟨S, hS, hsym⟩ := h.exists_smooth_dirichlet_inverse
  have htest (P : D) : (∫ x, Real.exp (f x) * g.inner x (V x) (P.val x) ∂μ) =
      ∫ x, Real.exp (f x) * g.inner x (S Q x) (P.val x) ∂μ := by
    have H := transposition_test_unrestricted Q V hK hV heq (S P)
    simp_rw [hS P] at H
    exact H.trans ((integral_congr_ae (.of_forall fun x => congrArg (Real.exp (f x) * ·)
      (g.symm x (Q.val x) ((S P) x)))).trans (hsym P Q))
  refine ⟨S Q, hS Q, fun x U hU => ?_⟩
  let Z := S Q
  let T := U - Z
  obtain ⟨b, hb⟩ := (SmoothBumpFunction.nhds_basis_support (I := I₄) (c := x) hU).ex_mem
  let P : D := ⟨smoothSmul b b.contMDiff T, tsupport b, b.hasCompactSupport, subset_univ _,
    fun y hy => by change b y • T y = 0; rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]⟩
  have hPI (Y : Vec) := weighted_pairing_integrable g f Y P.val
    (dirichletTestFields_hasCompactSupport P)
  have hUP : (∫ y, Real.exp (f y) * g.inner y (U y) (P.val y) ∂μ) =
      ∫ y, Real.exp (f y) * g.inner y (Z y) (P.val y) ∂μ := by
    apply Eq.trans _ (htest P)
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change Real.exp (f y) * g.inner y (U y) (P.val y) = Real.exp (f y) * g.inner y (V y) (P.val y)
    by_cases hy : y ∈ tsupport b
    · rw [show V y = U y from hb hy]
    · change Real.exp (f y) * g.inner y (U y) (b y • T y) =
        Real.exp (f y) * g.inner y (V y) (b y • T y)
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, map_zero, map_zero]
  let E := fun y => Real.exp (f y) * g.inner y (T y) (P.val y)
  have hz : ∫ y, E y ∂μ = 0 := by
    rw [← sub_eq_zero, ← integral_sub (hPI U) (hPI Z)] at hUP
    convert hUP using 1
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    change Real.exp (f y) * g.inner y (U y - Z y) (P.val y) = _
    simp only [map_sub, sub_apply, mul_sub]
  have hnn (y) : 0 ≤ E y := by
    change 0 ≤ Real.exp (f y) * g.inner y (T y) (b y • T y)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg b.nonneg (metric_inner_self_nonneg g y _))
  let _ : (μ).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hzero := (μ).eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hnn (hPI T)).mp hz)
    ((Real.continuous_exp.comp f.contMDiff.continuous).mul
      (vectorPairing g T P.val).contMDiff.continuous)
    continuous_const
  have hh := congrFun hzero x
  change Real.exp (f x) * g.inner x (T x) (b x • T x) = 0 at hh
  rw [b.eq_one, one_smul] at hh
  have he : T x = 0 := by
    by_contra hn
    exact (mul_pos (Real.exp_pos _) (g.pos x _ hn)).ne' hh
  exact hU.self_of_nhds.trans (sub_eq_zero.mp he)

end BryantBlueprint
