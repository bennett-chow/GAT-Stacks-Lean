/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.VectorOpenL2Support
import RicciFlow.Analysis.Integration.L2.ScalarOpenRestriction
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Canonical vector L2 restriction and the actual physical norm -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Canonical vector restriction is the adjoint of native zero extension;
physical vector length commutes with the actual scalar restriction. -/
def nativeVectorOpenL2RestrictionContract
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U] : Prop :=
  let L := (exists_unique_native_vector_open_extension g U).choose
  let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
  let NU := (VectorPhysicalNorm.exists_unique_physical_vector_norm (g.restrictOpen U)).choose
  let Rₛ := (exists_unique_scalar_open_L2_restriction g U).choose
  ∃! R : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 (g.restrictOpen U),
    R = L.toContinuousLinearMap.adjoint ∧ ‖R‖ ≤ 1 ∧
    (∀ (v : TensorL2 1 0 g) (u : TensorL2 1 0 (g.restrictOpen U)),
      ⟪R v, u⟫_ℝ = ⟪v, L u⟫_ℝ) ∧
    (∀ u : TensorL2 1 0 (g.restrictOpen U), R (L u) = u) ∧
    (∀ v : TensorL2 1 0 g, NU (R v) = Rₛ (N v)) ∧
    (∀ v : TensorL2 1 0 g, N (L (R v)) =ᵐ[riemannianVolumeMeasure I M g]
      (U : Set M).indicator (N v : M → ℝ))

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open private inner_core from RicciFlow.Analysis.Integration.L2.VectorOpenExtension in
omit [I.Boundaryless] in
private lemma multiplier_symmetric (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (hb : ∀ x, |φ x| ≤ 1)
    (u v : TensorL2 1 0 g) :
    ⟪vectorL2Mul g φ φ.contMDiff 1 zero_le_one hb u, v⟫_ℝ =
      ⟪u, vectorL2Mul g φ φ.contMDiff 1 zero_le_one hb v⟫_ℝ := by
  refine (denseRange_compactTangentTensorL2 g).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  refine (denseRange_compactTangentTensorL2 g).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro Y
  rw [vectorL2Mul_core, vectorL2Mul_core, inner_core, inner_core]
  apply integral_congr_ae
  filter_upwards [] with x
  change g.inner x (φ x • X.val x) (Y.val x) = g.inner x (X.val x) (φ x • Y.val x)
  simp only [map_smul, smul_apply, smul_eq_mul]

open private open_cutoffs multiplier_in_range from
  RicciFlow.Analysis.Integration.L2.VectorOpenL2Support in
private lemma orthogonal_vanishes_on_open (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (v : TensorL2 1 0 g)
    (hv : ∀ u : TensorL2 1 0 (g.restrictOpen U),
      ⟪v, (exists_unique_native_vector_open_extension g U).choose u⟫_ℝ = 0) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∈ U → (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose v x = 0 := by
  let L := (exists_unique_native_vector_open_extension g U).choose
  let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose
  have hN := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose_spec.1
  obtain ⟨f, hs, hb, hf⟩ := open_cutoffs (I := I) U
  have ha (n : ℕ) (x : M) : |f n x| ≤ 1 := by
    rw [abs_of_nonneg (hb n x).1]
    exact (hb n x).2
  let P := fun n => vectorL2Mul g (f n) (f n).contMDiff 1 zero_le_one (ha n)
  have hz (n : ℕ) : P n v = 0 := by
    obtain ⟨u, hu⟩ := multiplier_in_range g U L
      (exists_unique_native_vector_open_extension g U).choose_spec.1.1
      (f n) (hs n).2 (ha n) (P n v)
    have he : ⟪P n v, P n v⟫_ℝ = 0 := by
      calc
        ⟪P n v, P n v⟫_ℝ = ⟪v, P n (P n v)⟫_ℝ :=
          multiplier_symmetric g (f n) (ha n) v (P n v)
        _ = ⟪v, L u⟫_ℝ := congrArg (fun z => ⟪v, z⟫_ℝ) hu.symm
        _ = 0 := hv u
    exact inner_self_eq_zero.mp he
  have hNz : N 0 = 0 := norm_eq_zero.mp (by rw [hN.2.2.1 0 |>.1, norm_zero])
  have hfn (n : ℕ) : ∀ᵐ x ∂riemannianVolumeMeasure I M g, f n x * N v x = 0 := by
    have hp := VectorPhysicalNorm.physical_vector_norm_mul g N hN.1 hN.2.1
      (f n) (f n).contMDiff 1 zero_le_one (ha n) v
    change N (P n v) =ᵐ[_] _ at hp
    rw [hz n, hNz] at hp
    filter_upwards [hp, Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx hzero
    rw [abs_of_nonneg (hb n x).1] at hx
    exact hx.symm.trans hzero
  filter_upwards [ae_all_iff.mpr hfn] with x hx hxu
  obtain ⟨n, hn⟩ := (hf x hxu).exists
  simpa only [hn, one_mul] using hx n

/-- Native vector restriction is contractive and preserves the physical length locally. -/
theorem exists_unique_native_vector_open_L2_restriction
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U] : nativeVectorOpenL2RestrictionContract g U := by
  classical
  unfold nativeVectorOpenL2RestrictionContract
  intro L N NU Rₛ
  let R := L.toContinuousLinearMap.adjoint
  have hL := (exists_unique_native_vector_open_extension g U).choose_spec.1
  have hN := (VectorPhysicalNorm.exists_unique_physical_vector_norm g).choose_spec.1
  have hNU :=
    (VectorPhysicalNorm.exists_unique_physical_vector_norm (g.restrictOpen U)).choose_spec.1
  have hS := (exists_unique_scalar_open_L2_restriction g U).choose_spec.1
  have hpair (v : TensorL2 1 0 g) (u : TensorL2 1 0 (g.restrictOpen U)) :
      ⟪R v, u⟫_ℝ = ⟪v, L u⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left L.toContinuousLinearMap u v
  have hleft (u : TensorL2 1 0 (g.restrictOpen U)) : R (L u) = u := by
    apply ext_inner_right ℝ
    intro z
    rw [hpair, L.inner_map_map]
  have hres (v : TensorL2 1 0 g) :
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ U → N (v - L (R v)) x = 0 := by
    apply orthogonal_vanishes_on_open g U (v - L (R v))
    intro u
    rw [inner_sub_left, L.inner_map_map, hpair, sub_self]
  have hind (v : TensorL2 1 0 g) : N (L (R v)) =ᵐ[riemannianVolumeMeasure I M g]
      (U : Set M).indicator (N v : M → ℝ) := by
    have hoff : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ U → N (L (R v)) x = 0 := by
      rw [hL.2 N NU hN.1 hN.2.1 hNU.1 hNU.2.1]
      exact scalarOpenL2Isometry_zero_off g U (NU (R v))
    filter_upwards [hres v, hN.2.2.2.1 v (L (R v)), hoff] with x hz hdiff hout
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      have hh : |N v x - N (L (R v)) x| ≤ 0 := hdiff.trans_eq (hz hx)
      exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))).symm
    · rw [indicator_of_notMem hx]
      exact hout hx
  have hnorm (v : TensorL2 1 0 g) : NU (R v) = Rₛ (N v) := by
    have he : N (L (R v)) = scalarOpenL2Isometry g U (Rₛ (N v)) :=
      Lp.ext ((hind v).trans (hS.2.2.2.2.1 (N v)).symm)
    have hh := hL.2 N NU hN.1 hN.2.1 hNU.1 hNU.2.1 (R v)
    exact (scalarOpenL2Isometry g U).injective (hh.symm.trans he)
  refine ⟨R, ⟨rfl, ?_, hpair, hleft, hnorm, hind⟩, ?_⟩
  · change ‖ContinuousLinearMap.adjoint L.toContinuousLinearMap‖ ≤ 1
    rw [ContinuousLinearMap.adjoint.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖L u‖ ≤ 1 * ‖u‖
    rw [L.norm_map, one_mul]
  · intro R' hR'
    exact hR'.1

end DifferentialGeometry.Integral.L2
end
