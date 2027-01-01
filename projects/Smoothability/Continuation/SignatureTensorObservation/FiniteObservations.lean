import Continuation.SignatureInputMetric.CompactDisk
import Continuation.DeterminantCurvature.Tensor.Exterior.DifferentialForm
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-! Finite smooth observations for the original metric on two-forms. -/
noncomputable section
open Bundle Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private theorem continuous_twoFormObservation (g : SmoothRiemannianMetric I M)
    (B : DifferentialForm I M 2) :
    Continuous (fun z : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) =>
        (twoFormMetricData g z.proj).inner z.2 (B z.proj)) := by
  let F := E [⋀^Fin 2]→L[ℝ] ℝ
  let V := fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  have hi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V => z) univ := contMDiffOn_id
  have hB : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V => TotalSpace.mk' F z.proj (B z.proj)) univ :=
    (B.contMDiff.comp (contMDiff_proj (F := F) V)).contMDiffOn
  exact continuousOn_univ.mp
    (contMDiffOn_inner0S_bundle g hi.alternating_bundle_toMultilinear
      hB.alternating_bundle_toMultilinear).continuousOn

/-- Finitely many smooth global two-forms detect the full original ordered energy
uniformly in the base point and the input two-form. -/
theorem exists_finset_twoFormMetric_observations [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    ∃ t : Finset (DifferentialForm I M 2),
      ∀ (x : M) (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
        (twoFormMetricData g x).inner v v ≤
          4 * ∑ B ∈ t, ((twoFormMetricData g x).inner v (B x)) ^ 2 := by
  classical
  let F := E [⋀^Fin 2]→L[ℝ] ℝ
  let V := fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  let K : Set (TotalSpace F V) := {z | (twoFormMetricData g z.proj).inner z.2 z.2 = 1}
  have hK : IsCompact K :=
    (isCompact_twoFormMetric_sublevel g 1).of_isClosed_subset
      (isClosed_eq (continuous_twoFormMetric_self_totalSpace g) continuous_const)
      (fun z hz => le_of_eq hz)
  let U (B : DifferentialForm I M 2) : Set (TotalSpace F V) :=
    {z | 1 / 2 < (twoFormMetricData g z.proj).inner z.2 (B z.proj)}
  have hU (B : DifferentialForm I M 2) : IsOpen (U B) :=
    isOpen_lt continuous_const (continuous_twoFormObservation g B)
  have hcover : K ⊆ ⋃ B, U B := by
    intro z hz
    obtain ⟨s, hs, hv⟩ := FiberBundle.exists_contMDiff_section_eq (V := V) I F z.2
    refine mem_iUnion.mpr ⟨(⟨s, hs⟩ : DifferentialForm I M 2), ?_⟩
    change 1 / 2 < (twoFormMetricData g z.proj).inner z.2 (s z.proj)
    change (twoFormMetricData g z.proj).inner z.2 z.2 = 1 at hz
    rw [hv, hz]
    norm_num
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
  refine ⟨t, fun x v => ?_⟩
  by_cases hv : v = 0
  · subst v
    simp [MetricFiberData.inner]
  let a := Real.sqrt ((twoFormMetricData g x).inner v v)
  have ha : 0 < a := Real.sqrt_pos.2 ((twoFormMetricData g x).inner_pos_of_ne_zero hv)
  have ha2 : a ^ 2 = (twoFormMetricData g x).inner v v :=
    Real.sq_sqrt ((twoFormMetricData g x).inner_nonneg v)
  let w : V x := a⁻¹ • v
  have hw : TotalSpace.mk' F x w ∈ K := by
    change (twoFormMetricData g x).inner (a⁻¹ • v) (a⁻¹ • v) = 1
    have hs (c : ℝ) : (twoFormMetricData g x).inner (c • v) (c • v) =
        c ^ 2 * (twoFormMetricData g x).inner v v := by
      simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hs, ← ha2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 ha.ne')]
  obtain ⟨B, hB, hi⟩ := mem_iUnion₂.mp (ht hw)
  change 1 / 2 < (twoFormMetricData g x).inner (a⁻¹ • v) (B x) at hi
  have hscale (c : ℝ) : (twoFormMetricData g x).inner (c • v) (B x) =
      c * (twoFormMetricData g x).inner v (B x) := by
    simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hscale] at hi
  have h := mul_lt_mul_of_pos_left hi ha
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at h
  have hlarge : a ≤ 2 * (twoFormMetricData g x).inner v (B x) := by linarith
  have hsquare := pow_le_pow_left₀ ha.le hlarge 2
  have hsum := Finset.single_le_sum
    (f := fun B : DifferentialForm I M 2 => ((twoFormMetricData g x).inner v (B x)) ^ 2)
    (fun B _ => sq_nonneg _) hB
  nlinarith only [hsquare, hsum, ha2]

end IndexTheory
