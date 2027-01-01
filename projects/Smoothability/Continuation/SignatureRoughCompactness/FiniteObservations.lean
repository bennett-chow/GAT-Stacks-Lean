import Continuation.SignatureRoughCompactness.MetricDisk
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-! Smooth global sections detecting the energy of every ordered covariant tensor. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (Tensor0SModel k ℝ E) :=
  Tensor.Multilinear.continuousMultilinearMap_finiteDimensional k

private theorem continuous_inner0S_observation (g : SmoothRiemannianMetric I M) {k : ℕ}
    (B : Tensor0SField ∞ k (I := I) (M := M)) :
    Continuous (fun z : TotalSpace (Tensor0SModel k ℝ E) (fun x : M => Tensor0SSpace k I x) =>
      inner0S g z.proj k z.2 (B z.proj)) := by
  let F := Tensor0SModel k ℝ E
  let V := fun x : M => Tensor0SSpace k I x
  have hi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V => z) univ := contMDiffOn_id
  have hB : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V => TotalSpace.mk' F z.proj (B z.proj)) univ :=
    (B.contMDiff.comp (contMDiff_proj (F := F) V)).contMDiffOn
  exact continuousOn_univ.mp (contMDiffOn_inner0S_bundle g (k := k) hi hB).continuousOn

/-- Finitely many smooth degree-k covariant tensor fields detect the energy of every
ordered degree-k tensor at every point, in the original metric. -/
theorem exists_finset_tensor0SMetric_observations [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    ∃ t : Finset (Tensor0SField ∞ k (I := I) (M := M)), ∀ (x : M) (v : Tensor0SSpace k I x),
      normSq0S g x k v ≤ 4 * ∑ B ∈ t, (inner0S g x k v (B x)) ^ 2 := by
  classical
  let F := Tensor0SModel k ℝ E
  let V := fun x : M => Tensor0SSpace k I x
  let K : Set (TotalSpace F V) := {z | normSq0S g z.proj k z.2 = 1}
  have hK : IsCompact K :=
    (isCompact_tensor0SMetric_sublevel g k 1).of_isClosed_subset
      (isClosed_eq (continuous_normSq0S_totalSpace g k) continuous_const) (fun _ hz => le_of_eq hz)
  let U (B : Tensor0SField ∞ k (I := I) (M := M)) : Set (TotalSpace F V) :=
    {z | 1 / 2 < inner0S g z.proj k z.2 (B z.proj)}
  have hU (B : Tensor0SField ∞ k (I := I) (M := M)) : IsOpen (U B) :=
    isOpen_lt continuous_const (continuous_inner0S_observation g B)
  have hcover : K ⊆ ⋃ B, U B := by
    intro z hz
    obtain ⟨s, hs, hv⟩ := FiberBundle.exists_contMDiff_section_eq (V := V) I F z.2
    refine mem_iUnion.mpr ⟨(⟨s, hs⟩ : Tensor0SField ∞ k (I := I) (M := M)), ?_⟩
    change 1 / 2 < inner0S g z.proj k z.2 (s z.proj)
    change inner0S g z.proj k z.2 z.2 = 1 at hz
    rw [hv, hz]
    norm_num
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
  refine ⟨t, fun x v => ?_⟩
  by_cases hv : v = 0
  · subst v
    simp [normSq0S, inner0S, MetricFiberData.inner]
  let a := Real.sqrt (normSq0S g x k v)
  have ha : 0 < a := Real.sqrt_pos.2 ((tensor0SMetricData g x k).inner_pos_of_ne_zero hv)
  have ha2 : a ^ 2 = normSq0S g x k v := Real.sq_sqrt (normSq0S_nonneg g x k v)
  let w : V x := a⁻¹ • v
  have hw : TotalSpace.mk' F x w ∈ K := by
    change normSq0S g x k (a⁻¹ • v) = 1
    have hs (c : ℝ) : normSq0S g x k (c • v) = c ^ 2 * normSq0S g x k v := by
      simp only [normSq0S, inner0S, MetricFiberData.inner, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      ring
    rw [hs, ← ha2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 ha.ne')]
  obtain ⟨B, hB, hi⟩ := mem_iUnion₂.mp (ht hw)
  change 1 / 2 < inner0S g x k (a⁻¹ • v) (B x) at hi
  have hscale (c : ℝ) : inner0S g x k (c • v) (B x) = c * inner0S g x k v (B x) :=
    congrArg (fun L : Module.Dual ℝ (Tensor0SSpace k I x) => L (B x))
      ((tensor0SMetricData g x k).flat.map_smul c v)
  rw [hscale] at hi
  have h := mul_lt_mul_of_pos_left hi ha
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at h
  have hlarge : a ≤ 2 * inner0S g x k v (B x) := by linarith
  have hsum := Finset.single_le_sum
    (f := fun B : Tensor0SField ∞ k (I := I) (M := M) => (inner0S g x k v (B x)) ^ 2)
    (fun _ _ => sq_nonneg _) hB
  nlinarith only [pow_le_pow_left₀ ha.le hlarge 2, hsum, ha2]

end DifferentialGeometry.Tensor0SBundle
