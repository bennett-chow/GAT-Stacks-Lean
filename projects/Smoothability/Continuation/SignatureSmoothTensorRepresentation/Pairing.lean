import Continuation.SignatureL2Observation.Pairing
import Continuation.SignatureComponentTests.Fields

/-! Recovering all original local L² test pairings from finitely many smooth metric probes. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace Filter TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

/-- If a finite smooth frame reconstructs ordered tensors on U and its native observations
agree there, the two L² elements agree on every smooth scalar-tensor test supported in U. -/
theorem inner_scalar_test_eq_of_local_frame_observation
    (g : SmoothRiemannianMetric I M) {k : ℕ} (a : M) {K : Set M} (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt E (TangentSpace I) a).baseSet) (Ω : Opens E)
    (hΩ : (Ω : Set E) ⊆ (extChartAt I a) '' K) (U : Opens M)
    (hU : (U : Set M) ⊆ (extChartAt I a).source ∩ (extChartAt I a) ⁻¹' (Ω : Set E))
    {n : Type*} [Fintype n] (C : n → Tensor0SField ∞ k (I := I) (M := M))
    (hframe : ∀ x ∈ U, ∀ A : Tensor0SSpace k I x, (∑ i, inner0S g x k A (C i x) • C i x) = A)
    (u v : TensorL2 0 k g)
    (hobs : ∀ i, ∀ᵐ y ∂(Module.finBasis ℝ E).addHaar.restrict Ω, (extChartAt I a).symm y ∈ U →
      tensorL2ChartObservation g (C i) a hK ha Ω hΩ u y =
        tensorL2ChartObservation g (C i) a hK ha Ω hΩ v y)
    (B : Tensor0SField ∞ k (I := I) (M := M)) (ψ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hψ : tsupport (ψ : M → ℝ) ⊆ U) :
    let T := (SmoothCcTensor.toL2 (g := g) (r := 0) (s := k)).toLinearMap.comp
      (smoothCovariantFieldToTensor g k)
    inner ℝ u (T (tensor0SFieldSmulByFun ∞ (ψ : M → ℝ) ψ.contMDiff B)) =
      inner ℝ v (T (tensor0SFieldSmulByFun ∞ (ψ : M → ℝ) ψ.contMDiff B)) := by
  classical
  let T := (SmoothCcTensor.toL2 (g := g) (r := 0) (s := k)).toLinearMap.comp
    (smoothCovariantFieldToTensor g k)
  let q := fun i (x : M) => ψ x * inner0S g x k (B x) (C i x)
  have hq (i : n) : ContMDiff I 𝓘(ℝ) ∞ (q i) :=
    ψ.contMDiff.mul (contMDiff_inner0S g _ _ B.contMDiff (C i).contMDiff)
  have hqs (i : n) : tsupport (q i) ⊆ U :=
    (tsupport_mul_subset_left (f := (ψ : M → ℝ))
      (g := fun x => inner0S g x k (B x) (C i x))).trans hψ
  let S := fun i => tensor0SFieldSmulByFun ∞ (q i) (hq i) (C i)
  have he : tensor0SFieldSmulByFun ∞ (ψ : M → ℝ) ψ.contMDiff B = ∑ i, S i := by
    apply ContMDiffSection.ext
    intro x
    rw [ContMDiffSection.finset_sum_apply]
    change ψ x • B x = ∑ i, (ψ x * inner0S g x k (B x) (C i x)) • C i x
    by_cases hx : x ∈ U
    · simpa only [Finset.smul_sum, smul_smul] using
        congrArg (fun z => ψ x • z) (hframe x hx (B x)).symm
    · have hz := image_eq_zero_of_notMem_tsupport (fun h => hx (hψ h))
      simp only [show ψ x = 0 from hz, zero_mul, zero_smul, Finset.sum_const_zero]
  have hp (i : n) : inner ℝ u (T (S i)) = inner ℝ v (T (S i)) := by
    have hf := tensorL2_inner_scalar_test_eq_chartIntegral g (C i) a hK ha Ω hΩ (q i) (hq i)
      ((hqs i).trans hU)
    refine (hf u).2.trans (Eq.trans ?_ (hf v).2.symm)
    apply integral_congr_ae
    filter_upwards [hobs i] with y hy
    by_cases hx : (extChartAt I a).symm y ∈ U
    · rw [hy hx]
    · have hz := image_eq_zero_of_notMem_tsupport (fun h => hx (hqs i h))
      simp only [show q i ((extChartAt I a).symm y) = 0 from hz, mul_zero, zero_mul]
  change inner ℝ u (T _) = inner ℝ v (T _)
  rw [he, map_sum, inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun i _ => hp i

end IndexTheory.Analysis
