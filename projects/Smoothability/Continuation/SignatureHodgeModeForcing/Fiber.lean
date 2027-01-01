import Continuation.SignatureCurvatureAction.SmoothAction
import Continuation.SignatureAlternatingSections.Sections
import Continuation.SignatureTensorMetrics.OrthonormalCoordinates

/-! The normalized alternating part of an ordered test in the native ordered metric. -/
noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

/-- Pairing an alternating tensor with the normalized alternation of any ordered test
recovers its original ordered metric pairing, including in rank zero. -/
theorem inner0S_alternating_normalizedAlternatization (g : SmoothRiemannianMetric I M)
    (x : M) {k : ℕ} (a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (B : Tensor0SSpace k I x) :
    inner0S g x k a.toContinuousMultilinearMap
        (ContinuousMultilinearMap.normalizedAlternatizationCLM B).toContinuousMultilinearMap =
      inner0S g x k a.toContinuousMultilinearMap B := by
  classical
  let A : Tensor0SSpace k I x := a.toContinuousMultilinearMap
  let L := (tensor0SMetricData g x k).flat A
  let c := fun σ : Equiv.Perm (Fin k) => ((Equiv.Perm.sign σ : ℤ) : ℝ)
  let m : ℝ := Fintype.card (Equiv.Perm (Fin k))
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hproj :
      (ContinuousMultilinearMap.normalizedAlternatizationCLM B).toContinuousMultilinearMap =
      m⁻¹ • ∑ σ : Equiv.Perm (Fin k), c σ • B.domDomCongr σ := by
    ext v
    change m⁻¹ • (ContinuousMultilinearMap.alternatization B v) =
      m⁻¹ • (∑ σ : Equiv.Perm (Fin k), c σ • B.domDomCongr σ) v
    apply congrArg (m⁻¹ • ·)
    calc
      _ = ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • B (v ∘ σ) :=
        ContinuousMultilinearMap.alternatization_apply_apply
          (B : ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace I x) ℝ) v
      _ = ∑ σ : Equiv.Perm (Fin k), (c σ • B.domDomCongr σ) v := by
        apply Finset.sum_congr rfl
        intro σ _
        change Equiv.Perm.sign σ • B (v ∘ σ) = c σ • B (v ∘ σ)
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [c, hs]
      _ = _ := (Tensor0SSpace.sum_apply Finset.univ k x
        (fun σ : Equiv.Perm (Fin k) => c σ • B.domDomCongr σ) v).symm
  have hterm (σ : Equiv.Perm (Fin k)) : L (c σ • B.domDomCongr σ) = L B := by
    have hAlt : A.domDomCongr σ = c σ • A := by
      ext v
      change a (v ∘ σ) = c σ • a v
      have hp := a.toAlternatingMap.map_perm v σ
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simpa [c, hs] using hp
    have he := inner0S_domDomCongr g x σ A B
    rw [hAlt] at he
    change (tensor0SMetricData g x k).flat (c σ • A) (B.domDomCongr σ) = L B at he
    rw [map_smul, LinearMap.smul_apply] at he
    exact (L.map_smul (c σ) (B.domDomCongr σ)).trans he
  change L _ = L B
  rw [hproj, map_smul, map_sum]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  change m⁻¹ * (m * L B) = L B
  rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]

end DifferentialGeometry.Tensor0SBundle
