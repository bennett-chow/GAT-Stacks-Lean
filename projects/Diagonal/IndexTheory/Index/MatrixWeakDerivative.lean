import IndexTheory.Index.HermitianSectionH1
import IndexTheory.Index.FirstOrderGraphMollification
import Mathlib.Analysis.Normed.Module.Dual

/-! Genuine variable operator-test integration by parts from the existing
scalar derivative-first predicate. No second derivative of the L2 input is
assumed. The matrix test and its derivative have separate Bochner integrability. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace IndexTheory.Index.MatrixWeakDerivative
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open HermitianSectionH1 FirstOrderGraphMollification

variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Both actual matrix-weighted weak-derivative terms are integrable. -/
theorem integrable_matrix_weak_terms
    (i : Fin d) {K : E → V →L[ℝ] W}
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (U G : Lp V 2 (volume : Measure E)) :
    Integrable (fun x => K x (G x)) volume ∧
      Integrable (fun x => (fderiv ℝ K x (EuclideanSpace.single i 1)) (U x)) volume := by
  refine ⟨integrable_compact_clm_apply volume hK.continuous hc (Lp.memLp G), ?_⟩
  exact integrable_compact_clm_apply volume
    ((hK.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ (EuclideanSpace.single i 1)) (Lp.memLp U)

/-- Actual smooth compact matrix tests are allowed by scalarized vector weak
partial differentiation. The derivative argument is G, the value argument U. -/
theorem integral_matrix_weak_partial
    [FiniteDimensional ℝ V] [CompleteSpace W]
    (i : Fin d) (U G : Lp V 2 (volume : Measure E))
    (hweak : ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (G x)) (fun x => L (U x)) Set.univ)
    {K : E → V →L[ℝ] W} (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) :
    (∫ x, K x (G x)) = -∫ x, (fderiv ℝ K x (EuclideanSpace.single i 1)) (U x) := by
  classical
  obtain ⟨hKG,hdKU⟩ := integrable_matrix_weak_terms i hK hc U G
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  rw [map_neg, ← L.integral_comp_comm hKG, ← L.integral_comp_comm hdKU]
  let b := Module.finBasis ℝ V
  let c (j : Fin (Module.finrank ℝ V)) : V →L[ℝ] ℝ :=
    (b.coord j).toContinuousLinearMap
  let M (j : Fin (Module.finrank ℝ V)) : (V →L[ℝ] W) →L[ℝ] ℝ :=
    L.comp (ContinuousLinearMap.apply ℝ W (b j))
  let φ (j : Fin (Module.finrank ℝ V)) : E → ℝ := M j ∘ K
  let ψ (j : Fin (Module.finrank ℝ V)) : E → ℝ :=
    fun x => L ((fderiv ℝ K x (EuclideanSpace.single i 1)) (b j))
  have hφ (j : Fin (Module.finrank ℝ V)) : ContDiff ℝ ∞ (φ j) :=
    (M j).contDiff.comp hK
  have hφc (j : Fin (Module.finrank ℝ V)) : HasCompactSupport (φ j) := by
    exact hc.comp_left (M j).map_zero
  have hφd (j : Fin (Module.finrank ℝ V)) (x : E) :
      fderiv ℝ (φ j) x (EuclideanSpace.single i 1) = ψ j x := by
    have h := ((M j).hasFDerivAt.comp x
      (hK.differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun T : E →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) h
  have hφLp (j : Fin (Module.finrank ℝ V)) : MemLp (φ j) 2 volume :=
    (hφ j).continuous.memLp_of_hasCompactSupport (hφc j)
  have hψLp (j : Fin (Module.finrank ℝ V)) : MemLp (ψ j) 2 volume := by
    have h := (((hφ j).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hφc j).fderiv_apply ℝ (EuclideanSpace.single i 1))
      (p := (2 : ℝ≥0∞)) (μ := (volume : Measure E))
    simpa only [hφd] using h
  have hφG (j : Fin (Module.finrank ℝ V)) :
      Integrable (fun x => φ j x * c j (G x)) volume :=
    (hφLp j).integrable_mul (clm_memLp (c j) (Lp.memLp G))
  have hψU (j : Fin (Module.finrank ℝ V)) :
      Integrable (fun x => ψ j x * c j (U x)) volume :=
    (hψLp j).integrable_mul (clm_memLp (c j) (Lp.memLp U))
  have htest (j : Fin (Module.finrank ℝ V)) :
      (∫ x, φ j x * c j (G x)) = -∫ x, ψ j x * c j (U x) := by
    have h := hweak (c j) (φ j) (hφ j) (hφc j) (subset_univ _)
    simp only [Measure.restrict_univ, hφd] at h
    have hh : (∫ x, ψ j x * c j (U x)) = -(∫ x, φ j x * c j (G x)) := by
      simpa only [mul_comm] using h
    linarith
  have hsum (T : V →L[ℝ] W) (v : V) :
      L (T v) = ∑ j, L (T (b j)) * c j v := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    change b.repr v j * L (T (b j)) = L (T (b j)) * b.repr v j
    ring
  have hsumG (x : E) : L (K x (G x)) = ∑ j, φ j x * c j (G x) :=
    hsum (K x) (G x)
  have hsumU (x : E) : L ((fderiv ℝ K x (EuclideanSpace.single i 1)) (U x)) =
      ∑ j, ψ j x * c j (U x) := hsum _ _
  simp_rw [hsumG, hsumU]
  rw [integral_finsetSum Finset.univ (fun j _ => hφG j),
    integral_finsetSum Finset.univ (fun j _ => hψU j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => htest j)

end IndexTheory.Index.MatrixWeakDerivative
