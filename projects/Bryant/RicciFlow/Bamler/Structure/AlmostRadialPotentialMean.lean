/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialPotential
import RicciFlow.Bamler.Entropy.CenteredPotentialMean

/-! # Exact mean defect of the actual radial potential

The signed identity in Bamler III `eq_q_8nk`, retaining the prescribed
Nash anchor and the original coordinate second moments.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual signed radial-potential mean defect is the Nash difference
minus the sum of the coordinate second-moment defects. -/
theorem almostRadialPotential_mean_defect_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hTb : T ≤ b) (ht : t ∈ Ico a T)
    {k : ℕ} {y : Fin k → ℝ → M → ℝ} (hy : ∀ i, Continuous (y i t))
    (r : ℝ) (p : M) :
    let ν := conjugateKernelMeasure g K T p t
    (∫ x, 4 * almostRadialPotential g K T r p y t x -
      8 * (T - t) * ((Module.finrank ℝ E : ℝ) - (k : ℝ)) ∂ν) =
      16 * (T - t) * (pointedNashEntropy g K t T p -
        pointedNashEntropy g K (T - r ^ 2) T p) -
      4 * ∑ i : Fin k, ((∫ x, y i t x ^ 2 ∂ν) - 2 * (T - t)) := by
  classical
  let ν := conjugateKernelMeasure g K T p t
  let W := pointedNashEntropy g K (T - r ^ 2) T p
  let f := fun x => kernelPotential g K t T p x - ((Module.finrank ℝ E : ℝ) / 2 + W)
  let V := fun (i : Fin k) x => y i t x ^ 2 - 2 * (T - t)
  let := hK.isProbabilityMeasure_conjugate ht.1 ht.2.le hTb p
  have hf : Continuous f := (kernelPotential_contMDiff hK ht.1 ht.2 hTb p).continuous.sub
    continuous_const
  have hi {u : M → ℝ} (hu : Continuous u) : Integrable u ν :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hVi (i : Fin k) : Integrable (V i) ν := hi ((hy i).pow 2 |>.sub continuous_const)
  have hsum : Integrable (fun x => ∑ i, V i x) ν :=
    integrable_finsetSum Finset.univ (fun i _ => hVi i)
  have he (x : M) : 4 * almostRadialPotential g K T r p y t x -
      8 * (T - t) * ((Module.finrank ℝ E : ℝ) - (k : ℝ)) =
      (16 * (T - t)) * f x - 4 * ∑ i, V i x := by
    simp only [almostRadialPotential, f, V, W, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hm (i : Fin k) : (∫ x, V i x ∂ν) = (∫ x, y i t x ^ 2 ∂ν) - 2 * (T - t) := by
    have hYi : Integrable (fun x => y i t x ^ 2) ν := hi ((hy i).pow 2)
    have hconst : Integrable (fun _ : M => 2 * (T - t)) ν := integrable_const _
    dsimp only [V]
    rw [integral_sub hYi hconst, integral_const]
    simp only [probReal_univ, one_smul]
  calc
    _ = ∫ x, (16 * (T - t)) * f x - 4 * ∑ i, V i x ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = (16 * (T - t)) * (∫ x, f x ∂ν) - 4 * ∑ i, ∫ x, V i x ∂ν := by
      rw [integral_sub ((hi hf).const_mul _) (hsum.const_mul _), integral_const_mul,
        integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hVi i)]
    _ = _ := by
      rw [show (∫ x, f x ∂ν) = pointedNashEntropy g K t T p - W from
        integral_centered_kernelPotential_eq_nash_sub hK ht.1 ht.2 hTb p W]
      simp only [hm]
      rfl

end RicciFlow.Bamler.Structure
