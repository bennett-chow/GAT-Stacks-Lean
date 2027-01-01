/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetParameter
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Continuous linear evaluation of actual finite chart observations

Order-zero evaluation on a retained core recovers actual function values.
A covering family therefore transports genuine Banach-valued time derivatives
of actual observations to the original scalar functions at every manifold point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance {ι : Type*} [Finite ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  letI := Fintype.ofFinite ι
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Finite ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  letI := Fintype.ofFinite ι
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- Evaluation of the actual order-zero tensor at one point of a retained core. -/
def finiteChartJetEvaluation {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) (i : ι) (x : (K i).carrier) :
    FiniteChartJetSpace K m →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousMap.evalCLM ℝ x).comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun j : Fin (m + 1) => C((K i).carrier, E [×j.val]→L[ℝ] ℝ)) ⟨0, by omega⟩).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun k : ι => (j : Fin (m + 1)) → C((K k).carrier, E [×j.val]→L[ℝ] ℝ)) i)))

/-- Evaluation of a genuine finite observation is the original scalar value. -/
theorem finiteChartJetEvaluation_observation {ι : Type*}
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) (i : ι) (x : (K i).carrier)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    finiteChartJetEvaluation K m i x (finiteChartJetObservation K m φ hφ) =
      φ ((extChartAt I (K i).center).symm x.val) := by
  change (iteratedFDeriv ℝ 0 (φ ∘ (extChartAt I (K i).center).symm) x.val) 0 = _
  rw [iteratedFDeriv_zero_apply]
  rfl

/-- A covering finite chart family gives a continuous linear evaluator before
any input function is chosen, at every original manifold point. -/
theorem exists_finiteChartJetEvaluation {ι : Type*}
    (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) (y : M) : ∃ L : FiniteChartJetSpace K m →L[ℝ] ℝ,
      ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ,
        L (finiteChartJetObservation K m φ hφ) = φ y := by
  obtain ⟨i, x, hx, rfl⟩ := hcover y
  exact ⟨finiteChartJetEvaluation K m i ⟨x, hx⟩,
    fun φ hφ => finiteChartJetEvaluation_observation K m i ⟨x, hx⟩ φ hφ⟩

/-- A genuine time derivative of actual finite observations gives the genuine
pointwise scalar derivative within the same original time set. -/
theorem hasDerivWithinAt_of_finiteChartJetFamily {ι : Type*} [Finite ι]
    (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) (S : Set ℝ) (f : ℝ → M → ℝ)
    (hf : ∀ t ∈ S, ContMDiff I 𝓘(ℝ, ℝ) m (f t)) (R : M → ℝ)
    (hR : ContMDiff I 𝓘(ℝ, ℝ) m R) {t : ℝ} (ht : t ∈ S)
    (hd : HasDerivWithinAt (finiteChartJetFamily K m S f hf)
      (finiteChartJetObservation K m R hR) S t) (x : M) :
    HasDerivWithinAt (fun u => f u x) (R x) S t := by
  obtain ⟨L, hL⟩ := exists_finiteChartJetEvaluation K hcover m x
  have h := L.hasFDerivAt.comp_hasDerivWithinAt t hd
  rw [hL R hR] at h
  apply h.congr_of_mem _ ht
  intro u hu
  change f u x = L (finiteChartJetFamily K m S f hf u)
  rw [finiteChartJetFamily_eq K m S f hf hu (hf u hu), hL]

end ChartedSpace
