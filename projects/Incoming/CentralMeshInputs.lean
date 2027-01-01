/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import CentralTerminal
import CentralTestsNodes
import CentralTestsData
import CentralTestsLower
import CentralTestsPole
import RicciFlow.Analysis.Elliptic.RegularClock

/-! # Uniform partitions from the regular elliptic steps alone -/

noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology ENNReal ContDiff ComplexOrder

namespace MMPCheck.Projective

variable {G S I E : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [SigmaCompactSpace G] [TopologicalSpace S] [MeasurableSpace S]
  [CompactSpace S] [T2Space S] [BorelSpace S] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- These are the scalar inputs of the central comparison on the common
open. The initial datum is only required to pass the weak mean test. -/
def CentralData (C : RegularMassChart G S n) (B : G → Matrix (Fin n) (Fin n) ℂ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : ℝ → I → LeviMean S) (σ μ : Measure G) (r : G → ℝ)
    (P : ℝ → Set (G → ℝ)) (m : ℝ → (G → ℝ) → Measure G)
    (T b : ℝ) (F D : ℝ → G → ℝ) : Prop :=
  0 < T ∧ T < b ∧ TendstoUniformly F (F 0) (𝓝[>] 0) ∧
  Complex.HasRegularTimes b (Function.uncurry F) (Function.uncurry D) ∧
  (∃ M, ∀ s ∈ Ico 0 b, ∀ x, |F s x| ≤ M) ∧
  (∀ᵐ x ∂μ, ConcaveOn ℝ (Ioo 0 b) (fun s => F s x - 2 * n * s * log s)) ∧
  C.HasAffineEquation B b r (Function.uncurry F) (Function.uncurry D) ∧
  C.HasRecentering ∧ (∀ x, (C.background x).PosSemidef) ∧
  (∀ x, ((C.atTime B (2 * T)).background x).PosSemidef) ∧
  (∃ pole, C.IsChartPole pole) ∧ C.HasInteriorSteps B b V A σ μ r P m ∧
  (∀ s ∈ Ioc 0 T, ∃ u : S → ℝ, Continuous u ∧ F s = u ∘ C.inclusion ∧
    ∀ y ∈ range C.inclusion, HasStrictMeans (A s) y u) ∧
  ∃ (p : I → ℝ) (f : S → ℝ),
    (∀ s ∈ Ioc 0 T, A s = fun i => { A T i with
      background := (1 - s / T) * p i + s / T * (A T i).background }) ∧
    Continuous f ∧ F 0 = f ∘ C.inclusion ∧
    (∀ s ∈ Ioc 0 T, (C.atTime B s).HasInteriorApproximation (A s) σ μ s f) ∧
    (∀ y ∈ range C.inclusion,
      HasMeanBoundAt (fun i => { A T i with background := p i }) 0 y f) ∧
    (∀ x, ContDiffAt ℝ ∞ ((f ∘ C.inclusion) ∘ C.chart x) 0) ∧
    ∀ x, (C.spatialMatrix (f ∘ C.inclusion) x).PosSemidef

/-- For every proper observation time, retain all the laws for the
same regular solutions. No strip family or prior mesh convergence. -/
def CentralMesh (C : RegularMassChart G S n) (B : G → Matrix (Fin n) (Fin n) ℂ)
    (A : ℝ → I → LeviMean S) (μ : Measure G) (r : G → ℝ)
    (P : ℝ → Set (G → ℝ)) (m : ℝ → (G → ℝ) → Measure G)
    (T : ℝ) (F : ℝ → G → ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∃ (s : ℕ → ℕ → ℝ) (u : ℕ → ℕ → G → ℝ),
    (∀ N, IsImplicitGrid μ (F 0) T P m (N + 1) (s N) (u N)) ∧
    (∀ N, s N (N + 1) = t) ∧
    (∀ N, ∀ i < N + 1, s N (i + 1) - s N i = t / ((N : ℝ) + 1)) ∧
    (∀ N, ∀ i < N + 1, let y := s N (i + 1)
      u N (i + 1) ∈ (C.atTime B y).regularOutputs (A y) ∧
      BddBelow (range (u N (i + 1))) ∧ ∀ x, u N (i + 1) x - u N i x =
        (y - s N i) * (C.atTime B y).volumeSpeed r (u N (i + 1)) x) ∧
    ∀ K, IsCompact K → TendstoUniformlyOn (fun N => u N (N+1)) (F t) atTop K

end MMPCheck.Projective
end
