/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.GaussianEndpoint
import RicciFlow.CheegerJiangNaber.Entropy.BoundaryUniform
import RicciFlow.CheegerJiangNaber.Entropy.LocalEnergyDrop
import RicciFlow.CheegerJiangNaber.Entropy.LocalInequality

/-! Uniform local entropy dissipation from the actual pointwise heat estimates.
Both the cutoff-boundary estimate and integrability at time zero are derived.
Existence of the complete noncompact kernel, cutoff and heat estimates remains
a separate analytic dependency. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The full corrected differential inequality, monotonicity and integrated
energy-drop estimate with a single constant chosen before the geometry.
These are the analytic conclusions of Theorem 4.22(1) conditional only on the
actual pointwise heat bounds and the selected kernel/cutoff data. -/
theorem exists_uniform_local_entropy_constant (n : ℕ) (hn : 0 < n)
    (C Ccut : ℝ) (hC : 0 ≤ C) (hCcut : 0 ≤ Ccut) :
    ∃ Cerror : ℝ, 0 < Cerror ∧ ∀ δ : ℝ, 0 < δ →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M)
      (K : PositiveHeatKernel g) (A : EntropyCutoff g p δ Ccut),
      RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2) →
      ∀ T : ℝ, 0 < T → δ ^ 2 * T ≤ 1 → ∀ x : M,
      x ∈ riemannianBallOf g p (δ⁻¹ / 2) →
      (∀ t ∈ Ioc 0 T, ∀ y ∈ riemannianBallOf g p (3 * δ⁻¹),
        GaussianLogBoundsAt g n K.density C t x y) →
      (∀ t ∈ Ioc 0 T,
        deriv (fun s => localPointedEntropy g n K.density A.value δ Cerror s x) t ≤
          -2 * t * localizedCorrectedDissipation g n K.density A.value δ t x) ∧
      AntitoneOn (fun s => localPointedEntropy g n K.density A.value δ Cerror s x) (Ioc 0 T) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b ≤ T →
        (∫ t in a..b, 2 * t * localizedCorrectedDissipation g n K.density A.value δ t x) ≤
          localPointedEntropy g n K.density A.value δ Cerror a x -
            localPointedEntropy g n K.density A.value δ Cerror b x) := by
  obtain ⟨Cerror, hpos, hboundary⟩ :=
    exists_uniform_entropy_boundary_constant.{u} n hn C Ccut hC hCcut
  refine ⟨Cerror, hpos, ?_⟩
  intro δ hδ M _ _ _ _ _ _ _ g hg p K A hRic T hT hscale x hx hlog
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hInt (t : ℝ) (ht : t ∈ Ioc 0 T) :=
    A.gradientCorrection_intervalIntegrable_of_gaussian K n hδ ht.1 x
      (fun s hs y hy => hlog s ⟨hs.1, hs.2.trans ht.2⟩ y hy)
  have hbd (t : ℝ) (ht : t ∈ Ioc 0 T) :=
    hboundary δ hδ M g hg p K A hRic t ht.1
      ((mul_le_mul_of_nonneg_left ht.2 (sq_nonneg δ)).trans hscale) x hx (hlog t ht)
  have hRic' : RicciBoundedBelow g
      (-((Module.finrank ℝ (Euc n) : ℝ) - 1) * δ ^ 2) := by simpa using hRic
  have hi (t : ℝ) (ht : t ∈ Ioc 0 T) : IntervalIntegrable
      (fun s => 4 * s * ((Module.finrank ℝ (Euc n) : ℝ) - 1) * δ ^ 2 *
        localizedGradientEnergy g (Module.finrank ℝ (Euc n)) K.density A.value s x)
      volume 0 t := by simpa using hInt t ht
  have hb (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (∫ y, pointedEntropyDensity g (Module.finrank ℝ (Euc n)) K.density t x y *
        laplacian (LeviCivita g) g A.value y ∂kernelMeasure g K.density t x) ≤
          Cerror * δ ^ 2 * Real.exp (-1 / (100 * δ ^ 2 * t)) := by simpa using hbd t ht
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simpa using K.localEntropy_deriv_le_correctedDissipation_of_boundary_bound
      A.smooth A.compact_support hδ ht.1 Cerror x (hi t ht) (hb t ht)
  · simpa using K.localEntropy_antitoneOn_of_boundary_bound
      A.smooth A.compact_support A.nonneg hδ Cerror x hRic' hi hb
  · intro a b ha hab hbT
    have hmem (t : ℝ) (ht : t ∈ Icc a b) : t ∈ Ioc 0 T :=
      ⟨ha.trans_le ht.1, ht.2.trans hbT⟩
    simpa using K.integral_correctedDissipation_le_localEntropy_drop
      A.smooth A.compact_support hδ ha hab Cerror x
      (fun t ht => hi t (hmem t ht)) (fun t ht => hb t (hmem t ht))

end CheegerJiangNaber
