/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted change of the scalar reference along the whole interval.
-/
import RegularMeasureSolution
import RegularShift
import GaugeFlow

/-! # The affine reference can be changed without moving the flow -/

noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
    [T2Space U] [SigmaCompactSpace U]

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := U)
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- The scalar equation for an arbitrary affine background A + sχ.
The volume and the weak initial test are prescribed on the same manifold. -/
def AffineSolution (T : ℝ) (A χ : DifferentialForm II U 2) (μ : Measure U)
    (φ : ℝ → C^∞⟮II, U; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II U) (u : U → ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
    (fun a : ℝ × U => φ a.1 a.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a c : ℝ, 0 < a → a ≤ c → c < T → ∃ L : ℝ, ∀ s ∈ Icc a c, ∀ x, |φ s x| ≤ L) ∧
  (∀ s ∈ Ioo 0 T, CanonicalKahler.Hermitian (g s) ∧
    canonicalFundamentalForm (g s) =
      A + s • χ + manifoldDdc J (φ s) (φ s).contMDiff) ∧
  (∀ s ∈ Ioo 0 T, kahlerVolume (g s) = μ.withDensity
    (fun y => ENNReal.ofReal (Real.exp (deriv (fun a => φ a y) s / 2)))) ∧
  UpperSemicontinuous u ∧ (∃ L, ∀ y, |u y| ≤ L) ∧
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  let n := Module.finrank ℂ E
  ∃ m : ℕ, ∃ b : Module.Basis (Fin (n * 2)) ℝ E, ∃ hm : m + 2 = n * 2,
    RegularCurrentTests b hm (fun s => canonicalFundamentalForm (g s)) A u

/-- The same metric family in the gauge joining A to B, including the
original initial current tested against every compactly supported form. -/
theorem affine_solution {A B A' χ' : DifferentialForm II U 2} {T : ℝ} (hT : 0 < T)
    (a b : C^∞⟮II, U; ℝ⟯) (ha : ∃ K : ℝ, ∀ y, |a y| ≤ K) (hb : ∃ K : ℝ, ∀ y, |b y| ≤ K)
    (hA : A = A' + manifoldDdc J a a.contMDiff)
    (hB : B = A' + T • χ' + manifoldDdc J (a + T • b) (a + T • b).contMDiff)
    {μ : Measure U} {φ : ℝ → C^∞⟮II, U; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II U}
    {u : U → ℝ} (h : AffineSolution T A' χ' μ φ g u) :
    RegularMeasureSolution T A B (gaugeVolume μ b) (gaugePotential a b φ) g
      (fun x => u x - a x) := by
  let : SecondCountableTopology U := ChartedSpace.secondCountable_of_sigmaCompact E U
  obtain ⟨hφ, hslab, hg, hspeed, hu, hub, m, e, hm, hw⟩ := h
  have hχ := gauge_endpoints a b hT hA hB
  obtain ⟨hu', hb'⟩ := gauge_initial a u ha hu hub
  refine ⟨gauge_smooth a b φ hφ, gauge_slab a b φ ha hb hslab, ?_, ?_, hu', hb',
    m, e, hm, regular_shift (g (T / 2)) a hA hu hub hw⟩
  · intro s hs
    have haff : (1 - s / T) • A + (s / T) • B = A + s • (T⁻¹ • (B - A)) := by
      rw [sub_smul, one_smul, smul_smul, div_eq_mul_inv, smul_sub]
      abel
    rw [haff]
    exact ⟨(hg s hs).1, gauge_metric a b φ (g s) s hA hχ (hg s hs).2⟩
  exact fun s hs => (hspeed s hs).trans (gauge_speed a b φ hs hφ _)

end MMPCheck
end
