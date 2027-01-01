/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import TerminalIdentification

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


variable {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

open DifferentialGeometry.Geometry.Metric
variable {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ∞ S]

variable [T2Space S]

/-- The incoming metric identification uses only proper times.
Extend the pullback family outside this interval by pulling back the
arbitrarily assigned ambient metrics there. Neither limit changes. -/
theorem proper_terminal_identification (D : TopologicalSpace.Opens N) (O : TopologicalSpace.Opens V)
    (D₁ : TopologicalSpace.Opens O) (i : N → V) (hi : nativeDiscPointForward E i)
    (c : D ≃ₘ⟮II, II⟯ S) (a : S ≃ₘ⟮II, II⟯ D₁)
    (he : ∀ x : D, i x = (a (c x)).val.val)
    {T : ℝ} {g : ℝ → SmoothRiemannianMetric II N} {h : ℝ → SmoothRiemannianMetric II V}
    (hT : 0 < T) (hg : ∀ t ∈ Ioo 0 T, nativeDiscPointIsometry (g t) (h t) i)
    (k : SmoothRiemannianMetric II D) (k₀ : SmoothRiemannianMetric II O)
    (hd : ∀ (x : D) (v w : TangentSpace II x),
      Tendsto (fun t => ((g t).restrictOpen D).inner x v w) (𝓝[<] T) (𝓝 (k.inner x v w)))
    (hl : nativeDiscPointLimit (fun t => ((h t).restrictOpen O).restrictOpen D₁)
      (k₀.restrictOpen D₁) T) :
    let g₀ := Diffeomorph.pullbackMetricCross (k₀.restrictOpen D₁) a
    k = Diffeomorph.pullbackMetricCross g₀ c := by
  obtain ⟨g', hg', _⟩ := native_disc_marking_pointtransport E i hi h
  have heq : g =ᶠ[𝓝[<] T] g' := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact (hg t ht x v w).trans (hg' t x v w).symm
  refine terminal_identification D O D₁ i
    (SchwarzPotential.contMDiff_real_of_complex hi.1) c a he hg' k k₀ ?_ hl
  intro x v w
  refine (hd x v w).congr' ?_
  filter_upwards [heq] with t ht
  rw [ht]

end MMPCheck
end
