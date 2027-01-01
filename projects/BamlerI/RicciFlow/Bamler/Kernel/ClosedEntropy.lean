/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactKernel
import RicciFlow.Bamler.Entropy.Signs

/-! # Entropy limits and signs for the constructed closed kernel

These applications take actual geometric data and select the kernel once from
the proved constructor. No kernel-existence or entropy conclusion is an input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff

namespace RicciFlow.Bamler
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The constructed evolving kernel has the canonical pointwise zero-scale
Nash entropy limit, without a Ricci-flow assumption. -/
theorem compactHeatKernel_nashEntropy_tendsto_zero
    (g : ℝ → SmoothRiemannianMetric I M) {a b T : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) (hT : T ∈ Ioc a b) (x : M) :
    let K := compactHeatKernel g hab hg
    Tendsto (fun τ => pointedNashEntropy g K (T - τ) T x)
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) (𝓝 0) :=
  tendsto_pointedNashEntropy_zero (isEvolvingHeatKernel_compactHeatKernel g hab hg) hg hT x

/-- The actual constructed Ricci-flow kernel satisfies `W ≤ N ≤ 0` and the
nonpositive within-scale derivative, including the earliest-time face. -/
theorem compactHeatKernel_entropy_signs {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T τ : ℝ} (hab : a < b) (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hcarrier : Icc a T ⊆ D.carrier) (hreg : Ioo a T ⊆ D.regular)
    (hTb : T ≤ b) (hτ : τ ∈ Ioc 0 (T - a)) (x : M) :
    let K := compactHeatKernel S.family.metric hab hg
    densityWEntropy (S.family.metric (T - τ)) τ (fun y => K x T y (T - τ)) ≤
        pointedNashEntropy S.family.metric K (T - τ) T x ∧
      pointedNashEntropy S.family.metric K (T - τ) T x ≤ 0 ∧
      derivWithin (fun r => pointedNashEntropy S.family.metric K (T - r) T x)
        (Ioc 0 (T - a)) τ ≤ 0 := by
  have hK := isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg
  exact ⟨pointedWEntropy_le_nashEntropy S hS hK hg hTb hreg hcarrier hτ x,
    pointedNashEntropy_nonpos S hS hK hg hTb hreg hcarrier hτ x,
    pointedNashEntropy_derivWithin_nonpos S hS hK hg hTb hreg hcarrier hτ x⟩

/-- The zero-scale extension of constructed Nash entropy is continuous and
antitone on the whole closed physical scale interval. -/
theorem compactHeatKernel_nashEntropy_continuous_antitone {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T : ℝ} (hab : a < b) (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hcarrier : Icc a T ⊆ D.carrier) (hreg : Ioo a T ⊆ D.regular)
    (hT : T ∈ Ioc a b) (x : M) :
    let K := compactHeatKernel S.family.metric hab hg
    let N := Function.update (fun τ => pointedNashEntropy S.family.metric K (T - τ) T x) 0 0
    ContinuousOn N (Icc 0 (T - a)) ∧ AntitoneOn N (Icc 0 (T - a)) := by
  have hK := isEvolvingHeatKernel_compactHeatKernel S.family.metric hab hg
  exact ⟨continuousOn_update_pointedNashEntropy hK hg hT x,
    antitoneOn_update_pointedNashEntropy S hS hK hg hT.2 hreg hcarrier x⟩

end RicciFlow.Bamler
