/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import ReferenceChange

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

open private comap_density from VolumePullback

/-- First read the measure at a single proper time on the outgoing
regular model. Then pull it back and change to the incoming reference.
All measure identities and both curvature slots use the given lift. -/
theorem outgoing_weight (j : N → V) (hj : nativeDiscPointForward E j)
    (mj : MeasurableEmbedding j)
    (h : SmoothRiemannianMetric II N) (hh : CanonicalKahlerPotential.IsKahler h)
    (B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    {T τ : ℝ} (ht : τ ∈ Ioo 0 T) {μ : Measure V} {A χ : Form E V 2}
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II V}
    (hs : DensitySlope μ B χ) (sol : PositiveSolution T A χ μ φ g)
    (hg : CanonicalKahlerPotential.IsKahler (g τ))
    (q : SmoothRiemannianMetric II N) (hq : CanonicalKahlerPotential.IsKahler q)
    (hm : nativeDiscPointIsometry q (g τ) j)
    (hv : MeasurePreserving j (riemannianVolumeMeasure II N q)
      (riemannianVolumeMeasure II V (g τ))) :
    let cj := SchwarzPotential.contMDiff_real_of_complex hj.1
    let σ := DifferentialForm.pullback j cj χ
    ∃ p : N → ℝ, Continuous p ∧ (∀ x, 0 < p x) ∧ μ.comap j = adaptedVolume h p ∧
      ∃ hl : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (p x)),
      ∀ (x : N) (v w : TangentSpace II x),
        ((-(1 / 2 : ℝ)) • σ + manifoldDdc J _ hl) x ![v, w] = ricciFormAt h x v w := by
  intro cj σ
  obtain ⟨R, cr, pr, hr⟩ := curve_measure_ratio g μ (fun t => φ t) ht sol.1 (sol.2.2.2 τ ht)
  rw [hr] at hs
  obtain ⟨lr, he⟩ := chart_slope B _ cr pr hs
  have hc := weight_curvature _ hg R lr χ he
  have hpull : μ.comap j = adaptedVolume q (R ∘ j) := by
    rw [hr]
    unfold adaptedVolume
    rw [comap_density mj, ← hv.map_eq, mj.comap_map]
    rfl
  have hq' := lift_curvature j hj _ q hm R lr χ hc
  obtain ⟨cp, pp, hp, hu⟩ := reference_change h q hh hq (R ∘ j) (fun x => pr (j x))
    (lr.comp cj) σ hq'
  exact ⟨_, cp, pp, hpull.trans hp, hu⟩

end MMPCheck
end
