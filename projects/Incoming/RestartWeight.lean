/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import MatchedCurvature

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} {N : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


variable {V : Type} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

open DifferentialGeometry.DifferentialForm (pullback)
variable [ConnectedSpace N] [ConnectedSpace V]

set_option maxHeartbeats 1000000 in
-- Identify the Kähler pullback, measure and slope in the same complex atlas.
/-- The prescribed solution determines the reference density on the
common open. The open lift preserves volume on the full regular model. -/
theorem restart_weight (j : N → V) (hj : nativeDiscPointForward E j)
    (hr : nativeDiscPrincipalRange E (range j))
    (h : SmoothRiemannianMetric II N) (hh : CanonicalKahlerPotential.IsKahler h)
    (B : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    {T : ℝ} (hT : 0 < T) {μ : Measure V} {A χ : Form E V 2}
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II V}
    (hs : DensitySlope μ B χ) (sol : PositiveSolution T A χ μ φ g)
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) :
    let cj := SchwarzPotential.contMDiff_real_of_complex hj.1
    let σ := pullback j cj χ
    let F := fun t => (⟨φ t ∘ j, (φ t).contMDiff.comp cj⟩ : C^∞⟮II, N; ℝ⟯)
    ∃ p : N → ℝ, Continuous p ∧ (∀ x, 0 < p x) ∧ μ.comap j = adaptedVolume h p ∧
      (∀ q : N → ℝ, Continuous q → (∀ x, 0 < q x) → μ.comap j = adaptedVolume h q → q = p) ∧
      ∃ hl : ContMDiff II 𝓘(ℝ) ∞ (fun x => Real.log (p x)),
      (∀ (x : N) (v w : TangentSpace II x),
        ((-(1 / 2 : ℝ)) • σ + manifoldDdc J _ hl) x ![v, w] = ricciFormAt h x v w) ∧
      ∃ q : ℝ → SmoothRiemannianMetric II N, nativeDiscPointTransport j g q ∧
        (∀ t, MeasurePreserving j (riemannianVolumeMeasure II N (q t))
          (riemannianVolumeMeasure II V (g t))) ∧
        PositiveSolution T (pullback j cj A) σ (adaptedVolume h p) F q := by
  intro cj σ F
  have inj : Function.Injective j := by
    obtain ⟨-, _, e, -, he⟩ := hj
    intro x y hxy
    exact e.injective (Subtype.ext ((he x).trans (hxy.trans (he y).symm)))
  obtain ⟨q, ⟨hq, hqv⟩, -⟩ := label_transport j hj inj hr g
  have hv := fun t => (hqv t).2.2.2.1
  have ht : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  have hk := (resolution_kahler j hj.1 sol hg hq _ ht).1
  obtain ⟨p, cp, hp, he, hl, hcurv⟩ := outgoing_weight j hj (hqv (T / 2)).2.2.1 h hh B ht
    hs sol (hg _ ht) _ hk (hq _) (hv _)
  refine ⟨p, cp, hp, he, fun r cr pr he' => unique_weight h r p cr cp pr hp (he'.symm.trans he),
    hl, hcurv, q, hq, hv, ?_⟩
  rw [← he]
  exact positive_pullback j hj.1 sol hq (fun t => ⟨(hqv t).2.2.1, hv t⟩)

end MMPCheck
end
