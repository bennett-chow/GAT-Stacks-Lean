/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of a full resolution open with the regular model.
-/
import PositivePullback
import PrecomposeLift


noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    [ChartedSpace E S] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ S] [IsManifold 𝓘(ℂ, E) ∞ V]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

open DifferentialGeometry.Integral.Measure
variable [T2Space S] [T2Space V] [SigmaCompactSpace S] [SigmaCompactSpace V]

private local instance : MeasurableSpace S := borel S
private local instance : BorelSpace S := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

open DifferentialGeometry.Geometry.Riemannian

variable {B : Type} [TopologicalSpace B] [ChartedSpace E B]
    [ConnectedSpace S] [ConnectedSpace V]

set_option maxHeartbeats 900000 in
-- This compares the induced real structures of both complex manifolds, including volume.
/-- The resolution lift pulls the proper scalar solution back to the
full common open. The intrinsic distance there is exactly the distance
on the original regular locus. Both measures use this same lift. -/
theorem resolution_positive (c : S ≃ₘ⟮IC, IC⟯ B) (k : B → V)
    (hk : nativeDiscPointForward E k) (hp : nativeDiscPrincipalRange E (range k))
    {L : ℝ} {A χ : DifferentialForm II V 2} {μ : Measure V}
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {h : ℝ → SmoothRiemannianMetric II V}
    (sol : PositiveSolution L A χ μ φ h) :
    let j := k ∘ c
    let cj := SchwarzPotential.contMDiff_real_of_complex (hk.1.comp c.contMDiff)
    let f := fun t => (⟨φ t ∘ j, (φ t).contMDiff.comp cj⟩ : C^∞⟮II, S; ℝ⟯)
    ∃ g : ℝ → SmoothRiemannianMetric II S, nativeDiscPointTransport j h g ∧
      PositiveSolution L (pullback j cj A) (pullback j cj χ) (μ.comap j) f g ∧
      (∀ t x y, riemannianEDistOf (g t) x y = riemannianEDistOf (h t) (j x) (j y)) ∧
      ∀ t, MeasurePreserving j (riemannianVolumeMeasure II S (g t))
        (riemannianVolumeMeasure II V (h t)) := by
  intro j cj f
  obtain ⟨hj, hi, hr⟩ := precompose_lift c k hk hp
  obtain ⟨g, ⟨hm, hv⟩, -⟩ := label_transport j hj hi hr h
  refine ⟨g, hm, positive_pullback j hj.1 sol hm
    (fun t => ⟨(hv t).2.2.1, (hv t).2.2.2.1⟩), ?_, fun t => (hv t).2.2.2.1⟩
  intro t x y
  exact ((hv t).1 x y).symm

end MMPCheck
end
