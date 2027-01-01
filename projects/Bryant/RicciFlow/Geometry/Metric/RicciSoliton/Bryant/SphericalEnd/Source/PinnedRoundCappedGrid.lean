/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundGoodTimes
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedCapped

/-! # Simultaneous round grid inversion from globally capped observations -/
noncomputable section
open Set Filter MeasureTheory Asymptotics Topology
open DifferentialGeometry
open scoped Topology Asymptotics
namespace BryantBlueprint.SphericalEnd

/-- One full-measure choice of times works for all marks, whenever the fixed
finite grid lies in the uncapped range at the selected terminal time. -/
theorem roundGrid_ae_simultaneous_pair_displacement_of_capped
    (X Y : Module.Basis (Fin 4) ℝ (Euc 4)) (x y : Fin 4 → RoundLink)
    (hx : ∀ i, (x i : Euc 4) = X i) (hy : ∀ j, (y j : Euc 4) = Y j)
    (u v : Fin 2 → ℝ) (huv : u 0 ≠ u 1) (hvv : v 0 ≠ v 1)
    (A : ℝ → Euc 4 →L[ℝ] Euc 4) (w : ℝ → RoundLink → RoundLink)
    (hw : ∀ s y, (w s y : Euc 4) = A s y) (ε c : ℝ → ℝ)
    (t : ℝ → Iio (0 : ℝ)) (S : Set ℝ) (hS : MeasurableSet S) (B : ℝ) :
    let L := fun (i j : Fin 4) (k l : Fin 2) s =>
      roundCylinderLength (t s) (x i, u k) (w s (y j), ε s * v l + c s)
    (∀ i j k l, ∃ C : ℝ, ∀ s ∈ S, ∀ T ∈ S, s ≤ T →
      min (L i j k l s) B ≤ min (L i j k l T) B + C * (T - s)) →
    ∀ᵐ T ∂volume.restrict S, (∀ i j k l, L i j k l T < B) →
      DifferentiableWithinAt ℝ (fun s => (t s : ℝ)) S T →
      ∀ (p q : RoundLink) (a b : ℝ),
      (fun s => roundCylinderLength (t s) (p, a) (w s q, ε s * b + c s) -
        roundCylinderLength (t T) (p, a) (w T q, ε T * b + c T)) =O[𝓝[S] T] (fun s => s - T) := by
  intro L hL
  have hgood : ∀ᵐ T ∂volume.restrict S, ∀ i j k l, L i j k l T < B →
      DifferentiableWithinAt ℝ (L i j k l) S T := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
      ae_all_iff.mpr fun l => ?_
    obtain ⟨C,hC⟩ := hL i j k l
    exact ae_differentiableWithinAt_of_capped_distortion _ B C hS hC
  filter_upwards [hgood] with T hT hlt
  exact roundGrid_pair_displacement_of_differentiableWithinAt
    X Y x y hx hy u v huv hvv A w hw ε c t S (fun i j k l => hT i j k l (hlt i j k l))

end BryantBlueprint.SphericalEnd
