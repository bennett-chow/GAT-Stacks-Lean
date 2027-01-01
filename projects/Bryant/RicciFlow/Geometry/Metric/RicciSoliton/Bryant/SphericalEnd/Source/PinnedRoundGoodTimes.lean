/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundTransport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundBasis

/-! # One good time set for all cross distances between two round markings -/
noncomputable section
open Set Filter MeasureTheory Asymptotics Topology
open DifferentialGeometry
open scoped Topology Asymptotics
namespace BryantBlueprint.SphericalEnd

/-- Pointwise inversion of the finite grid at a simultaneous time of
differentiability. This also applies when only truncated distances are
controlled on the full slab. -/
theorem roundGrid_pair_displacement_of_differentiableWithinAt
    (X Y : Module.Basis (Fin 4) ℝ (Euc 4)) (x y : Fin 4 → RoundLink)
    (hx : ∀ i, (x i : Euc 4) = X i) (hy : ∀ j, (y j : Euc 4) = Y j)
    (u v : Fin 2 → ℝ) (huv : u 0 ≠ u 1) (hvv : v 0 ≠ v 1)
    (A : ℝ → Euc 4 →L[ℝ] Euc 4) (w : ℝ → RoundLink → RoundLink)
    (hw : ∀ s y, (w s y : Euc 4) = A s y) (ε c : ℝ → ℝ)
    (t : ℝ → Iio (0 : ℝ)) (S : Set ℝ) {T : ℝ} :
    let L := fun (i j : Fin 4) (k l : Fin 2) s =>
      roundCylinderLength (t s) (x i, u k) (w s (y j), ε s * v l + c s)
    (∀ i j k l, DifferentiableWithinAt ℝ (L i j k l) S T) →
    DifferentiableWithinAt ℝ (fun s => (t s : ℝ)) S T →
    ∀ (p q : RoundLink) (a b : ℝ),
      (fun s => roundCylinderLength (t s) (p, a) (w s q, ε s * b + c s) -
        roundCylinderLength (t T) (p, a) (w T q, ε T * b + c T)) =O[𝓝[S] T] (fun s => s - T) := by
  intro L hT ht
  have hz (l : Fin 2) : DifferentiableWithinAt ℝ (fun s => ε s * v l + c s) S T :=
    roundGrid_differentiableWithinAt_axial t (fun _ => x 0) (fun s => w s (y 0))
      _ huv ((hT 0 0 0 l).pow 2) ((hT 0 0 1 l).pow 2)
  obtain ⟨hε,hc⟩ := differentiableWithinAt_affine_placement hvv (hz 0) (hz 1)
  have hA := roundGrid_operator_displacement X Y x y hx hy A (fun s j => w s (y j))
    (fun s j => hw s (y j)) t (fun _ => u 0) _ ht (differentiableWithinAt_const _)
    (hz 0) (fun i j => (hT i j 0 0).pow 2)
  intro p q a b
  exact linear_roundCylinderLength_displacement t p q A (fun s => w s q) (fun s => hw s q)
    a _ ht ((hε.mul_const b).add hc) hA

/-- On a measurable time set, one-sided linear bounds on the 64 distances
between two fixed local grids determine a common full-measure set of times.
At every such time, every pair of points in the relatively marked cylinder has
linear distance displacement, including pairs chosen after the time.

The two local grids need coherent coordinates on their own carriers. Their
relative rotation, reflection and translation can vary without any assumed
continuity, measurability or initial rate. -/
theorem roundGrid_ae_simultaneous_pair_displacement
    (X Y : Module.Basis (Fin 4) ℝ (Euc 4)) (x y : Fin 4 → RoundLink)
    (hx : ∀ i, (x i : Euc 4) = X i) (hy : ∀ j, (y j : Euc 4) = Y j)
    (u v : Fin 2 → ℝ) (huv : u 0 ≠ u 1) (hvv : v 0 ≠ v 1)
    (A : ℝ → Euc 4 →L[ℝ] Euc 4) (w : ℝ → RoundLink → RoundLink)
    (hw : ∀ s y, (w s y : Euc 4) = A s y) (ε c : ℝ → ℝ)
    (t : ℝ → Iio (0 : ℝ)) (S : Set ℝ) (hS : MeasurableSet S) :
    let L := fun (i j : Fin 4) (k l : Fin 2) s =>
      roundCylinderLength (t s) (x i, u k) (w s (y j), ε s * v l + c s)
    (∀ i j k l, ∃ C : ℝ, ∀ s ∈ S, ∀ T ∈ S, s ≤ T →
      L i j k l s ≤ L i j k l T + C * (T - s)) →
    ∀ᵐ T ∂volume.restrict S, DifferentiableWithinAt ℝ (fun s => (t s : ℝ)) S T →
      ∀ (p q : RoundLink) (a b : ℝ),
      (fun s => roundCylinderLength (t s) (p, a) (w s q, ε s * b + c s) -
        roundCylinderLength (t T) (p, a) (w T q, ε T * b + c T)) =O[𝓝[S] T] (fun s => s - T) := by
  intro L hL
  have hgood : ∀ᵐ T ∂volume.restrict S, ∀ i j k l,
      DifferentiableWithinAt ℝ (L i j k l) S T := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k =>
      ae_all_iff.mpr fun l => ?_
    obtain ⟨C,hC⟩ := hL i j k l
    exact ae_differentiableWithinAt_of_backward_linear_distortion _ hS C hC
  filter_upwards [hgood] with T hT
  exact roundGrid_pair_displacement_of_differentiableWithinAt
    X Y x y hx hy u v huv hvv A w hw ε c t S hT

end BryantBlueprint.SphericalEnd
