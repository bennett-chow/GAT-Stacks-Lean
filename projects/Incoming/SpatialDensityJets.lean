/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialBackgroundJets

/-! # Prescribed density estimates on compact regular patches -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)


open ComplexManifold.PotentialCurrent
open private chart_twist from OriginalKahlerConnectionSources

local notation "Form₂" => DifferentialForm I G 2
local notation "J" => canonicalRealTangentJ (E := E) (M := G)
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open Metric

/-- Use the square root of each thickening as parameter. Its square
stays nonnegative even outside the parameter interval, hence the
logarithms remain smooth near zero on the regular patch. -/
theorem spatial_density_jets (x : G) (b : Frame) (U : Set E) (h : Form₂)
    {ι : Type*} [Fintype ι] (D : ι → Sc) (a : ι → ℝ) (q : Sc)
    (δ : ℕ → ℝ) (l : ℝ) (r : ℕ → Sc) (k : ℕ) :
    SpatialDensityJets x b U h D a q δ l r k := by
  unfold SpatialDensityJets
  rintro c op comp sub hh ph hd pos ⟨w, v, tail⟩
  let P := fun z : ℝ × E =>
    (-l * (w (c.symm z.2) + z.1 ^ 2 * v (c.symm z.2)) + q (c.symm z.2) +
      ∑ i, a i * Real.log (z.1 ^ 2 + D i (c.symm z.2))) + spatialLogVolume x b h z.2
  have sm (f : Sc) (z : E) (hz : z ∈ closure U) :
      ContDiffAt ℝ ∞ (fun p => f (c.symm p)) z := (native_chart_ddc x f z (sub hz)).1
  have log (z : E) (hz : z ∈ closure U) :=
    spatial_reference_jet x b h hh ph z (sub hz)
  refine spatial_uniform_jets U P _ k op comp ?_ ?_ ?_
  · intro t z hz
    have lift (f : Sc) : ContDiffAt ℝ ∞ (fun p : ℝ × E => f (c.symm p.2)) (t,z) :=
      (sm f z hz).comp (t,z) (f := Prod.snd) contDiffAt_snd
    have square : ContDiffAt ℝ ∞ (fun p : ℝ × E => p.1 ^ 2) (t,z) := contDiffAt_fst.pow 2
    refine (((contDiffAt_const.mul ((lift w).add (square.mul (lift v)))).add (lift q)).add
      (ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_)).add
        ((log z hz).comp (t,z) (f := Prod.snd) contDiffAt_snd)
    exact (square.add (lift (D i))).log
      (add_pos_of_nonneg_of_pos (sq_nonneg t) (pos z hz i)).ne'
  · intro j z hz
    refine (((contDiffAt_const.mul (sm (r j) z hz)).add (sm q z hz)).add
      (ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_)).add (log z hz)
    exact (contDiffAt_const.add (sm (D i) z hz)).log (add_pos (hd j).1 (pos z hz i)).ne'
  filter_upwards [tail] with j eq
  refine ⟨Real.sqrt (δ j), ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (hd j).2.le⟩, ?_⟩
  intro z hz
  simp only [P, Real.sq_sqrt (hd j).1.le, eq z hz]


end MMPCheck.Projective
end
