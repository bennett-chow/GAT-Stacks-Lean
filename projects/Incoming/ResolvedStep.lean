/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ComponentIntersection

/-! # From component charts to the compact step -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮I, G; ℝ⟯

/-- All compact steps now use one complex-oriented real basis. There is
no intersection, vanishing integral or curvature error field in the
input beyond the ordinary section law and the adapted local charts. -/
theorem resolved_step {ι : Type*} (d : ℕ) (h : SmoothRiemannianMetric I G)
    (A : Form E G 2) (t : ι → Sc) (χ : ι → Form E G 2) (δ : ℕ → ℝ)
    (g : ℕ → SmoothRiemannianMetric I G) (u : ℕ → Sc) (M : ℝ) :
    ResolvedStep d h A t χ δ g u M := by
  intro hd kh closed laws charts small lim kg bd form
  let U : Module.Basis (Fin (d+2)) ℂ E := Module.finBasisOfFinrankEq ℂ E hd
  let b := complexRealBasis U
  let e : (d + 2) * 2 = 2 * (d + 2) := by omega
  have pair : IsComplexPairedBasis (b.reindex (finCongr e)) := by
    intro i
    change (complexRealBasis U).reindex (finCongr e)
        ⟨2 * i.val + 1, by omega⟩ =
      Complex.I • (complexRealBasis U).reindex (finCongr e)
        ⟨2 * i.val, by omega⟩
    rw [PositiveCone.reindex_complexRealBasis_apply_val U e _ i 1
      (by change 2 * i.val + 1 = 1 + 2 * i.val; omega),
      PositiveCone.reindex_complexRealBasis_apply_val U e _ i 0
      (by change 2 * i.val = 0 + 2 * i.val; omega)]
    simp
  have each (i : ι) := component_intersection (d := d) b h A (χ i) (t i) hd
    (isComplexOriented_complexRealBasis U) kh closed (laws i) (charts i)
  exact ⟨b.reindex (finCongr e), hd, pair, kh, closed, laws, fun i => (each i).1,
    fun i => (each i).2, small, lim, kg, bd, form⟩

end MMPCheck.Projective
end
