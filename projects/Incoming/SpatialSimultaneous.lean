/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialIteratedBound

/-! # One extraction for every chart of a finite atlas -/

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

open scoped Matrix.Norms.Elementwise
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

local notation "Met" => SmoothRiemannianMetric I G

open DifferentialGeometry.CheegerGromovCompactness

/-- After each extraction, retain all earlier smooth convergence
statements by restriction to the new subsequence. -/
theorem spatial_simultaneous {N : ℕ} (U : Fin N → Set E) (F : Fin N → ℕ → E → ℝ) :
    SpatialSimultaneous U F := by
  classical
  intro op reg bound
  have step (s : Finset (Fin N)) :
      ∃ (φ : ℕ → ℕ) (f : Fin N → E → ℝ), StrictMono φ ∧
        ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) (U i) ∧
          MapCInfConvergenceOnCompacts (U i) (fun j => F i (φ j)) (f i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,0,strictMono_id,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨φ,f,hφ,conv⟩ := ih
      obtain ⟨ψ,g,hψ,sg,cg⟩ := exists_cInf_subseq_on_of_eventually_bdd (op i)
        (fun j => F i (φ j)) (fun _ => reg i _) (by
          intro k K _ sub
          obtain ⟨C,hC,jet⟩ := bound i k
          refine ⟨C,?_⟩
          filter_upwards [hφ.tendsto_atTop.eventually jet] with j hj
          exact fun y hy => spatial_iterated_bound (U i) k C (op i) hC _ hj y (sub hy))
      refine ⟨φ ∘ ψ,Function.update f i g,hφ.comp hψ,?_⟩
      intro a ha
      by_cases eq : a = i
      · subst a
        rw [Function.update_self]
        exact ⟨sg,cg⟩
      · rw [Function.update_of_ne eq]
        obtain ⟨sa,ca⟩ := conv a ((Finset.mem_insert.mp ha).resolve_left eq)
        exact ⟨sa,ca.comp_subseq hψ⟩
  obtain ⟨φ,f,hφ,conv⟩ := step Finset.univ
  exact ⟨φ,f,hφ,fun i => conv i (Finset.mem_univ i)⟩


end MMPCheck.Projective
end
