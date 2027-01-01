/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.InteriorBootstrap
import RicciFlow.Analysis.Elliptic.ResolutionCore
import RicciFlow.Analysis.Elliptic.DiskExcess
import RicciFlow.Analysis.Elliptic.InteriorApproximation

/-! # The regular patches used in the resolution limit -/

open Filter Real Set
open scoped Topology

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  {d : ℕ} {C : RegularMassChart X Y d} {V : ℕ → Y → ℝ} {D : I → LeviMean Y} {h U : ℝ}
  {K L : X → Set (Fin d → ℂ)}

/-- Use a single eigensystem on the outer patch both for the interior
PDE estimates and for the disk calculation on the inner patch. -/
def HasResolvedPatches (C : RegularMassChart X Y d) (V : ℕ → Y → ℝ)
    (D : I → LeviMean Y) (h : ℝ) (K L : X → Set (Fin d → ℂ)) : Prop :=
  ∀ x, IsCompact (K x) ∧ Convex ℝ (K x) ∧ (0 : Fin d → ℂ) ∈ interior (K x) ∧
    (C.inclusion ∘ C.chart x) '' K x ∈ 𝓝 (C.inclusion x) ∧ K x ⊆ interior (L x) ∧
    IsCompact (L x) ∧ Convex ℝ (L x) ∧
    ∃ (Ω : Set (Fin d → ℂ)) (g : ℕ → X → Fin d → ℝ) (c : ℝ),
      IsOpen Ω ∧ L x ⊆ Ω ∧ 0 < c ∧
      HasCoreData (fun j => V j ∘ C.inclusion) h g (C.chart x '' Ω) ∧
      (∀ U l b : ℝ, (∀ j z, |C.chartValue x (V j) z| ≤ U) → 0 < l →
        (∀ j, ∀ y ∈ C.chart x '' Ω, ∀ i, g j y i ∈ Icc l b) →
          HasInteriorGain Ω (fun j => C.chartValue x (V j))) ∧
      ∀ i, (D i).carrier ⊆ (C.inclusion ∘ C.chart x) '' K x →
        (D i).HasResolvedDisk V g (C.chart x '' Ω) c

/-- From the zeroth-order bound to the two inputs for taking a
subsequence. Neither the margins nor the bounds have to be global. -/
theorem HasResolvedPatches.estimates (data : C.HasResolvedPatches V D h K L)
    (hh : 0 < h) (bound : ∀ j x, |V j (C.inclusion x)| ≤ U) :
    (∀ x, C.HasInteriorEstimates x V (K x) (L x)) ∧ C.HasPatchMargins D K V := by
  have patch (x : X) : C.HasInteriorEstimates x V (K x) (L x) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ i, (D i).carrier ⊆ (C.inclusion ∘ C.chart x) '' K x →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ContinuousOn (V j) (D i).carrier ∧
          V j (D i).center + a * (D i).scale ≤
            (∫ y, V j y ∂(D i).μ) + (D i).background + ε := by
    obtain ⟨small, convex, inside, covers, room, large, segments, Ω, g, c, op, sub, hc,
      core, pde, disks⟩ := data x
    obtain ⟨l, b, hl, spectrum⟩ := core.elliptic hh bound
    have gain := pde U l b (fun j z => bound j (C.chart x z)) hl spectrum
    exact ⟨⟨small, convex, inside, covers, room, large, segments,
      fun n => gain.bounds op n large sub⟩, l * c, mul_pos hl hc,
      fun i hi => (disks i hi).margin hl spectrum⟩
  exact ⟨fun x => (patch x).1, fun x => (patch x).2⟩

end MeasureTheory.RegularMassChart
