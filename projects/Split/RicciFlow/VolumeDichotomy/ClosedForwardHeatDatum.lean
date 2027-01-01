/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.TransportScalarJets

/-! # Fixed compact data on the prescribed closed comparison slices -/
noncomputable section
open Set Filter Function DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]

/-- The original datum, transplanted through the assigned embedding and zero
extended across the boundary of its actual image. -/
def closedForwardDatum (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    (φ : M → ℝ) : N → ℝ := transportedScalar Φ (fun _ => φ) 0

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N] in
/-- Transplantation of a static datum is static at every time. -/
theorem closedForwardDatum_eq (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    (φ : M → ℝ) (t : ℝ) : closedForwardDatum Φ φ = transportedScalar Φ (fun _ => φ) t := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] in
/-- Compact support inside the comparison source proves genuine global
smoothness of the closed datum; no extension regularity is assumed. -/
theorem closedForwardDatum_contMDiff
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    {C : Set M} (hC : IsCompact C) (hCs : C ⊆ Φ.source)
    (hzero : ∀ x ∉ C, φ x = 0) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (closedForwardDatum Φ φ) := by
  have hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (uncurry (fun _ : ℝ => φ)) (univ ×ˢ univ) :=
    (hφ.comp contMDiff_snd).contMDiffOn
  have hh := transportedScalar_contMDiffOn Φ (fun _ => φ) hC hCs hv
    (fun _ _ x hx => hzero x hx)
  have hj : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (uncurry (transportedScalar Φ (fun _ => φ))) :=
    contMDiffOn_univ.mp (by simpa only [univ_prod_univ] using hh)
  exact hj.comp (contMDiff_const.prodMk contMDiff_id)

end RicciFlow.VolumeDichotomy
