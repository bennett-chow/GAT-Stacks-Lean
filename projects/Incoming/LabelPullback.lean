/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the pulled back projective metric.
-/
import FullLabelVolume
import ResolutionCover
import TargetEvaluation
import OpenGram

/-! # The two metrics from one set of local potentials -/

noncomputable section
open Bundle Filter Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology
open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri
open private bc_transport from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbc

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E U V Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace Z]
    [ChartedSpace E U] [ChartedSpace E V] [ChartedSpace E Z]
    [IsManifold 𝓘(ℂ, E) ∞ U] [IsManifold 𝓘(ℂ, E) ∞ V] [IsManifold 𝓘(ℂ, E) ∞ Z]
    [T2Space V] [T2Space Z]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

/-- Use the same scalar potential at the common center. The two holomorphic
maps may land in different regular manifolds. -/
theorem label_pullback (W : TopologicalSpace.Opens U)
    (i : U → V) (hi : ContMDiff IC IC ∞ i)
    (j : W → Z) (hj : ContMDiff IC IC ∞ j)
    {H : V → V → ℝ} {K : Z → Z → ℝ} {B : Form E V 2} {C : Form E Z 2}
    (hB : nativeDiscPointModel H B) (hC : nativeDiscPointModel K C)
    (he : ∀ x y : W, H (i x) (i y) = K (j x) (j y))
    (g : SmoothRiemannianMetric II W) (h : SmoothRiemannianMetric II Z)
    (hg : ∀ x v w, g.inner x v w =
      pullback (Subtype.val : W → U) contMDiff_subtype_val
        (pullback i (SchwarzPotential.contMDiff_real_of_complex hi) B)
          x ![v, canonicalRealTangentJ x w])
    (hh : ∀ x v w, h.inner x v w = C x ![v, canonicalRealTangentJ x w]) :
    nativeDiscPointIsometry g h j := by
  let d := (Subtype.val : W → U)
  have hd : ContMDiff IC IC ∞ d := contMDiff_subtype_val
  have hc := hi.comp hd
  intro x v w
  have eq : K (j x) ∘ j = H (i x) ∘ (i ∘ d) := funext fun y => (he x y).symm
  have hpair (a b : TangentSpace II x) :
      pullback (i ∘ d) (SchwarzPotential.contMDiff_real_of_complex hc) B x ![a, b] =
        pullback j (SchwarzPotential.contMDiff_real_of_complex hj) C x ![a, b] := by
    obtain ⟨hs, ha⟩ := hB.2 (i x)
    obtain ⟨ht, hb⟩ := hC.2 (j x)
    rw [pluri_pair, pluri_pair, Function.comp_apply, ha, hb]
    exact (bc_transport (i ∘ d) hc x _ _ hs EventuallyEq.rfl a b).trans
      (bc_transport j hj x _ _ ht (EventuallyEq.of_eq eq) a b).symm
  have H₀ := hpair v (canonicalRealTangentJ x w)
  rw [pullback_comp d (SchwarzPotential.contMDiff_real_of_complex hd) i
      (SchwarzPotential.contMDiff_real_of_complex hi), pluri_pair j,
      canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x)] at H₀
  rw [hg, hh]
  exact H₀

end MMPCheck
end
