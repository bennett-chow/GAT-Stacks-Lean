/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the pulled back volume in ambient coordinates.
-/
import JacobianChart
import LeviLocal

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

set_option maxHeartbeats 700000 in
-- Match the actual projective coordinate ratios in both choices of chart domains.
omit [T2Space N] [SigmaCompactSpace N] in
/-- Use the ambient potentials of the target embedding itself. The
domains on which their positivity holds may be smaller than those
on which the background form was defined. -/
theorem projective_jacobian [CompactSpace N] {σ : Type*} {A : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {M : Scheme.{0}} (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ j, v j ∈ 𝒜 1)
    (m : N → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (a : N → β) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
    (hs : nativeDiscPointSections E m ε) (hp : nativeDiscPointGerms 𝒜 i v hv m ε a P)
    (h : SmoothRiemannianMetric II N) (hk : CanonicalKahlerPotential.IsKahler h)
    (U : N → Set E) (hu : ∀ p, U p ∈ 𝓝 (chartAt E p p)) (γ : Form E N 2) :
    let c := fun p : N => chartAt E p
    let Z := fun p z (l : {l : β // l ≠ a p}) =>
      nativeDiscPatchEval 𝒜 i (m ∘ (c p).symm) (fun y => ε ((c p).symm y))
        (v (a p)) (Away.isLocalizationElem (hv (a p)) (hv l)) z
    nativeDiscPointBackground c U (fun p => P p ∘ Z p) γ →
      AmbientGram E (ambientJacobian h γ) := by
  intro c Z bg
  have hc (p : N) : c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ N ∧ p ∈ (c p).source :=
    ⟨IsManifold.chart_mem_maximalAtlas p, mem_chart_source E p⟩
  obtain ⟨V, ho, he, _⟩ := native_disc_marking_pointambient 𝒜 i v hv m ε a P c hs hc hp
  apply jacobian_chart h hk bg.1
  intro p
  have hd : ∀ᶠ z in 𝓝 (c p p), ContDiffAt ℂ ∞ (Z p) z ∧
      ContDiffAt ℝ ∞ (P p) (Z p z) ∧ ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (Z p z) w := by
    filter_upwards [(ho p).1.eventually_mem (ho p).2.2] with z hz
    have b := native_disc_marking_pointpatch 𝒜 i v hv E m ε hs (c p) (hc p).1
      z ((ho p).2.1 hz) (a p) (he p z hz).1
    exact ⟨contDiffAt_pi.mpr fun l => b.1.2.2 l, (he p z hz).2.1, (he p z hz).2.2.1⟩
  obtain ⟨r, u, H, ch, hf⟩ := levi_local hd
  refine ⟨r, u, H, ch, ?_⟩
  filter_upwards [hf, hu p] with z hz hzu
  exact ⟨hz.1, hz.2.1, fun w => (bg.2.1 p z hzu w).symm.trans (hz.2.2 w)⟩

end MMPCheck
end
