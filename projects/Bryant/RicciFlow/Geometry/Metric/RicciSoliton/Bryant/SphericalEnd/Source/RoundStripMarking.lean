/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChart
import RicciFlow.Bamler.Spacetime.MyersSteenrodLocal
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PointedLimits
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! # Smooth marking of an entire round slice in a synchronous flow chart

The supplied slice map identifies distances only locally in the chart manifold.
Local Myers–Steenrod and bijectivity give the global smooth marking with its
prescribed values at every point. No completeness of the chart is needed.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry Bamler
open RicciFlow.Geometry
open scoped Manifold Topology ContDiff
namespace BryantBlueprint.SphericalEnd
private abbrev J := (𝓡 3).prod 𝓘(ℝ, ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩
private local instance : NeZero (Module.finrank ℝ (Euc 3 × ℝ)) := ⟨by simp [Euc]⟩

/-- The global marking agrees with the given metric-space identification at every
point of the regular chart and identifies the actual smooth metric tensors. -/
theorem exists_round_diffeomorph_of_bijective_chart_slice
    {A : Set ℝ} {F : MetricFlow A} (φ : F.RegularChart) (hfour : φ.dim = 4)
    (s : φ.times) (hs : (s : ℝ) < 0) (hφ : Function.Bijective (φ.slice s))
    (e : F.Slice ⟨s, φ.times_subset s.2⟩ ≃ RoundCylinder)
    (he : ∀ x y, edist x y = cylinderSliceEDist ⟨s, hs⟩ (e x) (e y)) :
    ∃ Φ : φ.Carrier ≃ₘ⟮𝓡 φ.dim, J⟯ RoundCylinder,
      (∀ x, Φ x = e (φ.slice s x)) ∧
        φ.metric s = Diffeomorph.pullbackMetricCross (cylinderSliceMetric ⟨s, hs⟩) Φ := by
  let f : φ.Carrier → RoundCylinder := e ∘ φ.slice s
  let : NeZero (Module.finrank ℝ (Euc φ.dim)) := ⟨by simp [hfour,Euc]⟩
  have hrank : Module.finrank ℝ (Euc φ.dim) = Module.finrank ℝ (Euc 3 × ℝ) := by simp [hfour,Euc]
  have hloc : ∀ x ∈ (univ : Set φ.Carrier), ∃ V ∈ 𝓝 x, ∀ a ∈ V, ∀ b ∈ V,
      riemannianEDistOf (cylinderSliceMetric ⟨s, hs⟩) (f a) (f b) =
        riemannianEDistOf (φ.metric s) a b := by
    intro x _
    obtain ⟨V,hV,hg⟩ := φ.localIsometry s x
    exact ⟨V,hV,fun a ha b hb => (he _ _).symm.trans (hg a ha b hb)⟩
  have hD := isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
    (isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq (φ.metric s)
      (cylinderSliceMetric ⟨s, hs⟩) hrank isOpen_univ hloc)
  let Φ := hD.diffeomorphOfBijective (e.bijective.comp hφ)
  refine ⟨Φ,fun _ => rfl,?_⟩
  ext x v w
  rw [Diffeomorph.pullbackMetricCross_inner]
  exact ((contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq
    (φ.metric s) (cylinderSliceMetric ⟨s, hs⟩) hloc).2 x (mem_univ x) v w).symm

end BryantBlueprint.SphericalEnd
