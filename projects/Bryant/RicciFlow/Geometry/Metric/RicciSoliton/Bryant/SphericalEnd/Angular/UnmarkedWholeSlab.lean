/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedWholePatch
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedWholeCover
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.BoundedAxis

/-! # The normalized physical potential on the whole marked cylindrical slab

An ordinary marked smooth metric limit wins a single orientation on an entire
round link. The comparison charts are the same in both the height and speed
conclusions. No convergence of the physical potentials is assumed.
-/

open Set Filter Metric Manifold Function
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
noncomputable section
namespace BryantBlueprint.SphericalEnd

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "J" => 𝓘(ℝ, V)
local notation "JP" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "I₃" => 𝓡 3
local notation "S" => BryantLaw.RoundLink
private local instance : Fact (Module.finrank ℝ BryantLaw.LinkAmbient = 3 + 1) := ⟨by simp⟩

/-- Two distinct stereographic poles are available away from any chosen center. -/
theorem exists_distinct_angular_poles (q : S) : ∃ p p' : S, q ≠ p ∧ q ≠ p' ∧ p ≠ p' := by
  have hinj : Injective (stereographic' 3 q).symm := by
    intro x y h
    apply (stereographic' 3 q).symm.injOn _ _ h <;> simp
  have : Infinite S := Infinite.of_injective _ hinj
  obtain ⟨p, hp⟩ := exists_ne q
  obtain ⟨p', hp'⟩ := ((finite_singleton p).insert q).exists_notMem
  exact ⟨p, p', hp.symm, fun h => hp' (h ▸ Or.inl rfl), fun h => hp' (h ▸ Or.inr rfl)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- A common marked subsequence has one global signed axial height and axial
speed limit on `S³ × [-1,1]`. Spatial convergence is tested by the usual
ordinary Gram jets in angular-product coordinates on the larger open slab. -/
theorem exists_signed_whole_slab_of_metric_charts
    (hs : SteadySolitonEquations g f) (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hc₀ : Tendsto c atTop (𝓝 0))
    (q : S) (k : ℝ) (hk : 0 < k) (β : ℝ → ℝ) (hβ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ β)
    (hfix : EqOn β id (Icc (-3 : ℝ) 3))
    (hdom : ∀ n (θ : S) (z : ℝ), (θ, β z) ∈ (Φ n).source)
    (hg : ∀ (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a), ∀ i j,
      MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
        (fun n => chartGramOnE (spatialChartMetric g (c n) (hc n) (fun z : V => Φ n (a z.1, β z.2))
          (markedCompressedChart_local a ha β hβ (Φ n) (fun z => hdom n (a z.1) z.2))) 0 i j)
        (chartGramOnE (roundPatchMetric k hk a ha) 0 i j)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t, (t = 1 ∨ t = -1) ∧
      TendstoUniformlyOn (fun n => markedSlabHeight f Φ q c (σ n)) (fun z => t * z.2) atTop
        (univ ×ˢ Icc (-1 : ℝ) 1) ∧
      TendstoUniformlyOn (fun n => slabAxisDerivative (markedSlabHeight f Φ q c (σ n)))
        (fun _ => t) atTop (univ ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨p, p', hp, hp', hpp⟩ := exists_distinct_angular_poles q
  obtain ⟨a, b, ha, hb, ha₀, hb₀, r, hr, hcover⟩ := exists_centered_angular_disks q p p' hp hp' hpp
  change ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t, (t = 1 ∨ t = -1) ∧
    SignedSlabConvergence (markedSlabHeight f Φ q c ∘ σ) id univ t
  apply exists_global_signed_slab (F := markedSlabHeight f Φ q c) (x := (0 : E₃)) (y := (0 : E₃))
    (mem_closedBall_self hr.le) (mem_closedBall_self hr.le) (ha₀.trans hb₀.symm) hcover
  · exact signedSlab_of_spatial_metric hs Φ c hc hc₀ a ha q ha₀ β hβ hfix
      (fun n z => hdom n _ _) r hr k hk (hg a ha)
  · intro σ hσ
    exact signedSlab_of_spatial_metric hs (Φ ∘ σ) (c ∘ σ) (fun n => hc (σ n))
      (hc₀.comp hσ.tendsto_atTop) b hb q hb₀ β hβ hfix (fun n z => hdom (σ n) (b z.1) z.2)
      r hr k hk (fun i j => (hg b hb i j).comp_tendsto_atTop hσ.tendsto_atTop)

end BryantBlueprint.SphericalEnd
