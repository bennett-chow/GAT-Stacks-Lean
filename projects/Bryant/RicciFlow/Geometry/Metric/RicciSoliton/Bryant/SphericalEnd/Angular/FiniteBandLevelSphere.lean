/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.MarkedGraphSmoothLimit

/-! # Physical exact level spheres from a single finite strong cylinder band -/
open Set Filter Metric Manifold Function
open DifferentialGeometry.Analysis
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
noncomputable section
namespace BryantBlueprint.SphericalEnd

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "J" => 𝓘(ℝ, V)
local notation "JP" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "I₃" => 𝓡 3
local notation "S" => BryantLaw.RoundLink
local notation "Idx" => Fin (Module.finrank ℝ V)
private local instance : Fact (Module.finrank ℝ BryantLaw.LinkAmbient = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}



/-- A universal finite band suffices to produce whole embedded regular sections
of the original soliton potential. The same sequence of their angular graphs
converges smoothly in every centered chart, on all compact subsets. -/
theorem exists_smooth_level_spheres_of_finite_band :
    ∃ B : ℝ, 3 < B ∧ ∀ (_ : SteadySolitonEquations g f)
      (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞)
      (_ : ∀ᶠ n in atTop, univ ×ˢ Icc (-B) B ⊆ (Φ n).source)
      (c : ℕ → ℝ) (_ : ∀ n, 0 < c n) (_ : Tendsto c atTop (𝓝 0))
      (q : S) (k : ℝ) (hk : 0 < k),
      (∀ (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a), ∀ i j,
        MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
          (fun n => markedProductGram g (Φ n) (c n) a i j)
          (chartGramOnE (roundPatchMetric k hk a ha) 0 i j)) →
      ∃ (σ : ℕ → ℕ) (h : ℕ → S → ℝ), StrictMono σ ∧
        (∀ n, IsRegularSphericalLevelGraph g f (Φ (σ n)) (f (Φ (σ n) (q, 0))) (h n)) ∧
        ∀ (a : E₃ → S), IsLocalDiffeomorph I₃ I₃ ∞ a → a 0 = q →
          MapCInfConvergenceOnCompacts univ (fun n p => h n (a p)) (fun _ => 0) := by
  obtain ⟨B, β, hB, hβ, hfix, hβB⟩ := BryantBlueprint.exists_bounded_axial_reparametrization 3
    (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro hs Φ hsrc c hc hzero q k hk hg
  obtain ⟨σ, hσ, t, ht, hval, haxis⟩ := exists_signed_heights_of_bounded_marking hs
    Φ β hβ hfix hβB hsrc c hc hzero q k hk hg
  have hsrc' := hσ.tendsto_atTop.eventually hsrc
  obtain ⟨h, hgraph, _⟩ := exists_marked_regular_graphs_of_uniform_height g f
    (Φ ∘ σ) (fun n => f (Φ (σ n) (q, 0))) (c ∘ σ) (.of_forall fun n => hc _)
    (hsrc'.mono fun n hn θ z hz => hn
      ⟨mem_univ _, by constructor <;> linarith [hz.1, hz.2]⟩) ht hval haxis
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hgraph.and hsrc')
  let ρ (n : ℕ) := σ (n+N)
  have hρ : StrictMono ρ := hσ.comp fun i j h => Nat.add_lt_add_right h N
  let h' (n : ℕ) := h (n+N)
  have hg' (n : ℕ) : IsRegularSphericalLevelGraph g f (Φ (ρ n)) (f (Φ (ρ n) (q, 0))) (h' n) :=
    (hN (n+N) (Nat.le_add_left ..)).1
  refine ⟨ρ, h', hρ, hg', ?_⟩
  intro a ha hq K hK _ p
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 (0 : E₃)
  apply marked_graph_smooth_limit hs (Φ ∘ ρ) (c ∘ ρ) (fun n => hc _)
    (hzero.comp hρ.tendsto_atTop) a ha q hq β hβ hfix (fun n z =>
      (hN (n+N) (Nat.le_add_left ..)).2
        ⟨mem_univ _, abs_le.mp (hβB z.2).le⟩) r hr k hk
    (fun i j => (hg a ha i j).comp_tendsto_atTop hρ.tendsto_atTop) h' (.of_forall hg') K hK hKr p

end BryantBlueprint.SphericalEnd
