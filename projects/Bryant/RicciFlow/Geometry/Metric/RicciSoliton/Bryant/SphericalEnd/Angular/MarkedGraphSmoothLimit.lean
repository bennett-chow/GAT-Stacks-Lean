/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedMarkedCylinder
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.MarkedLevelGraphs

/-! # Smooth convergence of physically selected exact level spheres on finite marked collars -/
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


private theorem mapCInf_of_subsequences {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} {u : ℕ → E → F} {v : E → F}
    (h : ∀ κ : ℕ → ℕ, StrictMono κ → ∃ σ : ℕ → ℕ, StrictMono σ ∧
      MapCInfConvergenceOnCompacts D (fun n => u (κ (σ n))) v) :
    MapCInfConvergenceOnCompacts D u v := by
  intro K hK hKU p ε hε
  apply eventually_atTop.mp
  by_contra hb
  obtain ⟨κ, hκ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hb)
  obtain ⟨σ, _, hσ⟩ := h κ hκ
  obtain ⟨N, hN⟩ := hσ K hK hKU p ε hε
  exact hbad (σ N) (hN N le_rfl)

private theorem simple_axial_root (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (p : E₃) :
    (partialFDeriv₂ (fun z : V => ε*z.2) p 0).IsInvertible := by
  rcases hε with rfl | rfl
  · simp only [one_mul]
    rw [partialFDeriv₂_eq differentiableAt_snd (hasFDerivAt_id (0 : ℝ))]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  · simp only [neg_one_mul]
    rw [partialFDeriv₂_eq differentiableAt_snd.neg (hasFDerivAt_id (0 : ℝ)).neg]
    exact ⟨(LinearIsometryEquiv.neg ℝ (E := ℝ)).toContinuousLinearEquiv, rfl⟩

/-- Any exact section selected in the original marking converges to the zero
section in every spatial derivative in a centered angular coordinate. This
holds for the full sequence even when its axial signs change. -/
theorem marked_graph_smooth_limit
    (hs : SteadySolitonEquations g f) (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hc₀ : Tendsto c atTop (𝓝 0))
    (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a) (q : S) (hq : a 0 = q)
    (β : ℝ → ℝ) (hβ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ β) (hfix : EqOn β id (Icc (-3 : ℝ) 3))
    (hdom : ∀ n (z : V), (a z.1, β z.2) ∈ (Φ n).source) (r : ℝ) (hr : 0 < r)
    (k : ℝ) (hk : 0 < k)
    (hg : ∀ i j, MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
      (fun n => markedProductGram g (Φ n) (c n) a i j)
      (chartGramOnE (roundPatchMetric k hk a ha) 0 i j))
    (h : ℕ → S → ℝ)
    (hreg : ∀ᶠ n in atTop, IsRegularSphericalLevelGraph g f (Φ n) (f (Φ n (q, 0))) (h n)) :
    MapCInfConvergenceOnCompacts (Metric.ball (0 : E₃) r) (fun n p => h n (a p)) (fun _ => 0) := by
  let A := Metric.ball (0 : E₃) r
  let D := A ×ˢ Ioo (-1 : ℝ) 1
  have hA : IsOpen A := Metric.isOpen_ball
  have hD : IsOpen D := hA.prod isOpen_Ioo
  have hsub : D ⊆ interior ((Metric.closedBall (0 : E₃) (r+1)) ×ˢ Icc (-2 : ℝ) 2) := by
    intro z hz
    rw [interior_prod_eq]
    refine ⟨interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.ball_subset_ball (le_of_lt (lt_add_one r)) hz.1), ?_⟩
    rw [interior_Icc]
    exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  apply mapCInf_of_subsequences
  intro κ hκ
  obtain ⟨σ, hσ, t, ht, hlim, hsm⟩ := exists_smooth_signed_patch_of_spatial_metric hs
    (Φ ∘ κ) (c ∘ κ) (fun n => hc _) (hc₀.comp hκ.tendsto_atTop) a ha q hq β hβ hfix
    (fun n z => hdom (κ n) z) r hr k hk (fun i j =>
      ((hg i j).comp_tendsto_atTop hκ.tendsto_atTop).congr (isOpen_univ.prod isOpen_Ioo)
        (fun n => markedCompressedChart_gram_eq a ha β hβ hfix (Φ (κ n)) (hdom _) _ (hc _) i j)
        (fun _ _ => rfl))
  refine ⟨σ, hσ, ?_⟩
  apply MapCInfConvergenceOnCompacts.implicit_branch_of_unique (D := D) hD hA
    (Eventually.of_forall fun n => (hsm n).mono hsub) (fun K hK hKD => hlim K hK (hKD.trans hsub))
    (contDiffOn_const.mul contDiffOn_snd) contDiffOn_const (fun p hp => ⟨hp, by norm_num⟩)
    (fun _ _ => mul_zero _) (fun p _ => simple_axial_root t ht p)
  filter_upwards [(hκ.comp hσ).tendsto_atTop.eventually hreg] with n hn
  intro p _ z hz hzero
  change c (κ (σ n)) * (f (Φ (κ (σ n)) (a p,z)) - f (Φ (κ (σ n)) (q,0))) = 0 at hzero
  exact (hn.2.2.2.2.2 (a p) z hz.2).mp
    (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (hc _).ne'))

end BryantBlueprint.SphericalEnd
