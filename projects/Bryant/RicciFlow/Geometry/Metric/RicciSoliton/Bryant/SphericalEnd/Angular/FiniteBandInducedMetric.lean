/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.MarkedGraphMetric

/-! # Uniform intrinsic smooth convergence of the exact compact transverse spheres -/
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




private theorem roundLink_metric_limit_of_centered_patches
    (q : S) (G : ℕ → SmoothRiemannianMetric I₃ S) (R : SmoothRiemannianMetric I₃ S)
    (hg : ∀ a : E₃ → S, IsLocalDiffeomorph I₃ I₃ ∞ a → a 0 = q →
      MapCInfConvergenceOnCompacts univ (fun n => pullbackMetricCoefficients (G n) a)
        (pullbackMetricCoefficients R a)) : MetricCInfConvergenceOnCompacts G R R := by
  classical
  obtain ⟨p, p', hp, hp', hne⟩ := exists_distinct_angular_poles q
  obtain ⟨a, b, ha, hb, haq, hbq, r, _, hcover⟩ := exists_centered_angular_disks q p p' hp hp' hne
  have hcharts (x : S) : ∃ (A : E₃ → S) (y : E₃), IsLocalDiffeomorph I₃ I₃ ∞ A ∧
      A 0 = q ∧ A y = x := by
    rcases hcover x with ⟨y, _, hy⟩ | ⟨y, _, hy⟩
    · exact ⟨a, y, ha, haq, hy⟩
    · exact ⟨b, y, hb, hbq, hy⟩
  choose A y hA hq hxy using hcharts
  choose d hd heq using fun x => hA x (y x)
  let U (x : S) : TopologicalSpace.Opens E₃ := ⟨(d x).source, (d x).open_source⟩
  let j (x : S) (w : U x) := A x w.val
  have hj (x : S) : IsLocalDiffeomorph I₃ I₃ ∞ (j x) :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open (U x) (fun z => hA x z.val)
  have hinj (x : S) : Injective (j x) := by
    intro u v h
    apply Subtype.ext
    exact (d x).injOn u.2 v.2 (((heq x u.2).symm.trans h).trans (heq x v.2))
  apply metricCInfConvergenceOnCompacts_of_pullback_coefficients U j hj hinj
    (fun x => ⟨x, ⟨y x, hd x⟩, hxy x⟩) A (fun _ _ => rfl)
  exact fun x K hK _ => hg (A x) (hA x) (hq x) K hK (subset_univ _)

/-- One finite strong spatial band gives true central compact level spheres
whose induced metrics converge globally in all intrinsic derivatives to the
round link at the specified cylinder scale. -/
theorem exists_intrinsic_level_spheres_of_finite_band :
    ∃ B : ℝ, 3 < B ∧ ∀ (_ : SteadySolitonEquations g f)
      (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞)
      (_ : ∀ᶠ n in atTop, univ ×ˢ Icc (-B) B ⊆ (Φ n).source)
      (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (_ : Tendsto c atTop (𝓝 0))
      (q : S) (k : ℝ) (hk : 0 < k),
      (∀ (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a), ∀ i j,
        MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
          (fun n => markedProductGram g (Φ n) (c n) a i j)
          (chartGramOnE (roundPatchMetric k hk a ha) 0 i j)) →
      ∃ (σ : ℕ → ℕ) (h : ℕ → S → ℝ) (_ : StrictMono σ)
        (hreg : ∀ n, IsRegularSphericalLevelGraph g f (Φ (σ n)) (f (Φ (σ n) (q, 0))) (h n)),
        MetricCInfConvergenceOnCompacts
          (fun n => markedGraphMetric g f (Φ (σ n)) (hreg n) (c (σ n)) (hc _))
          (scaleMetric k hk BryantLaw.roundLinkMetric)
          (scaleMetric k hk BryantLaw.roundLinkMetric) := by
  obtain ⟨B, hB, H⟩ := exists_smooth_level_spheres_of_finite_band (g := g) (f := f)
  obtain ⟨T, β, hT, hβ, hfix, hβT⟩ := BryantBlueprint.exists_bounded_axial_reparametrization 3
    (by norm_num)
  refine ⟨max B T, hB.trans_le (le_max_left ..), ?_⟩
  intro hs Φ hsrc c hc hzero q k hk hgram
  obtain ⟨σ, h, hσ, hreg, hlim⟩ := H hs Φ (hsrc.mono fun n hn =>
    (prod_mono subset_rfl (Icc_subset_Icc (neg_le_neg (le_max_left ..)) (le_max_left ..))).trans hn)
    c hc hzero q k hk hgram
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hσ.tendsto_atTop.eventually hsrc)
  let off := fun n : ℕ => n+N
  have hoff : StrictMono off := fun _ _ u => Nat.add_lt_add_right u N
  let ρ := σ ∘ off
  refine ⟨ρ, h ∘ off, hσ.comp hoff, fun n => hreg (off n), ?_⟩
  apply roundLink_metric_limit_of_centered_patches q
  intro a ha hq
  apply marked_graph_metric_coefficients (Φ ∘ ρ) (c ∘ ρ) (fun n => hc _) q (h ∘ off)
    (fun n => hreg (off n)) a ha β hβ hfix _ k hk
    (fun i j => (hgram a ha i j).comp_tendsto_atTop (hσ.comp hoff).tendsto_atTop)
    ((hlim a ha hq).comp_tendsto_atTop hoff.tendsto_atTop)
  intro n z
  apply hN (off n) (Nat.le_add_left ..)
  exact ⟨mem_univ _, abs_le.mp ((hβT z.2).le.trans (le_max_right ..))⟩

end BryantBlueprint.SphericalEnd
