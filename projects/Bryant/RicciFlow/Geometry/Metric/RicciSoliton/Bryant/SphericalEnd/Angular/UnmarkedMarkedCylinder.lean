/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedWholeSlab
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.MarkedHeights

/-! # Axial height and axial speed from one marked smooth cylinder limit

The metric input is expressed by the physical Gram entries evaluated in the
angular-product coordinates of the marked limit. These entries use the
original embedding, its ordinary differential, and the physical metric.
-/

open Set Filter Metric Manifold Function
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

/-- Ordinary Gram entry of the scaled physical metric in the marked
angular-product coordinates of the limiting cylinder. -/
def markedProductGram (g : SmoothRiemannianMetric I₄ M)
    (Φ : PartialDiffeomorph JP I₄ (S × ℝ) M ∞) (c : ℝ) (a : E₃ → S) (i j : Idx) (x : V) : ℝ :=
  let u := fun z : V => Φ (a z.1, z.2)
  c ^ 2 * g.inner (u x) (mfderiv J I₄ u x ((chartModelBasis V) i))
    (mfderiv J I₄ u x ((chartModelBasis V) j))

omit [T3Space M] [SigmaCompactSpace M] in
/-- On the fixed open slab, compressing the exterior of the axial coordinate preserves the
ordinary pullback Gram entries exactly. -/
theorem markedCompressedChart_gram_eq (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a)
    {A : ℝ} (β : ℝ → ℝ) (hβ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ β) (hfix : EqOn β id (Icc (-A) A))
    (Φ : PartialDiffeomorph JP I₄ (S × ℝ) M ∞) (hdom : ∀ z : V, (a z.1, β z.2) ∈ Φ.source)
    (c : ℝ) (hc : 0 < c) (i j : Idx) :
    EqOn
      (chartGramOnE (spatialChartMetric g c hc (fun z : V => Φ (a z.1, β z.2))
        (markedCompressedChart_local a ha β hβ Φ hdom)) 0 i j)
      (markedProductGram g Φ c a i j) (univ ×ˢ Ioo (-A) A) := by
  let u := fun z : V => Φ (a z.1, β z.2)
  let v := fun z : V => Φ (a z.1, z.2)
  let hu := markedCompressedChart_local a ha β hβ Φ hdom
  let H := scaleMetric (c^2) (sq_pos_of_pos hc) g
  let G := spatialChartMetric g c hc u hu
  intro x hx
  have heq : u =ᶠ[𝓝 x] v := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hx] with z hz
    change Φ (a z.1, β z.2) = Φ (a z.1, z.2)
    rw [hfix (Ioo_subset_Icc_self hz.2)]
    rfl
  have h : chartGramOnE G 0 i j x = G.inner x ((chartModelBasis V) i) ((chartModelBasis V) j) := by
    rw [chartGramOnE_def, chartGramMatrix_apply]
    simp only [chartBasisVecFiber, TangentBundle.symmL_model_space]
    rfl
  refine h.trans ?_
  change (localPullMetric H u hu).inner x _ _ = _
  have h' := localPullMetric_inner H u hu x ((chartModelBasis V) i) ((chartModelBasis V) j)
  refine h'.trans ?_
  rw [scaleMetric_inner]
  dsimp only [markedProductGram]
  erw [heq.eq_of_nhds, heq.mfderiv_eq (I := J) (I' := I₄)]
  rfl

/-- A single sufficiently wide cylinder band already determines the signed potential
on the central unit band. The reparametrization is fixed independently of every
stage and agrees with the identity on the metric convergence test window. -/
theorem exists_signed_heights_of_bounded_marking
    (hs : SteadySolitonEquations g f) (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞)
    {B : ℝ} (β : ℝ → ℝ) (hβ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ β)
    (hfix : EqOn β id (Icc (-3 : ℝ) 3)) (hβB : ∀ t, |β t| < B)
    (hsource : ∀ᶠ n in atTop, univ ×ˢ Icc (-B) B ⊆ (Φ n).source)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hc₀ : Tendsto c atTop (𝓝 0))
    (q : S) (k : ℝ) (hk : 0 < k)
    (hg : ∀ (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a), ∀ i j,
      MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
        (fun n => markedProductGram g (Φ n) (c n) a i j)
        (chartGramOnE (roundPatchMetric k hk a ha) 0 i j)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t, (t = 1 ∨ t = -1) ∧
      TendstoUniformlyOn (fun n => markedSlabHeight f Φ q c (σ n)) (fun z => t * z.2) atTop
        (univ ×ˢ Icc (-1 : ℝ) 1) ∧
      TendstoUniformlyOn (fun n => slabAxisDerivative (markedSlabHeight f Φ q c (σ n)))
        (fun _ => t) atTop (univ ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsource
  let off := fun n : ℕ => n + N
  have hoff : StrictMono off := fun _ _ h => Nat.add_lt_add_right h N
  have hdom (n : ℕ) (a : S) (z : ℝ) : (a, β z) ∈ (Φ (off n)).source :=
    hN (off n) (Nat.le_add_left _ _) ⟨mem_univ _, (abs_le.mp (hβB z).le)⟩
  obtain ⟨σ, hσ, t, ht, hF, hD⟩ := exists_signed_whole_slab_of_metric_charts hs
    (Φ ∘ off) (c ∘ off) (fun n => hc (off n)) (hc₀.comp hoff.tendsto_atTop) q k hk β hβ
    hfix hdom (fun a ha i j => ((hg a ha i j).comp_tendsto_atTop hoff.tendsto_atTop).congr
      (isOpen_univ.prod isOpen_Ioo)
      (fun n => markedCompressedChart_gram_eq a ha β hβ hfix (Φ (off n))
        (fun z => hdom n _ _) _ (hc _) i j)
      (fun _ _ => rfl))
  exact ⟨off ∘ σ, hoff.comp hσ, t, ht, hF, hD⟩

/-- A single sequence of genuine strong marked cylindrical embeddings forces
uniform signed convergence of the physical potential and of its axial
derivative on the entire slab, after taking a single subsequence. -/
theorem exists_signed_heights_of_marked_cylinder
    (hs : SteadySolitonEquations g f) (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞)
    (hsource : ∀ B : ℝ, 0 < B → ∀ᶠ n in atTop, univ ×ˢ Icc (-B) B ⊆ (Φ n).source)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hc₀ : Tendsto c atTop (𝓝 0))
    (q : S) (k : ℝ) (hk : 0 < k)
    (hg : ∀ (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a), ∀ i j,
      MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
        (fun n => markedProductGram g (Φ n) (c n) a i j)
        (chartGramOnE (roundPatchMetric k hk a ha) 0 i j)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t, (t = 1 ∨ t = -1) ∧
      TendstoUniformlyOn (fun n => markedSlabHeight f Φ q c (σ n)) (fun z => t * z.2) atTop
        (univ ×ˢ Icc (-1 : ℝ) 1) ∧
      TendstoUniformlyOn (fun n => slabAxisDerivative (markedSlabHeight f Φ q c (σ n)))
        (fun _ => t) atTop (univ ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨B, β, hB, hβ, hfix, hβB⟩ := BryantBlueprint.exists_bounded_axial_reparametrization 3
    (by norm_num)
  exact exists_signed_heights_of_bounded_marking hs Φ β hβ hfix hβB (hsource B (by linarith))
    c hc hc₀ q k hk hg

/-- A marked strong limit through escaping potential values gives the cofinal
transverse necks used by the normal-coordinate construction. -/
theorem cofinal_necks_of_marked_cylinder
    (hs : PositiveSolitonChart g f) (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞)
    (hsource : ∀ B : ℝ, 0 < B → ∀ᶠ n in atTop, univ ×ˢ Icc (-B) B ⊆ (Φ n).source)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hc₀ : Tendsto c atTop (𝓝 0))
    (q : S) (k : ℝ) (hk : 0 < k)
    (hg : ∀ (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a), ∀ i j,
      MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
        (fun n => markedProductGram g (Φ n) (c n) a i j)
        (chartGramOnE (roundPatchMetric k hk a ha) 0 i j))
    (hm : Tendsto (fun n => f (Φ n (q, 0))) atTop atTop) :
    BryantBlueprint.HasCofinalTransverseSphericalNecks f := by
  obtain ⟨σ, hσ, t, ht, hF, hD⟩ := exists_signed_heights_of_marked_cylinder
    hs.toSteadySolitonEquations Φ hsource c hc hc₀ q k hk hg
  apply BryantBlueprint.cofinalTransverseSphericalNecks_of_uniform_height f (Φ ∘ σ)
    (fun n => f (Φ (σ n) (q, 0))) (c ∘ σ) (hm.comp hσ.tendsto_atTop)
    (Eventually.of_forall fun n => hc (σ n)) _ ht hF hD
  exact (hσ.tendsto_atTop.eventually (hsource 1 zero_lt_one)).mono fun n hn θ z hz =>
    hn ⟨mem_univ _, hz⟩

end BryantBlueprint.SphericalEnd
