/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.FiniteBandLevelSphere
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedGraphJets
import DifferentialGeometry.Geometry.Metric.Convergence.CoefficientBridge

/-! # The intrinsic induced metric on the exact marked physical sphere -/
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



/-- The metric on an exact marked level sphere is the pullback of the genuinely
dilated physical metric by its smooth embedding. -/
def markedGraphMetric (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (Φ : PartialDiffeomorph JP I₄ (S × ℝ) M ∞) {m : ℝ} {h : S → ℝ}
    (hh : IsRegularSphericalLevelGraph g f Φ m h) (c : ℝ) (hc : 0 < c) :
    SmoothRiemannianMetric I₃ S :=
  (scaleMetric (c^2) (sq_pos_of_pos hc) g).pullbackOfImmersion (fun θ => Φ (θ,h θ))
    hh.2.2.1.isImmersion.contMDiff (hh.2.2.1.isImmersion.mfderiv_injective (by simp))

private theorem composed_coefficients
    {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] [T2Space Y] (m : SmoothRiemannianMetric I Y)
    (φ : V → Y) (hφ : IsLocalDiffeomorph J I ∞ φ) (j : E₃ → V) (hj : ContDiff ℝ ∞ j)
    (x : E₃) :
    pullbackMetricCoefficients m (φ ∘ j) x =
      pullbackForm (coordinateInner (localPullMetric m φ hφ) (j x), fderiv ℝ j x) := by
  ext v w
  rw [pullbackMetricCoefficients_apply, pullbackForm_apply]
  change m.inner _ _ _ = (localPullMetric m φ hφ).inner (j x) _ _
  erw [localPullMetric_inner m φ hφ (j x) (fderiv ℝ j x v) (fderiv ℝ j x w)]
  erw [mfderiv_comp x (hφ.contMDiff.mdifferentiableAt (by simp))
    (hj.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

private theorem central_coefficients (k : ℝ) (hk : 0 < k) (a : E₃ → S)
    (ha : IsLocalDiffeomorph I₃ I₃ ∞ a) (x : E₃) :
    let l (p : E₃) := (p, (0 : ℝ))
    pullbackMetricCoefficients (scaleMetric k hk BryantLaw.roundLinkMetric) a x =
      pullbackForm (coordinateInner (roundPatchMetric k hk a ha) (l x), fderiv ℝ l x) := by
  intro l
  refine Eq.trans (b := pullbackMetricCoefficients
    (Geometry.Metric.cylinderMetric (scaleMetric k hk BryantLaw.roundLinkMetric))
    (roundPatch a ∘ l) x) ?_
    (composed_coefficients _ (roundPatch a) (roundPatch_local a ha) l
      (contDiff_id.prodMk contDiff_const) x)
  ext v w
  change _ = pullbackMetricCoefficients (Geometry.Metric.cylinderMetric _)
    (fun p => (a p, (0 : ℝ))) x v w
  simp only [pullbackMetricCoefficients_apply]
  erw [Geometry.Metric.cylinderMetric_inner,
    mfderiv_prodMk (ha.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_const]
  simp only [mfderiv_const]
  change _ = _ + (0 : ℝ) * 0
  rw [zero_mul, add_zero]
  rfl

omit [SigmaCompactSpace M] in
/-- Coordinate coefficients of the induced metric converge smoothly in every
centered angular chart in which the graphs converge smoothly. -/
theorem marked_graph_metric_coefficients
    (Φ : ℕ → PartialDiffeomorph JP I₄ (S × ℝ) M ∞) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (q : S) (h : ℕ → S → ℝ)
    (hreg : ∀ n, IsRegularSphericalLevelGraph g f (Φ n) (f (Φ n (q, 0))) (h n))
    (a : E₃ → S) (ha : IsLocalDiffeomorph I₃ I₃ ∞ a)
    (β : ℝ → ℝ) (hβ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ β) (hfix : EqOn β id (Icc (-3 : ℝ) 3))
    (hdom : ∀ n (z : V), (a z.1, β z.2) ∈ (Φ n).source)
    (k : ℝ) (hk : 0 < k)
    (hg : ∀ i j, MapCInfConvergenceOnCompacts (univ ×ˢ Ioo (-3 : ℝ) 3)
      (fun n => markedProductGram g (Φ n) (c n) a i j)
      (chartGramOnE (roundPatchMetric k hk a ha) 0 i j))
    (hh : MapCInfConvergenceOnCompacts univ (fun n p => h n (a p)) (fun _ => 0)) :
    MapCInfConvergenceOnCompacts univ
      (fun n => pullbackMetricCoefficients (markedGraphMetric g f (Φ n) (hreg n) (c n) (hc n)) a)
      (pullbackMetricCoefficients (scaleMetric k hk BryantLaw.roundLinkMetric) a) := by
  let j (n : ℕ) (p : E₃) : V := (p, h n (a p))
  let l (p : E₃) : V := (p, 0)
  let φ (n : ℕ) (z : V) := Φ n (a z.1, β z.2)
  have hφ n : IsLocalDiffeomorph J I₄ ∞ (φ n) := markedCompressedChart_local a ha β hβ _ (hdom n)
  let G (n : ℕ) := spatialChartMetric g (c n) (hc n) (φ n) (hφ n)
  let G₀ := roundPatchMetric k hk a ha
  let U : Set V := univ ×ˢ Ioo (-3 : ℝ) 3
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hG := (coordinate_metric_fields_converge G G₀ hU (fun i j =>
    (hg i j).congr hU (fun n => markedCompressedChart_gram_eq a ha β hβ hfix (Φ n) (hdom n)
      (c n) (hc n) i j) (fun _ _ => rfl))).1
  have hs n : ContDiff ℝ ∞ (fun p => h n (a p)) := ((hreg n).1.comp ha.contMDiff).contDiff
  have hj := mapCInfConvergence_prodMk isOpen_univ (mapCInfConvergence_const id) hh
    (fun _ => contDiffOn_id) contDiffOn_id (fun n => (hs n).contDiffOn) contDiffOn_const
  have hL : ContDiff ℝ ∞ l := contDiff_id.prodMk contDiff_const
  have hjs n : ContDiff ℝ ∞ (j n) := contDiff_id.prodMk (hs n)
  have hJ n p : j n p ∈ U := ⟨mem_univ _, by
    obtain ⟨hl, hr⟩ := (hreg n).2.1 (a p)
    change -3 < h n (a p) ∧ h n (a p) < 3
    constructor <;> linarith⟩
  have H := mapCInf_pullback_forms hU j l hj hjs hL hJ (fun _ => ⟨mem_univ _, by norm_num [l]⟩)
    (fun n => coordinateInner (G n)) (coordinateInner G₀) hG
    (fun n => (coordinate_metric_fields_smooth (G n)).1.contDiffOn)
    (coordinate_metric_fields_smooth G₀).1.contDiffOn
  apply H.congr isOpen_univ _ (fun x _ => central_coefficients k hk a ha x)
  intro n x _
  let m := scaleMetric (c n ^ 2) (sq_pos_of_pos (hc n)) g
  let i (θ : S) := Φ n (θ,h n θ)
  have hi : ContMDiff I₃ I₄ ∞ i := (hreg n).2.2.1.isImmersion.contMDiff
  have heq : i ∘ a = φ n ∘ j n := by
    funext p
    change Φ n (a p, h n (a p)) = Φ n (a p, β (h n (a p)))
    rw [hfix (by obtain ⟨hl, hr⟩ := (hreg n).2.1 (a p); constructor <;> linarith)]
    rfl
  refine Eq.trans (b := pullbackMetricCoefficients m (i ∘ a) x) ?_ ?_
  · ext v w
    rw [pullbackMetricCoefficients_apply, pullbackMetricCoefficients_apply]
    change (m.pullbackOfImmersion i hi _).inner _ _ _ = _
    rw [SmoothRiemannianMetric.pullbackOfImmersion_inner,
      mfderiv_comp x (hi.mdifferentiableAt (by simp)) (ha.contMDiff.mdifferentiableAt (by simp))]
    rfl
  · rw [heq]
    exact composed_coefficients m (φ n) (hφ n) (j n) (hjs n) x

end BryantBlueprint.SphericalEnd
