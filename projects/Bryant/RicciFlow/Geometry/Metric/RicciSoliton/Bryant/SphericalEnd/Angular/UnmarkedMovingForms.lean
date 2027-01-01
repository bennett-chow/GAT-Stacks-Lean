/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedLevelForms
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedGraphJets

/-! # Intrinsic moving-chart input from ambient graph convergence -/

open Set Filter Manifold Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open BryantBlueprint.SphericalEnd
noncomputable section
namespace BryantBlueprint.NormalEndChart
local notation "V₄" => Euc 4
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E₃ × ℝ
local notation "J" => 𝓘(ℝ, V)
local notation "I₄" => 𝓘(ℝ, V₄)
local notation "I₃" => 𝓡 3
local notation "S" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩

private theorem gram_at_basis (H : SmoothRiemannianMetric I₃ E₃) (x : E₃)
    (a b : CoordinateIdx (𝕜 := ℝ) E₃) :
    chartGramOnE H 0 a b x = H.inner x ((chartModelBasis E₃) a) ((chartModelBasis E₃) b) := by
  rw [chartGramOnE_def, chartGramMatrix_apply]
  simp only [chartBasisVecFiber, TangentBundle.symmL_model_space]
  rfl

private theorem component_at_basis (A : Tensor0SField (I := I₃) (M := E₃) ∞ 2) (x : E₃)
    (p : Fin 2 → CoordinateIdx (𝕜 := ℝ) E₃) :
    centeredTensorComponent A p x =
      A x (vec2 (I := I₃) ((chartModelBasis E₃) (p 0)) ((chartModelBasis E₃) (p 1))) := by
  unfold centeredTensorComponent
  congr 1
  funext i
  fin_cases i <;> simp only [chartBasisVecFiber, TangentBundle.symmL_model_space] <;> rfl

private theorem mul_limit {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {a : ℕ → α → ℝ} {b : α → ℝ} (hs : MapCInfConvergenceOnCompacts univ a b)
    (hsa : ∀ n, ContDiff ℝ ∞ (a n)) (hsb : ContDiff ℝ ∞ b)
    {c : ℕ → ℝ} {p : ℝ} (hc : Tendsto c atTop (𝓝 p)) :
    MapCInfConvergenceOnCompacts univ (fun n x => c n * a n x) (fun x => p * b x) := by
  have hconst : MapCInfConvergenceOnCompacts (univ : Set α) (fun n _ => c n) (fun _ => p) :=
    mapCInfConvergenceOnCompacts_of_tendsto_parameter (G := fun z (_ : α) => z)
      (A := univ) isOpen_univ contDiffOn_fst c (fun _ => mem_univ _) (mem_univ _) hc
  exact mapCInfConvergence_mul isOpen_univ hconst hs (fun _ => contDiffOn_const)
    contDiffOn_const (fun n => (hsa n).contDiffOn) hsb.contDiffOn

private theorem chart_form_smooth
    (A : V → V →L[ℝ] V →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ A)
    (j : E₃ → V) (hj : ContDiff ℝ ∞ j) :
    ContDiff ℝ ∞ (fun x => pullbackForm (A (j x), fderiv ℝ j x)) :=
  pullbackForm.contDiff.comp ((ha.comp hj).prodMk (hj.fderiv_right (m := ∞) le_rfl))

private theorem read_smooth (A : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ A) (v w : E₃) : ContDiff ℝ ∞ (fun x => A x v w) :=
  (ha.clm_apply contDiff_const).clm_apply contDiff_const

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold I₄ ∞ M]
    [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (C : NormalEndChart g f)

/-- Smooth ambient Gram convergence and convergent true graph parametrizations
give precisely the centered intrinsic metric/Ricci charts, with the unscaled
ambient scalar tending smoothly to zero in those same charts. -/
theorem moving_level_ricci_of_spatial_graphs
    {U : Set V} (hU : IsOpen U)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hc₀ : Tendsto c atTop (𝓝 0))
    (φ : ℕ → V → M) (hφ : ∀ n, IsLocalDiffeomorph J I₄ ∞ (φ n))
    (G₀ : SmoothRiemannianMetric J V)
    (hg : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n => chartGramOnE (spatialChartMetric g (c n) (hc n) (φ n) (hφ n)) 0 i j)
      (chartGramOnE G₀ 0 i j))
    (s : ℕ → Ioi C.start) (q : ℕ → S) (d : ∀ n, CenteredLevelChart (q n))
    (p : ℝ) (hp : 0 < p) (hpc : Tendsto (fun n => (4 * (s n : ℝ) * c n ^ 2)⁻¹) atTop (𝓝 p))
    (j : ℕ → E₃ → V) (l : E₃ → V) (hj : MapCInfConvergenceOnCompacts univ j l)
    (hcj : ∀ n, ContDiff ℝ ∞ (j n)) (hcl : ContDiff ℝ ∞ l)
    (hjm : ∀ n x, j n x ∈ U) (hlm : ∀ x, l x ∈ U)
    (hli : ∀ x, Function.Injective (mfderiv I₃ J l x))
    (hfactor : ∀ n x, C.levelSphereMap (s n) ((d n).chart x) = φ n (j n x)) :
    ∃ H : MovingLevelConvergence (fun n => C.normalizedLevelMetric (s n))
        (fun n => C.tangentialRicci (s n)) q,
      MapCInfConvergenceOnCompacts H.window (fun n => C.centeredLevelScalar (H.charts n) (s n))
        (fun _ => 0) := by
  let G := fun n => spatialChartMetric g (c n) (hc n) (φ n) (hφ n)
  let B := scaleMetric p hp (G₀.pullbackOfImmersion l hcl.contMDiff hli)
  let T := pullbackRicciField l hcl.contMDiff G₀
  let An := fun (n : ℕ) x => pullbackForm (coordinateInner (G n) (j n x), fderiv ℝ (j n) x)
  let A := fun x => pullbackForm (coordinateInner G₀ (l x), fderiv ℝ l x)
  let Qn := fun (n : ℕ) x => pullbackForm (coordinateRicci (G n) (j n x), fderiv ℝ (j n) x)
  let Q := fun x => pullbackForm (coordinateRicci G₀ (l x), fderiv ℝ l x)
  have H (n : ℕ) (x v w : E₃) := C.level_forms_from_spatial_graph (d n) (s n) (c n)
    (hc n) (φ n) (hφ n) (j n) (hcj n) (hfactor n) x v w
  obtain ⟨hA, hR, hs, _⟩ := coordinate_metric_fields_converge G G₀ hU hg
  have cd (m : SmoothRiemannianMetric J V) := coordinate_metric_fields_smooth m
  have ha := mapCInf_pullback_forms hU j l hj hcj hcl hjm hlm _ _ hA
    (fun n => (cd (G n)).1.contDiffOn) (cd G₀).1.contDiffOn
  have hr := mapCInf_pullback_forms hU j l hj hcj hcl hjm hlm _ _ hR
    (fun n => (cd (G n)).2.1.contDiffOn) (cd G₀).2.1.contDiffOn
  have hAn (n) : ContDiff ℝ ∞ (An n) := chart_form_smooth _ (cd (G n)).1 _ (hcj n)
  have hA' : ContDiff ℝ ∞ A := chart_form_smooth _ (cd G₀).1 _ hcl
  have hQn (n) : ContDiff ℝ ∞ (Qn n) := chart_form_smooth _ (cd (G n)).2.1 _ (hcj n)
  have hQ : ContDiff ℝ ∞ Q := chart_form_smooth _ (cd G₀).2.1 _ hcl
  have hgram (i k : CoordinateIdx (𝕜 := ℝ) E₃) :
      MapCInfConvergenceOnCompacts univ
        (fun n => chartGramOnE ((d n).pullMetric (C.normalizedLevelMetric (s n))) 0 i k)
        (chartGramOnE B 0 i k) := by
    let v := (chartModelBasis E₃) i
    let w := (chartModelBasis E₃) k
    have he := mapCInf_forms_apply isOpen_univ An A ha (fun n => (hAn n).contDiffOn)
      hA'.contDiffOn v w
    apply (mul_limit he (fun n => read_smooth _ (hAn n) _ _) (read_smooth _ hA' _ _) hpc).congr
      isOpen_univ
    · intro n x _
      exact (gram_at_basis _ _ _ _).trans (H n x v w).1
    · intro x _
      rw [gram_at_basis]
      erw [scaleMetric_inner p hp, SmoothRiemannianMetric.pullbackOfImmersion_inner]
      rw [mfderiv_eq_fderiv]
      rfl
  have htensor (t : Fin 2 → CoordinateIdx (𝕜 := ℝ) E₃) :
      MapCInfConvergenceOnCompacts univ
        (fun n => centeredTensorComponent ((d n).pullTensor (C.tangentialRicci (s n))) t)
        (centeredTensorComponent T t) := by
    let v := (chartModelBasis E₃) (t 0)
    let w := (chartModelBasis E₃) (t 1)
    apply (mapCInf_forms_apply isOpen_univ Qn Q hr (fun n => (hQn n).contDiffOn)
      hQ.contDiffOn v w).congr isOpen_univ
    · intro n x _
      exact (component_at_basis _ _ _).trans (H n x v w).2.1
    · intro x _
      rw [component_at_basis]
      refine (pullbackRicciField_apply l hcl.contMDiff G₀ x v w).trans ?_
      rw [mfderiv_eq_fderiv]
      rfl
  let L : MovingLevelConvergence (fun n => C.normalizedLevelMetric (s n))
      (fun n => C.tangentialRicci (s n)) q := {
    charts := d
    metricLimit := B
    tensorLimit := T
    window := univ
    open_window := isOpen_univ
    in_chart := by simp
    contains_center := mem_univ _
    gram := hgram
    tensor := htensor }
  refine ⟨L, ?_⟩
  change MapCInfConvergenceOnCompacts univ (fun n => C.centeredLevelScalar (d n) (s n)) _
  have hsc (m : SmoothRiemannianMetric J V) : ContDiff ℝ ∞ (metricScalarAt m) :=
    (metricScalar_smooth m).contDiff
  have hs' := MapCInfConvergenceOnCompacts.comp_of_finiteDimensional isOpen_univ hU hj hs
    (fun n => (hcj n).contDiffOn) hcl.contDiffOn (fun n => (hsc (G n)).contDiffOn)
    (hsc G₀).contDiffOn (fun x _ => hlm x) (fun n x _ => hjm n x)
  apply (mul_limit hs' (fun n => (hsc (G n)).comp (hcj n)) ((hsc G₀).comp hcl)
    (hc₀.pow 2)).congr isOpen_univ
  · intro n x _
    exact (H n x 0 0).2.2
  · intro x _
    simp

end BryantBlueprint.NormalEndChart
