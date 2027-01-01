/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInwardNormal
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # Ordinary differential norms on compact subsets of the inward chart -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.DivergenceTheorem

/-- Uniform equivalence of the squared norm of a differential and its
physical squared gradient, on one fixed compact set. -/
def nativeInwardCovectorComparison {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (h : SmoothRiemannianMetric 𝓘(ℝ, X) X) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (f : X → ℝ) (z : X), z ∈ K →
      ‖fderiv ℝ f z‖ ^ 2 ≤ C * normGradSqFun h f z ∧
      normGradSqFun h f z ≤ C * ‖fderiv ℝ f z‖ ^ 2

/-- The metric-free approximation problem for a normalized operator.
No tangential ellipticity or boundary smoothness is required. -/
def nativeFlatGraphDensity (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  ∀ L₀ : NativeInwardOperator n,
    let ν := volume.restrict H
    let T := fun (w : X → ℝ) z => w z ^ 2 + ‖fderiv ℝ w z‖ ^ 2
    let G := fun (w : X → ℝ) z => T w z + nativeInwardApply L₀ w z ^ 2
    ∀ O L : Set X, IsOpen O → IsCompact L → L ⊆ O →
    ∀ F : X → ℝ, tsupport F ⊆ L → ContDiffOn ℝ ∞ F H → (∀ z ∉ H, F z = 0) →
      Integrable (G F) ν →
      (∃ v : ℕ → X → ℝ, (∀ j, ContDiff ℝ ∞ (v j) ∧ tsupport (v j) ⊆ L ∩ H) ∧
        (∀ j, Integrable (T (F - v j)) ν) ∧
        Tendsto (fun j => ∫ z, T (F - v j) z ∂ν) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → ∃ w : X → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ O ∧ (∀ z, z.1 = 0 → w z = 0) ∧ Integrable (G (w - F)) ν ∧
        (∫ z, G (w - F) z ∂ν) ≤ ε

/-- Use ordinary derivative bounds in the physical approximation problem. -/
def nativeInwardReductionContract (n : ℕ) : Prop :=
  nativeFlatGraphDensity n →
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  ∀ h : SmoothRiemannianMetric 𝓘(ℝ, X) X,
    let c := normGradSqFun h (Prod.fst : X → ℝ)
    ContDiff ℝ ∞ c → (∀ z, 0 < c z) → ∀ L₀ : NativeInwardOperator n,
    (∀ (f : X → ℝ) (z : X), ContDiffAt ℝ 2 f z →
      laplacian (LeviCivita h) h f z / c z = nativeInwardApply L₀ f z) →
    let ν := volume.restrict H
    let T := fun (w : X → ℝ) z => w z ^ 2 + normGradSqFun h w z
    let G := fun (w : X → ℝ) z => T w z + laplacian (LeviCivita h) h w z ^ 2
    ∀ O L : Set X, IsOpen O → IsCompact L → L ⊆ O →
    ∀ F : X → ℝ, tsupport F ⊆ L → ContDiffOn ℝ ∞ F H → (∀ z ∉ H, F z = 0) →
      Integrable (G F) ν →
      (∃ v : ℕ → X → ℝ, (∀ j, ContDiff ℝ ∞ (v j) ∧ tsupport (v j) ⊆ L ∩ H) ∧
        (∀ j, Integrable (T (F - v j)) ν) ∧
        Tendsto (fun j => ∫ z, T (F - v j) z ∂ν) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → ∃ w : X → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ O ∧ (∀ z, z.1 = 0 → w z = 0) ∧ Integrable (G (w - F)) ν ∧
        (∫ z, G (w - F) z ∂ν) ≤ ε

section Covectors

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private def dualSquare (h : SmoothRiemannianMetric 𝓘(ℝ, X) X) (z : X) (p : X →L[ℝ] ℝ) :
    ℝ :=
  ∑ i : Fin (Module.finrank ℝ X), ∑ j : Fin (Module.finrank ℝ X),
    chartInvGramOnE h 0 i j z * p (chartModelBasis X j) * p (chartModelBasis X i)

private lemma dual_formula (h : SmoothRiemannianMetric 𝓘(ℝ, X) X) (f : X → ℝ) (z : X) :
    normGradSqFun h f z = dualSquare h z (fderiv ℝ f z) := by
  have he := normGradSqFun_comp_extChartAt h (0 : X) (x := z)
    (f := f) (mem_univ _) (by simp)
  rw [extChartAt_model_space_eq_id] at he
  exact he

private lemma dual_pos (h : SmoothRiemannianMetric 𝓘(ℝ, X) X) (z : X)
    (p : X →L[ℝ] ℝ) (hp : p ≠ 0) : 0 < dualSquare h z p := by
  have he := dual_formula h p z
  rw [p.hasFDerivAt.fderiv] at he
  rw [← he]
  refine lt_of_le_of_ne (normGradSqFun_nonneg _ _ _) (Ne.symm ?_)
  intro h0
  have hm := normGradSqFun_eq_zero_iff.mp h0
  rw [mfderiv_eq_fderiv, p.hasFDerivAt.fderiv] at hm
  exact hp hm

private lemma dual_cont (h : SmoothRiemannianMetric 𝓘(ℝ, X) X) :
    Continuous (fun t : X × (X →L[ℝ] ℝ) => dualSquare h t.1 t.2) := by
  have ha (i j : Fin (Module.finrank ℝ X)) : Continuous (chartInvGramOnE h 0 i j) := by
    have he := chartInvGramOnE_contDiffOn h 0 i j
    rw [extChartAt_model_space_eq_id] at he
    exact (contDiffOn_univ.mp he).continuous
  unfold dualSquare
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun j _ => ?_)
  exact (((ha i j).comp continuous_fst).mul
    (continuous_snd.clm_apply continuous_const)).mul (continuous_snd.clm_apply continuous_const)

private lemma dual_scale (h : SmoothRiemannianMetric 𝓘(ℝ, X) X) (z : X)
    (p : X →L[ℝ] ℝ) (r : ℝ) :
    dualSquare h z (r • p) = r ^ 2 * dualSquare h z p := by
  simp only [dualSquare, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Covectors

private lemma compact_ratios {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hk : IsCompact K)
    {a : Y → ℝ} (ha : Continuous a) (hp : ∀ z ∈ K, 0 < a z) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ K, 1 ≤ C * a z ∧ a z ≤ C := by
  obtain ⟨A, hu⟩ := hk.bddAbove_image ha.continuousOn
  obtain ⟨B, hl⟩ := hk.bddAbove_image (ha.continuousOn.inv₀ fun z hz => (hp z hz).ne')
  refine ⟨max 1 (max A B), le_max_left _ _, fun z hz => ⟨?_, ?_⟩⟩
  · apply (div_le_iff₀ (hp z hz)).mp
    rw [one_div]
    exact (hl (mem_image_of_mem _ hz)).trans ((le_max_right A B).trans (le_max_right _ _))
  · exact (hu (mem_image_of_mem _ hz)).trans ((le_max_left A B).trans (le_max_right _ _))

/-- Normalize nonzero covectors on the ordinary unit sphere. Both
comparison constants are fixed before the function is chosen. -/
theorem native_inward_covector_compare {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (h : SmoothRiemannianMetric 𝓘(ℝ, X) X) :
    nativeInwardCovectorComparison h := by
  intro K hk
  let D := K ×ˢ Metric.sphere (0 : X →L[ℝ] ℝ) 1
  have hd : IsCompact D := hk.prod (isCompact_sphere _ _)
  have hn (t : X × (X →L[ℝ] ℝ)) (ht : t ∈ D) : 0 < dualSquare h t.1 t.2 := by
    apply dual_pos
    intro he
    have h₁ := ht.2
    simp [he] at h₁
  obtain ⟨C, hc, hC⟩ := compact_ratios hd (dual_cont h) hn
  refine ⟨C, hc, fun f z hz => ?_⟩
  rw [dual_formula]
  generalize fderiv ℝ f z = p
  by_cases hp : p = 0
  · simp [hp, dualSquare]
  let q := ‖p‖⁻¹ • p
  have hq : ‖q‖ = 1 := norm_smul_inv_norm hp
  obtain ⟨h₁, h₂⟩ := hC (z, q) ⟨hz, by simp [hq]⟩
  have he : dualSquare h z p = ‖p‖ ^ 2 * dualSquare h z q := by
    rw [← dual_scale, show ‖p‖ • q = p from smul_inv_smul₀ (norm_ne_zero_iff.mpr hp) p]
  rw [he]
  constructor
  · calc
      _ = ‖p‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖p‖ ^ 2 * (C * dualSquare h z q) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ = _ := by ring
  · exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (mul_comm _ _)

section Estimates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable (h : SmoothRiemannianMetric 𝓘(ℝ, X) X)

private lemma point_ratios {K : Set X} (hk : IsCompact K)
    (c : X → ℝ) (hc : Continuous c) (hp : ∀ z, 0 < c z) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (f : X → ℝ), tsupport f ⊆ K → ∀ z : X,
        let T := f z ^ 2 + normGradSqFun h f z
        let U := f z ^ 2 + ‖fderiv ℝ f z‖ ^ 2
        let d := laplacian (LeviCivita h) h f z
        U ≤ C * T ∧ U + (d / c z) ^ 2 ≤ C * (T + d ^ 2) ∧
        T + d ^ 2 ≤ C * (U + (d / c z) ^ 2) := by
  obtain ⟨A, ha, hA⟩ := native_inward_covector_compare h K hk
  obtain ⟨B, _, hB⟩ := compact_ratios hk (hc.pow 2) fun z _ => pow_pos (hp z) _
  let C := max A B
  have haC : A ≤ C := le_max_left _ _
  have hbC : B ≤ C := le_max_right _ _
  have hcC : 1 ≤ C := ha.trans haC
  refine ⟨C, hcC, fun f hf z => ?_⟩
  by_cases hz : z ∈ K
  · intro T U d
    obtain ⟨hu, hv⟩ := hA f z hz
    obtain ⟨hr, hs⟩ := hB z hz
    have h₀ := le_mul_of_one_le_left (sq_nonneg (f z)) hcC
    have h₁ : U ≤ C * T := by
      unfold T U
      rw [mul_add]
      exact add_le_add h₀ (hu.trans (mul_le_mul_of_nonneg_right haC (normGradSqFun_nonneg _ _ _)))
    have h₂ : T ≤ C * U := by
      unfold T U
      rw [mul_add]
      exact add_le_add h₀ (hv.trans (mul_le_mul_of_nonneg_right haC (sq_nonneg _)))
    have he : d ^ 2 = c z ^ 2 * (d / c z) ^ 2 := by
      rw [← mul_pow, mul_div_cancel₀ _ (hp z).ne']
    refine ⟨h₁, ?_, ?_⟩
    · rw [mul_add]
      apply add_le_add h₁
      calc
        _ ≤ (C * c z ^ 2) * (d / c z) ^ 2 := le_mul_of_one_le_left (sq_nonneg _)
          (hr.trans (mul_le_mul_of_nonneg_right hbC (sq_nonneg _)))
        _ = _ := by rw [mul_assoc, ← he]
    · rw [mul_add]
      exact add_le_add h₂ (he.trans_le (mul_le_mul_of_nonneg_right (hs.trans hbC) (sq_nonneg _)))
  · have he : f =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hu => hz (hf hu))
    have hd := he.fderiv_eq (𝕜 := ℝ)
    have hδ := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita h) h he).1
    simp only [dual_formula, hd, hδ, he.eq_of_nhds]
    simp [dualSquare]

end Estimates

open private transfer_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelDensity
open private sub_support from RicciFlow.Geometry.Flow.RicciFlow.NativeInwardGraph

private def controls {X : Type*} [MeasurableSpace X] (μ : Measure X) (C : ℝ)
    (f g : X → ℝ) : Prop :=
  Integrable f μ → Integrable g μ ∧ (∫ z, g z ∂μ) ≤ C * ∫ z, f z ∂μ

private lemma integral_ratios {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (h : SmoothRiemannianMetric 𝓘(ℝ, X) X)
    {K H : Set X} (hk : IsCompact K) (hh : IsOpen H) (μ : Measure X)
    (c : X → ℝ) (hc : Continuous c) (hp : ∀ z, 0 < c z)
    (D : (X → ℝ) → X → ℝ) (he : ∀ (f : X → ℝ) (z : X), ContDiffAt ℝ 2 f z →
      laplacian (LeviCivita h) h f z / c z = D f z) :
    let ν := μ.restrict H
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : X → ℝ, tsupport f ⊆ K → ContDiffOn ℝ ∞ f H →
      let T := fun z => f z ^ 2 + normGradSqFun h f z
      let U := fun z => f z ^ 2 + ‖fderiv ℝ f z‖ ^ 2
      let G := fun z => T z + laplacian (LeviCivita h) h f z ^ 2
      let V := fun z => U z + D f z ^ 2
      controls ν C T U ∧ controls ν C G V ∧ controls ν C V G := by
  intro ν
  obtain ⟨C, hC, hl⟩ := point_ratios h hk c hc hp
  refine ⟨C, hC, fun f hs hf => ?_⟩
  intro T U G V
  have hd := hf.continuousOn_fderiv_of_isOpen hh (by simp)
  have ha := hf.continuousOn.pow 2
  have hu : ContinuousOn U H := ha.add (hd.norm.pow 2)
  have ht : ContinuousOn T H := by
    apply ha.add
    exact ((dual_cont h).comp_continuousOn
      (continuousOn_id.prodMk hd)).congr (fun z _ => dual_formula h f z)
  have hδ :=
    (contMDiffOn_laplacian_leviCivita h hh (contMDiffOn_iff_contDiffOn.mpr hf)).continuousOn
  have he' (z : X) (hz : z ∈ H) := he f z ((hf.contDiffAt (hh.mem_nhds hz)).of_le (by simp))
  have hd' : ContinuousOn (D f) H :=
    (hδ.div hc.continuousOn fun z _ => (hp z).ne').congr fun z hz => (he' z hz).symm
  have hv : ContinuousOn V H := hu.add (hd'.pow 2)
  have hg : ContinuousOn G H := ht.add (hδ.pow 2)
  have hn (z : X) : 0 ≤ U z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨fun hi => transfer_bound hi (hu.aestronglyMeasurable hh.measurableSet) hn
    (.of_forall fun z => (hl f hs z).1), ?_, ?_⟩
  · intro hi
    apply transfer_bound hi (hv.aestronglyMeasurable hh.measurableSet)
      (fun z => add_nonneg (hn z) (sq_nonneg _))
    filter_upwards [ae_restrict_mem hh.measurableSet] with z hz
    unfold V
    rw [← he' z hz]
    exact (hl f hs z).2.1
  · intro hi
    apply transfer_bound hi (hg.aestronglyMeasurable hh.measurableSet) (fun z =>
      add_nonneg (add_nonneg (sq_nonneg _) (normGradSqFun_nonneg _ _ _)) (sq_nonneg _))
    filter_upwards [ae_restrict_mem hh.measurableSet] with z hz
    unfold V
    rw [← he' z hz]
    exact (hl f hs z).2.2

/-- Localize the approximation to the interior of a fixed compact buffer.
First-order errors need only the forward comparison. -/
theorem native_inward_reduction (n : ℕ) : nativeInwardReductionContract n := by
  unfold nativeInwardReductionContract
  intro hd X H h c hc hp L₀ he ν T G O L ho hl hs F hL hF hz hi hv ε hε
  have hh : IsOpen H := isOpen_lt continuous_const continuous_fst
  obtain ⟨K, hk, hLK, hKO⟩ := exists_compact_between hl ho hs
  have hlk := hLK.trans interior_subset
  obtain ⟨C, hc', hC⟩ :=
    integral_ratios h hk hh volume c hc.continuous hp (nativeInwardApply L₀) he
  have hp' : 0 < C := zero_lt_one.trans_le hc'
  obtain ⟨v, hv', hvi, hvl⟩ := hv
  have hb (j : ℕ) := (hC (F - v j)
    (sub_support (hL.trans hlk) (((hv' j).2.trans inter_subset_left).trans hlk))
    (hF.sub (hv' j).1.contDiffOn)).1 (hvi j)
  have hu : Tendsto (fun j => ∫ z, (F - v j) z ^ 2 + ‖fderiv ℝ (F - v j) z‖ ^ 2 ∂ν)
      atTop (𝓝 0) := by
    have hm := hvl.const_mul C
    rw [mul_zero] at hm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun j => integral_nonneg (fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (fun j => (hb j).2)
  obtain ⟨w, hw, hwc, hwk, hwz, hwi, hwe⟩ :=
    hd L₀ (interior K) L isOpen_interior hl hLK F hL hF hz
      ((hC F (hL.trans hlk) hF).2.1 hi).1 ⟨v, hv', fun j => (hb j).1, hu⟩
      (ε / C) (div_pos hε hp')
  obtain ⟨hwint, hwle⟩ := (hC (w - F)
    (sub_support (hwk.trans interior_subset) (hL.trans hlk)) (hw.contDiffOn.sub hF)).2.2 hwi
  refine ⟨w, hw, hwc, (hwk.trans interior_subset).trans hKO, hwz, hwint, hwle.trans ?_⟩
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hp').mp hwe)

end DifferentialGeometry.PDE.RicciFlow
end
