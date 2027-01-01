/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorChart
import RicciFlow.Analysis.Calculus.SpatialJetBounds
import RicciFlow.Analysis.Manifold.ChartJetObservation

/-!
# Uniform finite chart bounds for the actual evolving generator

On a compact convex time set inside the original open smooth coefficient
collar, the canonical generator has a uniform C^(m+2) to C^m bound and a
Lipschitz time modulus. Both are chosen before the actual finite-regularity
scalar input. The same fixed compact chart cores are used on both sides.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Manifold ChartedSpace
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

private abbrev CoefficientIndex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) ⊕
    (Fin (Module.finrank ℝ E) ⊕ Unit)

private def generatorCoefficient
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) (α : M) :
    CoefficientIndex E → ℝ × E → ℝ
  | .inl ij, p => chartInvGramOnE (g p.1) α ij.1 ij.2 p.2
  | .inr (.inl k), p => chartLaplacianDrift (g p.1) α k p.2
  | .inr (.inr _), p => -scalarOnE (I := I) α (Q p.1) p.2

/-- Uniform finite-input bounds for the actual generator, with the stronger
linear time modulus C |t-s|. Output regularity is produced, not assumed.
No compactness of M or covering law is needed beyond the given finite chart cores. -/
theorem exists_uniform_generator_finiteChartJet_bounds
    {ι : Type*} [Fintype ι] (K : ι → CompactPreferredChartCore I M)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {U J : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (U ×ˢ univ))
    (hJ : IsCompact J) (hJU : J ⊆ U) (hJconv : Convex ℝ J) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ),
      ∃ hA : ∀ t ∈ J, ContMDiff I 𝓘(ℝ, ℝ) m (scalarGenerator (g t) (Q t) φ),
        (∀ t (ht : t ∈ J),
          ‖finiteChartJetObservation K m (scalarGenerator (g t) (Q t) φ) (hA t ht)‖ ≤
            C * ‖finiteChartJetObservation K (m + 2) φ hφ‖) ∧
        (∀ s (hs : s ∈ J) t (ht : t ∈ J),
          ‖finiteChartJetObservation K m
            (fun x => scalarGenerator (g t) (Q t) φ x - scalarGenerator (g s) (Q s) φ x)
            ((hA t ht).sub (hA s hs))‖ ≤
              (C * |t - s|) * ‖finiteChartJetObservation K (m + 2) φ hφ‖) := by
  classical
  let : IsManifold I (m + 2) M := IsManifold.of_le (n := ∞) (by simp)
  let F : (ι × CoefficientIndex E) → ℝ × E → ℝ :=
    fun i => generatorCoefficient g Q (K i.1).center i.2
  have hF (i : ι × CoefficientIndex E) :
      ContDiffOn ℝ ∞ (F i) (U ×ˢ (extChartAt I (K i.1).center).target) := by
    rcases i with ⟨i, ij | k | z⟩
    · have hh := chartInvGramOnE_contDiffOn_of_contMDiffOn g hg (K i).center ij.1 ij.2
      rw [(isOpen_extChartAt_target (I := I) (K i).center).interior_eq] at hh
      exact hh.congr (fun _ _ => rfl)
    · exact contDiffOn_chartLaplacianDrift_metricFamily g hU hg (K i).center k
    · exact (scalarOnE_contDiffOn_prod (K i).center hQ).neg
  obtain ⟨C₀, hC₀, hcoeff, hcoeff_diff⟩ :=
    exists_uniform_finite_spatial_jet_bound_and_lipschitz hU
      (fun i : ι × CoefficientIndex E => isOpen_extChartAt_target (I := I) (K i.1).center)
      hF hJ hJU hJconv (fun i => (K i.1).isCompact) (fun i => (K i.1).subset_target) m
  have hslice (i : ι × CoefficientIndex E) (t : ℝ) (ht : t ∈ J) :
      ContDiffOn ℝ ∞ (fun y => F i (t, y)) (extChartAt I (K i.1).center).target :=
    (hF i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hJU ht, hy⟩)
  let C := coordinateSecondOrderJetConstant E m * C₀
  have hC : 0 ≤ C := mul_nonneg (coordinateSecondOrderJetConstant_nonneg (E := E) m) hC₀
  refine ⟨C, hC, ?_⟩
  intro φ hφ
  have hφ₂ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2) φ := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hφ
  let B : ℝ := ‖finiteChartJetObservation K (m + 2) φ hφ‖
  have hB : 0 ≤ B := norm_nonneg _
  have hA (t : ℝ) (ht : t ∈ J) :
      ContMDiff I 𝓘(ℝ, ℝ) m (scalarGenerator (g t) (Q t) φ) := by
    apply contMDiff_scalarGenerator (g t) m _ hφ₂
    apply ContMDiff.of_le (n := ∞) _ (by simp)
    intro x
    exact (hQ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hJU ht, mem_univ x⟩)).curry_right
  refine ⟨hA, ?_, ?_⟩
  · intro t ht
    apply (norm_finiteChartJetObservation_le_iff K m _ _ (B := C * B)
      (mul_nonneg hC hB)).mpr
    intro i x hx q hq
    have hxt := (K i).subset_target hx
    have hφc : ContDiffOn ℝ (m + 2) (scalarOnE (I := I) (K i).center φ)
        (extChartAt I (K i).center).target :=
      (hφ₂.comp_contMDiffOn (contMDiffOn_extChartAt_symm (K i).center)).contDiffOn
    have heq :
        (scalarGenerator (g t) (Q t) φ ∘ (extChartAt I (K i).center).symm) =ᶠ[𝓝 x]
        coordinateSecondOrderOperator (chartInvGramOnE (g t) (K i).center)
          (chartLaplacianDrift (g t) (K i).center)
          (fun y => -scalarOnE (I := I) (K i).center (Q t) y)
          (scalarOnE (I := I) (K i).center φ) := by
      filter_upwards [(isOpen_extChartAt_target (I := I) (K i).center).mem_nhds hxt] with y hy
      exact scalarOnE_generator_eq_coordinateSecondOrderOperator (g t) (Q t) (K i).center
        isOpen_univ ((hφ.of_le (by simp)).contMDiffOn) hy (mem_univ _)
    rw [(heq.iteratedFDeriv ℝ q).eq_of_nhds]
    exact norm_iteratedFDeriv_coordinateSecondOrderOperator_le
      (isOpen_extChartAt_target (I := I) (K i).center) m
      (fun a b => (hslice (i, .inl (a, b)) t ht).of_le (by simp))
      (fun k => (hslice (i, .inr (.inl k)) t ht).of_le (by simp))
      ((hslice (i, .inr (.inr ())) t ht).of_le (by simp)) hφc hxt hC₀ hB
      (fun a b r hr => hcoeff (i, .inl (a, b)) t ht x hx r hr)
      (fun k r hr => hcoeff (i, .inr (.inl k)) t ht x hx r hr)
      (fun r hr => hcoeff (i, .inr (.inr ())) t ht x hx r hr)
      (fun r hr => norm_iteratedFDeriv_le_finiteChartJetObservation K (m + 2) φ hφ i x hx r hr)
      q hq
  · intro s hs t ht
    apply (norm_finiteChartJetObservation_le_iff K m _ _ (B := (C * |t - s|) * B)
      (mul_nonneg (mul_nonneg hC (abs_nonneg _)) hB)).mpr
    intro i x hx q hq
    have hxt := (K i).subset_target hx
    have hφc : ContDiffOn ℝ (m + 2) (scalarOnE (I := I) (K i).center φ)
        (extChartAt I (K i).center).target :=
      (hφ₂.comp_contMDiffOn (contMDiffOn_extChartAt_symm (K i).center)).contDiffOn
    have hdcoeff (z : CoefficientIndex E) (r : ℕ) (hr : r ≤ m) :
        ‖iteratedFDeriv ℝ r (fun y => F (i, z) (t, y) - F (i, z) (s, y)) x‖ ≤
          C₀ * |t - s| := by
      rw [fun_iteratedFDeriv_sub_apply
        (((hslice (i, z) t ht).contDiffAt
          ((isOpen_extChartAt_target (I := I) (K i).center).mem_nhds hxt)).of_le (by simp))
        (((hslice (i, z) s hs).contDiffAt
          ((isOpen_extChartAt_target (I := I) (K i).center).mem_nhds hxt)).of_le (by simp))]
      simpa only [Real.norm_eq_abs] using hcoeff_diff (i, z) t ht s hs x hx r hr
    have heq :
        ((fun y => scalarGenerator (g t) (Q t) φ y - scalarGenerator (g s) (Q s) φ y) ∘
          (extChartAt I (K i).center).symm) =ᶠ[𝓝 x]
        coordinateSecondOrderOperator
          (fun a b y => F (i, .inl (a, b)) (t, y) - F (i, .inl (a, b)) (s, y))
          (fun k y => F (i, .inr (.inl k)) (t, y) - F (i, .inr (.inl k)) (s, y))
          (fun y => F (i, .inr (.inr ())) (t, y) - F (i, .inr (.inr ())) (s, y))
          (scalarOnE (I := I) (K i).center φ) := by
      filter_upwards [(isOpen_extChartAt_target (I := I) (K i).center).mem_nhds hxt] with y hy
      rw [coordinateSecondOrderOperator_sub_coefficients]
      exact congrArg₂ (· - ·)
        (scalarOnE_generator_eq_coordinateSecondOrderOperator (g t) (Q t) (K i).center
          isOpen_univ ((hφ.of_le (by simp)).contMDiffOn) hy (mem_univ _))
        (scalarOnE_generator_eq_coordinateSecondOrderOperator (g s) (Q s) (K i).center
          isOpen_univ ((hφ.of_le (by simp)).contMDiffOn) hy (mem_univ _))
    rw [(heq.iteratedFDeriv ℝ q).eq_of_nhds]
    have hh := norm_iteratedFDeriv_coordinateSecondOrderOperator_le
      (isOpen_extChartAt_target (I := I) (K i).center) m
      (fun a b => ((hslice (i, .inl (a, b)) t ht).sub
        (hslice (i, .inl (a, b)) s hs)).of_le (by simp))
      (fun k => ((hslice (i, .inr (.inl k)) t ht).sub
        (hslice (i, .inr (.inl k)) s hs)).of_le (by simp))
      (((hslice (i, .inr (.inr ())) t ht).sub
        (hslice (i, .inr (.inr ())) s hs)).of_le (by simp)) hφc hxt
      (mul_nonneg hC₀ (abs_nonneg _)) hB
      (fun a b => hdcoeff (.inl (a, b))) (fun k => hdcoeff (.inr (.inl k)))
      (hdcoeff (.inr (.inr ())))
      (fun r hr => norm_iteratedFDeriv_le_finiteChartJetObservation K (m + 2) φ hφ i x hx r hr)
      q hq
    simpa only [C, mul_assoc] using hh

end DifferentialGeometry.Geometry.Operator
