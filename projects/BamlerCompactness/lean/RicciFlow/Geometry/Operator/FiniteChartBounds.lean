/-
Copyright (c) 2026 Bennett Chow, Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted), Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GeneratorChart
import RicciFlow.Analysis.Calculus.SpatialJetBounds
import RicciFlow.Analysis.Manifold.ChartJetObservation
import RicciFlow.Geometry.Operator.Laplacian.FiniteRegularity
import RicciFlow.Analysis.Calculus.UniformTimeJets
import RicciFlow.Analysis.Calculus.LocalJetProductBounds
import RicciFlow.Analysis.Manifold.ChartJetSub
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

/-!
# Uniform finite chart bounds for the actual evolving generator

On a compact convex time set inside the original open smooth coefficient
collar, the canonical generator has a uniform C^(m+2) to C^m bound and a
Lipschitz time modulus. Both are chosen before the actual finite-regularity
scalar input. The same fixed compact chart cores are used on both sides.

## Uniform finite-chart bounds for the actual evolving generator

The canonical Levi-Civita Laplacian minus the actual potential acts on finite
C^(m+2) inputs. One geometry-dependent constant controls both the C^m output
and its time difference on the original compact convex time set. Coordinate
basis norms are retained, and no extension past the time endpoints is used.

## Provenance
This path was added independently on two lineages. The first part is the
main lineage text; the second part is the KernelFoundations text at
the earlier revision. The two parts share no declaration name, and each keeps its own
section, namespace and variables.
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

end

noncomputable section
open Set Bundle Manifold Filter ChartedSpace
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private abbrev GeneratorTerm (n : ℕ) :=
  (Fin n × Fin n) ⊕ ((Fin n × Fin n × Fin n) ⊕ Unit)

private def generatorCoefficient (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (a : M) : GeneratorTerm (Module.finrank ℝ E) → ℝ → E → ℝ
  | .inl ij => fun t x => chartInvGramOnE (g t) a ij.1 ij.2 x
  | .inr (.inl ijk) => fun t x =>
      -(chartInvGramOnE (g t) a ijk.1 ijk.2.1 x * chartChristoffel (g t) a ijk.1 ijk.2.1 ijk.2.2 x)
  | .inr (.inr _) => fun t x => -Q t ((extChartAt I a).symm x)

private def generatorDerivative (f : E → ℝ) : GeneratorTerm (Module.finrank ℝ E) → E → ℝ
  | .inl ij => partialDeriv ij.1 (partialDeriv ij.2 f)
  | .inr (.inl ijk) => partialDeriv ijk.2.2 f
  | .inr (.inr _) => f

private theorem generator_chart_formula (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) (t : ℝ) (a : M) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ) {y : E} (hy : y ∈ (extChartAt I a).target) :
    laplacian (LeviCivita (g t)) (g t) φ ((extChartAt I a).symm y) -
        Q t ((extChartAt I a).symm y) * φ ((extChartAt I a).symm y) =
      ∑ k : GeneratorTerm (Module.finrank ℝ E),
        generatorCoefficient g Q a k t y * generatorDerivative (scalarOnE (I := I) a φ) k y := by
  classical
  rw [laplacian_eq_chart_hessian_trace_of_contMDiffOn_two (g t) a isOpen_univ
    hφ.contMDiffOn (mem_univ _) (by
      simpa only [extChartAt_source] using (extChartAt I a).map_target hy)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
    generatorCoefficient, generatorDerivative, chartHessianTensor_def,
    chartIteratedPartialDeriv_def, (extChartAt I a).right_inv hy, chartInvGramOnE,
    scalarOnE_def, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib,
    neg_mul, Finset.sum_neg_distrib, mul_assoc]
  ring

omit [T2Space M] in
private theorem generator_coefficients_contDiffOn (g : ℝ → SmoothRiemannianMetric I M)
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hconv : Convex ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    (a : M) (k : GeneratorTerm (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (Function.uncurry (generatorCoefficient g Q a k))
      (J ×ˢ (extChartAt I a).target) := by
  have hA (i j : Fin (Module.finrank ℝ E)) :=
    chartInvGramOnE_contDiffOn_of_contMDiffOn g hg a i j
  have hΓ (i j l : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartChristoffel (g p.1) a i j l p.2)
      (J ×ˢ (extChartAt I a).target) := by
    by_cases hsingle : J.Subsingleton
    · intro p hp
      have hspace := chartChristoffel_contDiffOn_interior (g p.1) a i j l
      rw [(isOpen_extChartAt_target a).interior_eq] at hspace
      have hs : ContDiffOn ℝ ∞ (fun z : ℝ × E => chartChristoffel (g p.1) a i j l z.2)
          (J ×ˢ (extChartAt I a).target) :=
        hspace.comp contDiffOn_snd (fun z hz => hz.2)
      exact (hs.congr (fun z hz => by rw [hsingle hz.1 hp.1])) p hp
    · have hJD : UniqueDiffOn ℝ J := uniqueDiffOn_convex hconv
        (hconv.nontrivial_iff_nonempty_interior.mp (not_subsingleton_iff.mp hsingle))
      simpa only [(isOpen_extChartAt_target a).interior_eq] using
        chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg hJD a i j l
  simp only [(isOpen_extChartAt_target a).interior_eq] at hA
  rcases k with ij | ijk | u
  · exact hA ij.1 ij.2
  · exact ((hA ijk.1 ijk.2.1).mul (hΓ ijk.1 ijk.2.1 ijk.2.2)).neg
  · have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun z : ℝ × E => (z.1, (extChartAt I a).symm z.2))
        (J ×ˢ (extChartAt I a).target) :=
      contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm (I := I) a).comp
        contMDiffOn_snd (fun _ hz => hz.2))
    have h := hQ.comp hmap (fun z hz => ⟨hz.1, mem_univ _⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn.neg



private theorem generatorDerivative_contDiffOn {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (m : ℕ) (hf : ContDiffOn ℝ (m + 2) f U)
    (k : GeneratorTerm (Module.finrank ℝ E)) :
    ContDiffOn ℝ m (generatorDerivative f k) U := by
  have hfirst (j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ (m + 1) (partialDeriv j f) U := by
    apply contDiffOn_partialDeriv_of_isOpen hU (m + 1)
    convert hf using 1
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rcases k with ij | ijk | u
  · exact contDiffOn_partialDeriv_of_isOpen hU m (hfirst ij.2) ij.1
  · exact (hfirst ijk.2.2).of_le (by simp)
  · exact hf.of_le (by simp)

private theorem generatorDerivative_jet_bound {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (m : ℕ) (hf : ContDiffOn ℝ (m + 2) f U)
    {x : E} (hx : x ∈ U) {D B : ℝ} (hD : 1 ≤ D) (hB : 0 ≤ B)
    (hb : ∀ j : Fin (Module.finrank ℝ E), ‖chartModelBasis E j‖ ≤ D)
    (hjet : ∀ j : ℕ, j ≤ m + 2 → ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (k : GeneratorTerm (Module.finrank ℝ E)) (q : ℕ) (hq : q ≤ m) :
    ‖iteratedFDeriv ℝ q (generatorDerivative f k) x‖ ≤ D ^ 2 * B := by
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hDD : D ≤ D ^ 2 := by nlinarith
  have hD1 : 1 ≤ D ^ 2 := hD.trans hDD
  rcases k with ij | ijk | u
  · have hs : ContDiffOn ℝ (q + 2) f U := hf.of_le (by exact_mod_cast Nat.add_le_add_right hq 2)
    have h := norm_iteratedFDerivWithin_two_partialDeriv_le_of_contDiffOn hU q hs ij.1 ij.2 hx
    simp_rw [iteratedFDerivWithin_of_isOpen _ hU hx] at h
    calc
      _ ≤ (‖chartModelBasis E ij.1‖ * ‖chartModelBasis E ij.2‖) *
          ‖iteratedFDeriv ℝ (q + 2) f x‖ := h
      _ ≤ (‖chartModelBasis E ij.1‖ * ‖chartModelBasis E ij.2‖) * B :=
        mul_le_mul_of_nonneg_left (hjet (q + 2) (by omega))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ D ^ 2 * B := mul_le_mul_of_nonneg_right
        (by simpa only [pow_two] using mul_le_mul (hb ij.1) (hb ij.2) (norm_nonneg _) hD0) hB
  · have hs : ContDiffOn ℝ (q + 1) f U := hf.of_le (by exact_mod_cast (show q + 1 ≤ m + 2 by omega))
    have h := norm_iteratedFDerivWithin_partialDeriv_le_of_contDiffOn hU q hs ijk.2.2 hx
    simp_rw [iteratedFDerivWithin_of_isOpen _ hU hx] at h
    exact h.trans ((mul_le_mul (hb ijk.2.2) (hjet (q + 1) (by omega))
      (norm_nonneg _) hD0).trans (mul_le_mul_of_nonneg_right hDD hB))
  · exact (hjet q (by omega)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hD1 hB)

private theorem generator_sum_jet_bound {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (m : ℕ) (hf : ContDiffOn ℝ (m + 2) f U)
    (a : GeneratorTerm (Module.finrank ℝ E) → E → ℝ)
    (ha : ∀ k, ContDiffOn ℝ m (a k) U)
    {x : E} (hx : x ∈ U) {A D B : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D) (hB : 0 ≤ B)
    (hb : ∀ j : Fin (Module.finrank ℝ E), ‖chartModelBasis E j‖ ≤ D)
    (hajet : ∀ k, ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j (a k) x‖ ≤ A)
    (hjet : ∀ j : ℕ, j ≤ m + 2 → ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (q : ℕ) (hq : q ≤ m) :
    ‖iteratedFDeriv ℝ q (fun y => ∑ k, a k y * generatorDerivative f k y) x‖ ≤
      (Fintype.card (GeneratorTerm (Module.finrank ℝ E)) : ℝ) * 2 ^ m * A * D ^ 2 * B := by
  classical
  have hd (k : GeneratorTerm (Module.finrank ℝ E)) := generatorDerivative_contDiffOn hU m hf k
  have hsum (k : GeneratorTerm (Module.finrank ℝ E)) (_ : k ∈ Finset.univ) :
      ContDiffAt ℝ q (fun y => a k y * generatorDerivative f k y) x :=
    (((ha k).mul (hd k)).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hq)
  rw [iteratedFDeriv_fun_sum_apply hsum]
  calc
    _ ≤ ∑ k, ‖iteratedFDeriv ℝ q (fun y => a k y * generatorDerivative f k y) x‖ := norm_sum_le _ _
    _ ≤ ∑ _k : GeneratorTerm (Module.finrank ℝ E), 2 ^ m * A * (D ^ 2 * B) := by
      apply Finset.sum_le_sum
      intro k _
      have h := Analysis.Calculus.norm_iteratedFDeriv_mul_le_of_jet_bounds hU hx q
        ((ha k).of_le (by exact_mod_cast hq)) ((hd k).of_le (by exact_mod_cast hq)) hA
        (fun j hj => hajet k j (hj.trans hq))
        (fun j hj => generatorDerivative_jet_bound hU m hf hx hD hB hb hjet k j (hj.trans hq))
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq) hA)
        (mul_nonneg (sq_nonneg _) hB))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring



/-- On fixed compact chart cores, the actual evolving generator has a uniform
two-derivative-loss bound and a linear time modulus, both chosen before the input.
Only joint smoothness within the original compact convex time set is required. -/
theorem exists_finiteChartJet_generator_bounds
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J : Set ℝ} (hJ : IsCompact J) (hconv : Convex ℝ J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J ×ˢ univ))
    {ι : Type*} [Fintype ι] (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    ∃ C ≥ 0, ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ,
      ∃ hA : ∀ t ∈ J, ContMDiff I 𝓘(ℝ, ℝ) m
          (fun x => laplacian (LeviCivita (g t)) (g t) φ x - Q t x * φ x),
        (∀ t (ht : t ∈ J),
          ‖finiteChartJetObservation K m
              (fun x => laplacian (LeviCivita (g t)) (g t) φ x - Q t x * φ x) (hA t ht)‖ ≤
            C * ‖finiteChartJetObservation K (m + 2) φ hφ‖) ∧
        ∀ s (hs : s ∈ J) t (ht : t ∈ J),
          ‖finiteChartJetObservation K m
              (fun x => laplacian (LeviCivita (g t)) (g t) φ x - Q t x * φ x) (hA t ht) -
            finiteChartJetObservation K m
              (fun x => laplacian (LeviCivita (g s)) (g s) φ x - Q s x * φ x) (hA s hs)‖ ≤
            C * |t - s| * ‖finiteChartJetObservation K (m + 2) φ hφ‖ := by
  classical
  have hcoeff (i : ι) (k : GeneratorTerm (Module.finrank ℝ E)) :=
    generator_coefficients_contDiffOn g Q hconv hg hQ (K i).center k
  obtain ⟨A, hA0, hbound, hdiff⟩ :=
    Analysis.Calculus.exists_uniform_spatial_jet_bound_and_time_lipschitz
      (ι := ι × GeneratorTerm (Module.finrank ℝ E)) hJ hconv
      (fun p => isOpen_extChartAt_target (K p.1).center)
      (fun p => (K p.1).isCompact) (fun p => (K p.1).subset_target)
      m (fun p => (hcoeff p.1 p.2).of_le (by simp))
  let D : ℝ := 1 + ∑ j : Fin (Module.finrank ℝ E), ‖chartModelBasis E j‖
  have hD : 1 ≤ D := by
    dsimp only [D]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (chartModelBasis E j))]
  have hb (j : Fin (Module.finrank ℝ E)) : ‖chartModelBasis E j‖ ≤ D := by
    have h := Finset.single_le_sum
      (f := fun k : Fin (Module.finrank ℝ E) => ‖chartModelBasis E k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    dsimp only [D]
    linarith
  let C : ℝ := (Fintype.card (GeneratorTerm (Module.finrank ℝ E)) : ℝ) * 2 ^ m * A * D ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro φ hφ
  let B := ‖finiteChartJetObservation K (m + 2) φ hφ‖
  have hB : 0 ≤ B := by
    change 0 ≤ (‖finiteChartJetObservation K (m + 2) φ hφ‖₊ : ℝ)
    exact NNReal.coe_nonneg _
  let Aφ (t : ℝ) (x : M) := laplacian (LeviCivita (g t)) (g t) φ x - Q t x * φ x
  have hφtwo : ContMDiff I 𝓘(ℝ, ℝ) 2 φ := hφ.of_le (by simp)
  have hAt (t : ℝ) (ht : t ∈ J) : ContMDiff I 𝓘(ℝ, ℝ) m (Aφ t) := by
    have hQt : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Q t) := by
      rw [← contMDiffOn_univ]
      exact hQ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        (fun _ _ => ⟨ht, mem_univ _⟩)
    exact (contMDiff_laplacian_leviCivita_of_contMDiff_add_two (g t) m (by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hφ)).sub
      ((hQt.of_le (by simp)).mul (hφ.of_le (by simp)))
  have hφc (i : ι) : ContDiffOn ℝ (m + 2)
      (scalarOnE (I := I) (K i).center φ) (extChartAt I (K i).center).target := by
    change ContDiffOn ℝ (m + 2) (φ ∘ (extChartAt I (K i).center).symm)
      (extChartAt I (K i).center).target
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) (n := (m + 2 : ℕ))
        (K i).center)).contDiffOn
  have hφb (i : ι) (x : E) (hx : x ∈ (K i).carrier) (j : ℕ) (hj : j ≤ m + 2) :
      ‖iteratedFDeriv ℝ j (scalarOnE (I := I) (K i).center φ) x‖ ≤ B :=
    norm_iteratedFDeriv_le_finiteChartJetObservation K (m + 2) φ hφ i x hx j hj
  have hac (i : ι) (k : GeneratorTerm (Module.finrank ℝ E)) (t : ℝ) (ht : t ∈ J) :
      ContDiffOn ℝ m (generatorCoefficient g Q (K i).center k t)
        (extChartAt I (K i).center).target :=
    ((hcoeff i k).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hx => ⟨ht, hx⟩)).of_le (by simp)
  have heq (i : ι) (t : ℝ) : EqOn
      (Aφ t ∘ (extChartAt I (K i).center).symm)
      (fun y => ∑ k, generatorCoefficient g Q (K i).center k t y *
        generatorDerivative (scalarOnE (I := I) (K i).center φ) k y)
      (extChartAt I (K i).center).target :=
    fun _ hy => generator_chart_formula g Q t (K i).center hφtwo hy
  refine ⟨hAt, ?_, ?_⟩
  · intro t ht
    apply (norm_finiteChartJetObservation_le_iff K m (Aφ t) (hAt t ht) (mul_nonneg hC hB)).mpr
    intro i x hx q hq
    rw [((heq i t).eventuallyEq_of_mem
      ((isOpen_extChartAt_target (K i).center).mem_nhds
        ((K i).subset_target hx))).iteratedFDeriv ℝ q |>.eq_of_nhds]
    exact generator_sum_jet_bound (isOpen_extChartAt_target (K i).center) m (hφc i)
      (fun k => generatorCoefficient g Q (K i).center k t) (fun k => hac i k t ht)
      ((K i).subset_target hx) hA0 hD hB hb
      (fun k j hj => hbound (i, k) t ht x hx j hj) (hφb i x hx) q hq
  · intro s hs t ht
    rw [← finiteChartJetObservation_sub K m (Aφ t) (Aφ s) (hAt t ht) (hAt s hs)]
    apply (norm_finiteChartJetObservation_le_iff K m (Aφ t - Aφ s) ((hAt t ht).sub (hAt s hs))
      (mul_nonneg (mul_nonneg hC (abs_nonneg _)) hB)).mpr
    intro i x hx q hq
    have he : EqOn ((Aφ t - Aφ s) ∘ (extChartAt I (K i).center).symm)
        (fun y => ∑ k, (generatorCoefficient g Q (K i).center k t y -
          generatorCoefficient g Q (K i).center k s y) *
            generatorDerivative (scalarOnE (I := I) (K i).center φ) k y)
        (extChartAt I (K i).center).target := by
      intro y hy
      change (Aφ t ∘ (extChartAt I (K i).center).symm) y -
        (Aφ s ∘ (extChartAt I (K i).center).symm) y = _
      rw [heq i t hy, heq i s hy, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [(he.eventuallyEq_of_mem
      ((isOpen_extChartAt_target (K i).center).mem_nhds
        ((K i).subset_target hx))).iteratedFDeriv ℝ q |>.eq_of_nhds]
    have hh := generator_sum_jet_bound (isOpen_extChartAt_target (K i).center) m (hφc i)
      (fun k y => generatorCoefficient g Q (K i).center k t y -
        generatorCoefficient g Q (K i).center k s y)
      (fun k => (hac i k t ht).sub (hac i k s hs)) ((K i).subset_target hx)
      (mul_nonneg hA0 (abs_nonneg (t - s))) hD hB hb (by
        intro k j hj
        change ‖iteratedFDeriv ℝ j (generatorCoefficient g Q (K i).center k t -
          generatorCoefficient g Q (K i).center k s) x‖ ≤ A * |t - s|
        rw [iteratedFDeriv_sub_apply (i := j)
          (((hac i k t ht).contDiffAt ((isOpen_extChartAt_target (K i).center).mem_nhds
            ((K i).subset_target hx))).of_le (by exact_mod_cast hj))
          (((hac i k s hs).contDiffAt ((isOpen_extChartAt_target (K i).center).mem_nhds
            ((K i).subset_target hx))).of_le (by exact_mod_cast hj))]
        exact hdiff (i, k) s hs t ht x hx j hj) (hφb i x hx) q hq
    convert hh using 1
    dsimp only [C]
    ring

end RicciFlow.Geometry.Operator

end
