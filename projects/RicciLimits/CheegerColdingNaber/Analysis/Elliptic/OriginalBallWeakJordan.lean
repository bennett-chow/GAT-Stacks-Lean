/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalHarmonicExteriorWeakVariation
import CheegerColdingNaber.Geometry.Comparison.OriginalBallWeakCutoffGlobal
import CheegerColdingNaber.Analysis.Elliptic.OriginalPrefixJordan
import CheegerColdingNaber.Geometry.Comparison.HigherOrderBallVolume
import CheegerColdingNaber.Analysis.Elliptic.HarmonicExteriorDistribution
import CheegerColdingNaber.Analysis.Elliptic.LocalHarmonicExteriorJordanNormalized
import CheegerColdingNaber.Geometry.Metric.UniformGradientGramDetIntegral
import CheegerColdingNaber.Analysis.Elliptic.UniformJordanOuterErrors
import CheegerColdingNaber.Analysis.Elliptic.DegreeOneJordanAbsolute
import CheegerColdingNaber.Geometry.Metric.GradientGramSquareMean
import CheegerColdingNaber.Geometry.Metric.HessianIntegrability

/-! Normalized entire-domain variation in the original ambient volume. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.DivergenceTheorem Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A tolerance depending only on the dimension, degree and target error
controls full original-ball Jordan variation. The weak cutoff is constructed. -/
theorem exists_pos_original_ball_jordan_variation_lt_of_gradient_bound
    (k : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g) (o : M),
    let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
      isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
    ∀ (u : Fin k → M → ℝ)
    (_ : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    (_ : ∀ a, ∀ x ∈ U, laplacian (LeviCivita g) g (u a) x = 0)
    (_ : ∀ x ∈ U, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 1 + δ)
    (_ : ricciBoundedBelowOn g U (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ))),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ∀ a b : Fin k, IntegrableOn (fun x =>
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2)
        U (riemannianVolumeMeasure I M g))
    (_ : ∀ a : Fin k, IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g (u a) x))
      U (riemannianVolumeMeasure I M g))
    (_ : ∀ a b : Fin k, (∫ x in U,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real U)
    (_ : ∀ a : Fin k, 4 * (∫ x in U, normSq0S g x 2 (hessTensorAt g (u a) x)
      ∂riemannianVolumeMeasure I M g) ≤ δ ^ 2 * (riemannianVolumeMeasure I M g).real U),
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    letI : MeasurableSpace U := borel U
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : M → ℝ := fun x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u a) x)‖;
    ∃ P N : Measure U, P.Regular ∧ N.Regular ∧
      IsFiniteMeasureOnCompacts P ∧ IsFiniteMeasureOnCompacts N ∧ P ⟂ₘ N ∧
      N ≪ riemannianVolumeMeasure I U (g.restrictOpen U) ∧
      N.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0 ∧
      P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U))
        (frontier {x : U | q (x : M) = 0})ᶜ = 0 ∧
      ((P + N) ((Subtype.val : U → M) ⁻¹' riemannianBallOf g o (3 / 2))).toReal /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (3 / 2)) < θ ∧
      (k = 1 → P.singularPart (riemannianVolumeMeasure I U (g.restrictOpen U)) = 0) ∧
      ∀ φ : C^∞⟮I, U; ℝ⟯, HasCompactSupport (φ : U → ℝ) →
        (∫ x : U, q (x : M) * ΔG (g.restrictOpen U) φ x
          ∂riemannianVolumeMeasure I U (g.restrictOpen U)) =
          (∫ x, φ x ∂P) - ∫ x, φ x ∂N := by
  obtain ⟨C₀, hC₀, hdet⟩ :=
    exists_nonneg_integral_gradient_gram_det_error_le_entries_uniform
      (I := I) k (L := 2) (by norm_num)
  let n := Module.finrank ℝ E
  let R : ℝ := ((n - 1 : ℕ) : ℝ)
  let V := hyperbolicRadialVolume 1 (n - 1) 2 / hyperbolicRadialVolume 1 (n - 1) (3 / 2)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hV : 0 < V := div_pos
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
  let D := 4 * Analysis.CutoffProfile.derivBound * (4 * R / 3 + R) +
    16 * Analysis.CutoffProfile.derivBound
  have hD : 0 ≤ D := by
    have := Analysis.CutoffProfile.derivBound_nonneg
    dsimp only [D]
    positivity
  let ε := fun d : ℝ => C₀ * (k : ℝ) ^ 2 * (d * (V + 1))
  let τ := fun d : ℝ => (k : ℝ) * d ^ 2 * V
  let J := fun d : ℝ => D * ((1 + d) ^ k - 1 + ε d) +
    2 * (k : ℝ) * (R * d) * (1 + ε d) +
    2 * (1 + d) ^ (k - 2) * (k : ℝ) * τ d
  let F := fun d : ℝ => V * J d
  have hc : Continuous F := by dsimp only [F, J, ε, τ]; fun_prop
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) θ hθ
  let δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hsmall : F δ < θ := by
    have hh := hclose (x := δ) (by
      have hd : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hδ] using hd)
    have hz : F 0 = 0 := by simp [F, J, ε, τ]
    rw [hz, Real.dist_eq, sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o
  dsimp only
  intro u hu hharm hL hRic
  let U : TopologicalSpace.Opens M := ⟨riemannianBallOf g o 2,
    isOpen_lt (continuous_riemannianEDist g o) continuous_const⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hGi hHi hG hH
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let K := riemannianClosedBallOf g o (15 / 8)
  let A := riemannianBallOf g o (3 / 2)
  have hA : IsOpen A := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact K := hg.closedEBall_isCompact o (15 / 8)
  have hKU : K ⊆ U := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have hAK : A ⊆ K := by
    intro x hx
    exact hx.le.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  obtain ⟨_, hApos, _, hKA, hBK⟩ := higher_order_original_ball_volume_constants
    g hg o hδ1 hRic hAK hKU
  have hKpos : 0 < μ.real K := hApos.trans_le (measureReal_mono hAK hK.measure_lt_top.ne)
  let e := δ * (V + 1)
  have he0 : 0 ≤ e := mul_nonneg hδ.le (by linarith)
  have hs : δ ^ 2 * V ≤ e ^ 2 := by
    dsimp [e]
    nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (sq_nonneg V)]
  have hsq (a b : Fin k) : (∫ x in K,
      (g.inner x (gradFun g (u a) x) (gradFun g (u b) x) - if a = b then 1 else 0) ^ 2 ∂μ) ≤
      e ^ 2 * μ.real K := by
    apply (setIntegral_mono_set (hGi a b) (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall hKU)).trans
    apply (hG a b).trans
    calc
      _ ≤ δ ^ 2 * (V * μ.real K) := mul_le_mul_of_nonneg_left hBK (sq_nonneg _)
      _ = (δ ^ 2 * V) * μ.real K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs measureReal_nonneg
  have hgram : (∫ x in K, |Matrix.det (Matrix.of fun a b : Fin k =>
      g.inner x (gradFun g (u a) x) (gradFun g (u b) x)) - 1| ∂μ) ≤ ε δ * μ.real K := by
    apply (hdet M g u U.isOpen hu hK hKU
      (fun x hx a => (hL x (hKU hx) a).trans (by linarith))).trans
    have hh := sum_integral_abs_gradient_gram_error_le_of_square_mean
      g u U.isOpen hu hK hKU he0 hKpos hsq
    have hh' := mul_le_mul_of_nonneg_left hh hC₀
    convert hh' using 1
    dsimp only [ε, e]
    ring
  have hHsingle (a : Fin k) : (∫ x in K, normSq0S g x 2 (hessTensorAt g (u a) x) ∂μ) ≤
      (δ ^ 2 * V) * μ.real K := by
    apply (setIntegral_mono_set (hHi a)
      (Eventually.of_forall (fun x => normSq0S_nonneg g x 2 _))
      (Eventually.of_forall hKU)).trans
    have hh := hH a
    have hn : 0 ≤ ∫ x in U, normSq0S g x 2 (hessTensorAt g (u a) x) ∂μ :=
      integral_nonneg (fun x => normSq0S_nonneg g x 2 _)
    have hm := mul_le_mul_of_nonneg_left hBK (sq_nonneg δ)
    change 4 * (∫ x in U, normSq0S g x 2 (hessTensorAt g (u a) x) ∂μ) ≤
      δ ^ 2 * μ.real U at hh
    change δ ^ 2 * μ.real U ≤ δ ^ 2 * (V * μ.real K) at hm
    change (∫ x in U, normSq0S g x 2 (hessTensorAt g (u a) x) ∂μ) ≤ _
    nlinarith only [hh, hn, hm]
  have hHK (a : Fin k) : IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g (u a) x)) K μ :=
    integrableOn_normSq_hessTensorAt_of_contMDiffOn g U.isOpen hK hKU Subset.rfl (hu a)
  have hhess : (∫ x in K, ∑ a, normSq0S g x 2 (hessTensorAt g (u a) x) ∂μ) ≤
      τ δ * μ.real K := by
    rw [integral_finsetSum _ (fun a _ => hHK a)]
    apply (Finset.sum_le_sum (fun a _ => hHsingle a)).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [τ]
    nlinarith
  have hRic' : ricciBoundedBelowOn g U (-(R * δ)) := by
    simpa only [mul_neg] using! hRic
  have hκ : 0 ≤ R * δ := mul_nonneg hR hδ.le
  have hRicCut : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(1 : ℝ) ^ 2)) := by
    intro x hx v
    have hh := hRic' x hx v
    have hv := metric_inner_self_nonneg g x v
    have hm : R * δ ≤ R := mul_le_of_le_one_right hR hδ1
    change -(R * δ) * g.inner x v v ≤ ricciTensor g x v v at hh
    change (R * (-(1 : ℝ) ^ 2)) * g.inner x v v ≤ ricciTensor g x v v
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hm) hv]
  let χ := fun x => Analysis.CutoffProfile.value (4 * (riemannianEDistOf g o x).toReal - 5)
  obtain ⟨_, hχsupp, hχ01, hχone, hχlip⟩ := original_ball_cutoff_compact_lipschitz g hg o
  have hχK : tsupport χ ⊆ interior K := by
    apply hχsupp.trans
    have hball : riemannianBallOf g o (15 / 8) ⊆ interior K :=
      (isOpen_lt (continuous_riemannianEDist g o) continuous_const).subset_interior_iff.mpr
        (fun x hx => (show riemannianEDistOf g o x ≤ ENNReal.ofReal (15 / 8) from hx.le))
    apply Subset.trans _ hball
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  obtain ⟨P, N, hPr, hNr, hPf, hNf, hPN, hN, hNs, hPs, hmass, ht⟩ :=
    exists_locallyFinite_jordan_harmonic_exterior_on_open_weak_variation_le
      g U u hu hharm (L := 1 + δ) (by linarith) hκ hL hRic'
      hK hKU hA hAK hD
      (Λ := ⟨4 * Analysis.CutoffProfile.derivBound,
        mul_nonneg (by norm_num) Analysis.CutoffProfile.derivBound_nonneg⟩)
      (by
        intro x y
        have hh := hχlip x y
        convert hh using 1
        congr 1
        exact ENNReal.ofReal_coe_nnreal.symm)
      hχK (fun x => (hχ01 x).1) (fun x => (hχ01 x).2)
      (fun x hx => hχone (show riemannianEDistOf g o x ≤ ENNReal.ofReal (3 / 2) from hx.le))
      (fun x _ => by
        have hh := exists_lower_original_ball_cutoff_support g hg o
          (by norm_num : (0 : ℝ) ≤ 1) hRicCut x
        simpa only [D, R, n, mul_one] using hh) hgram hhess
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : P.Regular := hPr
  let : N.Regular := hNr
  have hJac : N ≪ riemannianVolumeMeasure I U (g.restrictOpen U) :=
    (Measure.absolutelyContinuous_of_le hN).trans (withDensity_absolutelyContinuous _ _)
  refine ⟨P, N, hPr, hNr, hPf, hNf, hPN, hJac, hNs, hPs, ?_, ?_, ht⟩
  · have hJ : 0 ≤ J δ := by
      have hpow : 1 ≤ (1 + δ) ^ k := one_le_pow₀ (by linarith)
      have he : 0 ≤ ε δ := by dsimp only [ε]; positivity
      have ht : 0 ≤ τ δ := by dsimp only [τ]; positivity
      dsimp only [J]
      positivity
    have hm : ((P + N) ((Subtype.val : U → M) ⁻¹' A)).toReal ≤ J δ * μ.real K :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hJ measureReal_nonneg) hmass
    have hm' : ((P + N) ((Subtype.val : U → M) ⁻¹' A)).toReal ≤
        (V * J δ) * μ.real A := by
      apply hm.trans
      have hh := mul_le_mul_of_nonneg_left hKA hJ
      nlinarith only [hh]
    exact ((div_le_iff₀ hApos).mpr hm').trans_lt hsmall
  · intro hk
    subst k
    exact (jordan_measures_degree_one_harmonic_exterior_absolutelyContinuous
      g U u hu hharm hκ hRic' P N hPN ht).2.2.1
end DifferentialGeometry
