/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatCutCost

/-! # Recovering scalar tests by localized heat comparison -/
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
universe uE
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The proper logarithm lives only on the complement of the added divisor. -/
def nativeOpenLogSlab {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D)
    (W : TopologicalSpace.Opens M) (c T : ℝ) : Prop :=
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
  slabLogLaplacian (solutionOnRestrictOpen S W) (c - T) T

/-- The cutoff, its compact support and its Laplacian integral are on
the ambient manifold even when the logarithm exists only on W. -/
def nativeOpenCutContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  ∀ (W : TopologicalSpace.Opens M) (c T : ℝ), nativeOpenLogSlab S W c T →
    ∀ K : Set M, IsCompact K → K ⊆ (W : Set M) →
    ∀ A : ℝ, 0 < A → ∃ χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      HasCompactSupport χ ∧ tsupport (χ : M → ℝ) ⊆ (W : Set M) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ K, 1 / 2 ≤ χ x) ∧
      ∀ t ∈ Icc 0 T, let g := S.family.metric (c - T + t)
        (∫ x, |ΔG g χ x| ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤ A

/-- At a fixed clock, every compact square error can be made small
eventually. The test is chosen before the domain index. -/
def nativeCutScalarLimitContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (W : TopologicalSpace.Opens M) (O : ℕ → Set M)
      (u : ℕ → M → ℝ) (v : M → ℝ),
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    (∀ j, O j ⊆ (W : Set M)) →
    (∀ j, ∀ x ∈ O j, ContinuousAt (u j) x) → Continuous v →
    (∀ K : Set M, IsCompact K → K ⊆ (W : Set M) → ∀ ε : ℝ, 0 < ε →
      ∃ χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport χ ∧
        (∀ x, 0 ≤ χ x) ∧ (∀ x ∈ K, 1 / 2 ≤ χ x) ∧
        ∀ᶠ j in atTop, tsupport (χ : M → ℝ) ⊆ O j ∧
          (∫ x, χ x * (u j x - v x) ^ 2 ∂μ) ≤ ε) →
    nativeScalarTestLimit g O u v

open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Integral.DivergenceTheorem
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation

local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯
local notation "Met" => SmoothRiemannianMetric II M

omit [SigmaCompactSpace M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma lift_test (W : TopologicalSpace.Opens M)
    (η : C^∞⟮II, W; ℝ⟯) (hs : HasCompactSupport η) (hb : ∀ x, η x ∈ Icc (0 : ℝ) 1) :
    ∃ χ : Sc, HasCompactSupport χ ∧ tsupport (χ : M → ℝ) ⊆ (W : Set M) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x : W, χ x = η x := by
  let f := nativeSublevelLift W η
  have he (x : W) : f x = η x := by
    simp only [f, nativeSublevelLift, dite_eq_left x.property]
  have hz (x : M) (h : x ∉ (W : Set M)) : f x = 0 := dite_eq_right h
  have hc := hs.image (show Continuous (Subtype.val : W → M) from continuous_subtype_val)
  have hi : tsupport f ⊆ (Subtype.val : W → M) '' tsupport (η : W → ℝ) := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    have hx' : x ∈ (W : Set M) := Classical.byContradiction fun h => hx (hz x h)
    refine ⟨⟨x, hx'⟩, subset_tsupport _ ?_, rfl⟩
    exact fun h => hx ((he ⟨x, hx'⟩).trans h)
  have ht : tsupport f ⊆ (W : Set M) :=
    hi.trans (image_subset_iff.mpr fun x _ => x.property)
  have hd : ContMDiff II 𝓘(ℝ) ∞ f := by
    intro x
    by_cases hx : x ∈ (W : Set M)
    · apply (contMDiffAt_subtype_iff (U := W) (x := ⟨x, hx⟩)).mp
      rw [funext he]
      exact η.contMDiff _
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@ht x) hx))
  refine ⟨⟨f, hd⟩, hc.of_isClosed_subset (isClosed_tsupport _) hi, ht, ?_, he⟩
  intro x
  change f x ∈ _
  by_cases h : x ∈ (W : Set M)
  · exact (he ⟨x, h⟩).symm ▸ hb ⟨x, h⟩
  rw [hz x h]
  exact ⟨le_rfl, zero_le_one⟩

private lemma lap_transfer (g : Met) (W : TopologicalSpace.Opens M)
    (η : C^∞⟮II, W; ℝ⟯) (χ : Sc) (hs : tsupport (χ : M → ℝ) ⊆ (W : Set M))
    (he : ∀ x : W, χ x = η x) :
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
    let h := g.restrictOpen W
    (∫ x, |ΔG g χ x| ∂riemannianVolumeMeasure II M g) =
      ∫ x, |ΔG h η x| ∂riemannianVolumeMeasure II W h := by
  intro _σ h
  have ht : tsupport (ΔG g χ) ⊆ (W : Set M) := by
    apply (tsupport_divergence_g_subset g (gradG g χ)).trans
    exact (closure_minimal (support_gradFun_subset g χ) (isClosed_tsupport _)).trans hs
  have hz (x : M) (hx : x ∉ (W : Set M)) : |ΔG g χ x| = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx), abs_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← map_riemannianVolumeMeasure_restrictOpen g W,
    W.isOpenEmbedding'.measurableEmbedding.integral_map]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg abs ?_)
  have h₁ : laplacian (LeviCivita h) h η x = ΔG h η x := laplacian_levi_eq h η.contMDiff x
  have h₂ : laplacian (LeviCivita g) g χ x = ΔG g χ x := laplacian_levi_eq g χ.contMDiff x
  change ΔG g χ x = ΔG h η x
  rw [← h₁, ← h₂, ← funext he]
  exact (laplacian_restrictOpen_of_contMDiffAt g W ((χ.contMDiff x).of_le (by simp))).symm

/-- The same log cutoff works at every time. Its lift has precisely the
same absolute Laplacian integral, with no boundary measure. -/
theorem native_open_cut {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeOpenCutContract S := by
  intro W c T h K hk hw A ha
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
  obtain ⟨L, B, hl, hp, hΔ⟩ := h
  have hK := Topology.IsInducing.subtypeVal.isCompact_preimage' hk
    (show K ⊆ range (Subtype.val : W → M) by rw [Subtype.range_coe]; exact hw)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn L.contMDiff.continuous.continuousOn
  obtain ⟨j, hj⟩ := exists_nat_gt (max (2 * (C + 1)) (2 * B / A))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hj
  have hpos : 0 < (j : ℝ) + 1 := by positivity
  have hcost : 2 * B / ((j : ℝ) + 1) ≤ A := by
    rw [div_le_iff₀ hpos, mul_comm A]
    exact (div_le_iff₀ ha).mp (h₂.le.trans (le_add_of_nonneg_right zero_le_one))
  let η := logCut L j
  have hs : HasCompactSupport η := logCut_support L hp j
  have hb (x : W) : η x ∈ Icc (0 : ℝ) 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hl x)))
  obtain ⟨χ, hχ, hi, hχb, he⟩ := lift_test W η hs hb
  refine ⟨χ, hχ, hi, hχb, ?_, ?_⟩
  · intro x hx
    let y : W := ⟨x, hw hx⟩
    have hy : L y ≤ C := (le_abs_self _).trans (hC y hx)
    obtain ⟨a, ha', he'⟩ := rho_spec.2.2.2.2.2.2
    rw [show χ x = η y from he y]
    change 1 / 2 ≤ rho (-L y + ((j : ℝ) + 1)) / ((j : ℝ) + 1)
    rw [he' _ (by linarith [hl y]), le_div_iff₀ hpos]
    linarith [ha'.2]
  intro t ht g
  rw [lap_transfer g W η χ hi he]
  exact (lap_cost (g.restrictOpen W) L j hs B (hΔ t ht)).2.trans hcost

private lemma supported_product (g : Met) (Q : Sc) (hq : HasCompactSupport Q)
    (f : M → ℝ) (hf : ∀ x ∈ tsupport (Q : M → ℝ), ContinuousAt f x) :
    Integrable (fun x => Q x * f x) (riemannianVolumeMeasure II M g) := by
  refine Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (continuous_iff_continuousAt.mpr fun x => ?_) hq.mul_right
  by_cases h : x ∈ tsupport (Q : M → ℝ)
  · exact Q.contMDiff.continuous.continuousAt.mul (hf _ h)
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  exact ((congrArg (· * f y) hy).trans (zero_mul _)).symm

private lemma young_scalar (g : Met) (Q χ : Sc) (hq : HasCompactSupport Q)
    (hs : HasCompactSupport χ) (hp : ∀ x, 0 ≤ χ x)
    (hk : ∀ x ∈ tsupport (Q : M → ℝ), 1 / 2 ≤ χ x)
    {u v : M → ℝ} (hv : Continuous v)
    (hu : ∀ x ∈ tsupport (Q : M → ℝ), ContinuousAt u x)
    (hu' : ∀ x ∈ tsupport (χ : M → ℝ), ContinuousAt u x)
    {δ : ℝ} (hd : 0 < δ) :
    let μ := riemannianVolumeMeasure II M g
    δ * |(∫ x, u x * Q x ∂μ) - ∫ x, v x * Q x ∂μ| ≤
      (∫ x, χ x * (u x - v x) ^ 2 ∂μ) + δ ^ 2 * ∫ x, Q x ^ 2 ∂μ := by
  intro μ
  have h₁ : Integrable (fun x => u x * Q x) μ := by
    simpa only [mul_comm] using supported_product g Q hq u hu
  have h₂ : Integrable (fun x => v x * Q x) μ := by
    simpa only [mul_comm] using supported_product g Q hq v (fun _ _ => hv.continuousAt)
  have h₃ := supported_product g χ hs (fun x => (u x - v x) ^ 2)
    (fun x h => ((hu' x h).sub hv.continuousAt).pow 2)
  have h₄ : Integrable (fun x => Q x ^ 2) μ := by
    simpa only [sq] using supported_product g Q hq Q
      (fun _ _ => Q.contMDiff.continuous.continuousAt)
  rw [← integral_sub h₁ h₂]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hd.le).trans ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h₃ (h₄.const_mul _)]
  refine integral_mono ((h₁.sub h₂).abs.const_mul _) (h₃.add (h₄.const_mul _)) ?_
  intro x
  change δ * |u x * Q x - v x * Q x| ≤ χ x * (u x - v x) ^ 2 + δ ^ 2 * Q x ^ 2
  by_cases h : x ∈ tsupport (Q : M → ℝ)
  · have he := sq_nonneg (|u x - v x| - δ * |Q x|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at he
    rw [← sub_mul, abs_mul]
    linarith only [he, mul_le_mul_of_nonneg_right (hk x h) (sq_nonneg (u x - v x)),
      mul_nonneg (sq_nonneg δ) (sq_nonneg (Q x))]
  rw [image_eq_zero_of_notMem_tsupport h, mul_zero, mul_zero, sub_self, abs_zero, mul_zero]
  exact add_nonneg (mul_nonneg (hp x) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Young's inequality with a small parameter converts the square cost
into convergence against each fixed compact test. -/
theorem native_cut_scalar_limit (g : Met) : nativeCutScalarLimitContract g := by
  intro W O u v μ ho hu hv h Q hq hO
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let H := ∫ x, Q x ^ 2 ∂μ
  have hn : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  let δ := ε / (2 * (H + 1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (2 * (H + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨j, hj⟩ := hO.exists
  obtain ⟨χ, hs, hp, hk, he'⟩ := h _ hq (hj.trans (ho j)) (δ * ε / 2) (by positivity)
  filter_upwards [he', hO] with j' hj' hjQ
  rw [Real.dist_eq]
  have ha := young_scalar g Q χ hq hs hp hk hv (fun x hx => hu j' x (hjQ hx))
    (fun x hx => hu j' x (hj'.1 hx)) hd
  refine lt_of_mul_lt_mul_left (ha.trans_lt ?_) hd.le
  refine lt_of_le_of_lt (add_le_add_left hj'.2 _) ?_
  change δ * ε / 2 + δ ^ 2 * H < δ * ε
  rw [← he]
  linarith only [sq_pos_of_pos hd]

end DifferentialGeometry.PDE.RicciFlow
end
