/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPaired
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Compact Green on the open parameter domains -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Green's identity on the parameter domain with the exact
real volume normalization and compact support only on the second trace. -/
def nativeDiscMarkingParameterGreen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S U : Set E) (x : E) : Prop :=
  letI : MeasurableSpace E := borel E
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  ∃ (j : ℕ) (K t : Set E) (μ : Measure E) (v : E → Fin j → E),
    let D := EuclideanSpace ℂ (Fin j)
    0 < j ∧ IsCompact K ∧ K ⊆ U ∧ K ∈ 𝓝 x ∧ t.Countable ∧
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ K ∩ S) ∧
    (∀ i, Measurable (fun z => v z i)) ∧ (∀ z ∈ K ∩ S, Orthonormal ℂ (v z)) ∧
    (∀ᶠ y in 𝓝[K ∩ S] x,
      ∃ (G : D → E) (b : D) (W : Set D), IsOpen W ∧ b ∈ W ∧ Measurable G ∧ G b = y ∧
        ContDiffAt ℝ 1 G b ∧ Function.Injective (fderiv ℝ G b) ∧
        Measure.map G ((volume.restrict W).withDensity
          (fun z => ENNReal.ofReal (LinearMap.normDet (𝕜 := ℝ)
            (U := D) (V := E) (fderiv ℝ G z).toLinearMap))) ≤ μ) ∧
    ∃ (O : t → Set E) (W : t → Set D) (G : t → D → E) (P : t → E → D),
      K ∩ S ⊆ ⋃ a, O a ∧
      ∀ a, IsOpen (O a) ∧ IsOpen (W a) ∧ G a '' W a = S ∩ O a ∧
        Measurable (G a) ∧ Measurable (P a) ∧
        (∀ z ∈ O a, ContDiffAt ℂ 2 (P a) z) ∧
        (∀ b ∈ W a, ContDiffAt ℂ 2 (G a) b ∧ P a (G a b) = b ∧
          Function.Injective (fderiv ℂ (G a) b) ∧
          (G a b ∈ K → Submodule.span ℂ (range (v (G a b))) =
            LinearMap.range (fderiv ℂ (G a) b).toLinearMap)) ∧
        (let A := fderiv ℝ (G a)
         let J := fun u => (A u).toLinearMap.normDet
         (∀ b ∈ W a, ContDiffAt ℝ 1 J b ∧ 0 < J b) ∧
         ∀ f : E → ℝ, ∃ Y : D → D, ∀ b ∈ W a, G a b ∈ K →
           ContDiffAt ℝ 2 f (G a b) →
           ContDiffAt ℝ 1 Y b ∧
           (∀ w, inner ℝ (A b (Y b)) (A b w) = fderiv ℝ f (G a b) (A b w)) ∧
           LinearMap.trace ℝ D (fderiv ℝ (fun c => J c • Y c) b).toLinearMap =
             J b * nativeDiscPlaneTrace v f (G a b)) ∧
        (let R := W a ∩ G a ⁻¹' interior K
         let J := fun u => (fderiv ℝ (G a) u).toLinearMap.normDet
         let Q := fun (f g : E → ℝ) b => f (G a b) * (J b * nativeDiscPlaneTrace v g (G a b))
         IsOpen R ∧ ∀ f g : E → ℝ,
           (∀ b ∈ R, ContDiffAt ℝ 2 f (G a b)) → (∀ b ∈ R, ContDiffAt ℝ 2 g (G a b)) →
           (∃ C : Set D, IsCompact C ∧ C ⊆ R ∧ ∀ b ∈ R, g (G a b) ≠ 0 → b ∈ C) →
           IntegrableOn (Q f g) R ∧ IntegrableOn (Q g f) R ∧
             (∫ b in R, Q f g b) = ∫ b in R, Q g f b) ∧
        μ.restrict (O a) = Measure.map (G a)
          ((volume.restrict (W a ∩ G a ⁻¹' K)).withDensity
            (fun b => ENNReal.ofReal (LinearMap.normDet (𝕜 := ℝ)
              (U := D) (V := E) (fderiv ℝ (G a) b).toLinearMap)))

/-- Use the tangent pairing and a compact divergence on the
open parameter domain inside the compact neighborhood. -/
def nativeDiscMarkingIntegralContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingDivergence S U x → nativeDiscMarkingParameterGreen S U x

open private flux_trace from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFlux

section
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]

private lemma compact_direction (f : D → ℝ) (v : D) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    Integrable (fun x => fderiv ℝ f x v) ∧ (∫ x, fderiv ℝ f x v) = 0 := by
  have hd := (hf.fderiv_right (m := 0) (by decide)).continuous.clm_apply
    (continuous_const (y := v))
  have hi := hd.integrable_of_hasCompactSupport (μ := volume) (hc.fderiv_apply ℝ v)
  refine ⟨hi, ?_⟩
  have hfI : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hi) (by simpa using hfI)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hf.differentiable one_ne_zero _)
  simpa using h

private lemma compact_divergence (Y : D → D) (hy : ContDiff ℝ 1 Y)
    (hc : HasCompactSupport Y) :
    (∫ b, LinearMap.trace ℝ D (fderiv ℝ Y b).toLinearMap) = 0 := by
  let e := stdOrthonormalBasis ℝ D
  let L := fun i => (e.toBasis.coord i).toContinuousLinearMap
  let f := fun i => L i ∘ Y
  have h (i) := compact_direction (f i) (e i) ((L i).contDiff.comp hy)
    (hc.comp_left (g := L i) (_root_.map_zero _))
  have ht (b) : LinearMap.trace ℝ D (fderiv ℝ Y b).toLinearMap =
      ∑ i, fderiv ℝ (f i) b (e i) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    unfold f
    rw [fderiv_comp _ (L i).differentiableAt (hy.differentiable one_ne_zero b),
      ContinuousLinearMap.fderiv]
    rfl
  simp_rw [ht]
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact Finset.sum_eq_zero fun i _ => (h i).2
end

section
variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {R C : Set D}

omit [NormedSpace ℝ D] [NormedSpace ℝ F] in
private lemma zero_off {g : D → F} (hr : IsOpen R) (hc : IsCompact C)
    (hs : ∀ b ∈ R, b ∉ C → g b = 0) {b} (hb : b ∈ R) (hn : b ∉ C) :
    g =ᶠ[𝓝 b] fun _ => 0 := by
  filter_upwards [hr.mem_nhds hb, hc.isClosed.isOpen_compl.mem_nhds hn] with c hc' hn'
  exact hs c hc' hn'

private lemma extend_zero {g : D → F} {n : ℕ∞ω} (hr : IsOpen R) (hc : IsCompact C)
    (hcr : C ⊆ R) (hs : ∀ b ∈ R, b ∉ C → g b = 0)
    (hd : ∀ b ∈ R, ContDiffAt ℝ n g b) :
    ContDiff ℝ n (R.indicator g) ∧ HasCompactSupport (R.indicator g) ∧
      ∀ b ∉ C, R.indicator g =ᶠ[𝓝 b] fun _ => 0 := by
  have he (b) (hb : b ∉ C) : R.indicator g b = 0 := by
    by_cases h : b ∈ R
    · rw [indicator_of_mem h, hs b h hb]
    · exact indicator_of_notMem h _
  have hz (b) (hb : b ∉ C) : R.indicator g =ᶠ[𝓝 b] fun _ => 0 := by
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hb] with c h
    exact he c h
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, HasCompactSupport.of_support_subset_isCompact hc
    (fun b hb => Classical.byContradiction fun hn => hb (he b hn)), hz⟩
  intro b
  by_cases hb : b ∈ R
  · apply (hd b hb).congr_of_eventuallyEq
    filter_upwards [hr.mem_nhds hb] with c h
    exact indicator_of_mem h _
  · exact contDiffAt_const.congr_of_eventuallyEq (hz b (mt (@hcr b) hb))
end

section
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] {R C : Set D}

private lemma chart_divergence {X : D → D} (hr : IsOpen R) (hc : IsCompact C)
    (hcr : C ⊆ R) (hs : ∀ b ∈ R, b ∉ C → X b = 0)
    (hd : ∀ b ∈ R, ContDiffAt ℝ 1 X b) :
    (∫ b in R, LinearMap.trace ℝ D (fderiv ℝ X b).toLinearMap) = 0 := by
  obtain ⟨he, hk, hz⟩ := extend_zero hr hc hcr hs hd
  have hh := compact_divergence _ he hk
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := R) (by
    intro b hb
    rw [(hz b (mt (@hcr b) hb)).fderiv_eq, fderiv_const_apply]
    exact _root_.map_zero (LinearMap.trace ℝ D))] at hh
  refine Eq.trans (setIntegral_congr_fun hr.measurableSet ?_) hh
  intro b hb
  have heq : X =ᶠ[𝓝 b] R.indicator X := by
    filter_upwards [hr.mem_nhds hb] with c hc'
    exact (indicator_of_mem hc' _).symm
  dsimp only
  rw [heq.fderiv_eq]

private lemma green_integrable (f : D → ℝ) (Y : D → D) (T : D → ℝ)
    (hr : IsOpen R) (hc : IsCompact C) (hcr : C ⊆ R)
    (hf : ∀ b ∈ R, ContDiffAt ℝ 1 f b) (hy : ∀ b ∈ R, ContDiffAt ℝ 1 Y b)
    (ht : ∀ b ∈ R, LinearMap.trace ℝ D (fderiv ℝ Y b).toLinearMap = T b)
    (hs : ∀ b ∈ R, b ∉ C → f b = 0 ∨ Y =ᶠ[𝓝 b] fun _ => 0) :
    IntegrableOn (fun b => f b * T b) R := by
  have hz (b) (hb : b ∈ R) (hn : b ∉ C) : f b * T b = 0 := by
    rcases hs b hb hn with h | h
    · rw [h, zero_mul]
    rw [← ht b hb, h.fderiv_eq, fderiv_const_apply,
      show (0 : D →L[ℝ] D).toLinearMap = 0 from rfl, _root_.map_zero, mul_zero]
  let L : (D →L[ℝ] D) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ D).comp (ContinuousLinearMap.coeLM ℝ)
  have hh : ContinuousOn (fun x => f x * T x) R := by
    intro b hb
    have hT : T =ᶠ[𝓝 b] L ∘ fderiv ℝ Y := by
      filter_upwards [hr.mem_nhds hb] with c h
      exact (ht c h).symm
    have hcont : ContinuousAt T b := (L.continuous_of_finiteDimensional.continuousAt.comp
      ((hy b hb).continuousAt_fderiv one_ne_zero)).congr hT.symm
    exact ((hf b hb).continuousAt.mul hcont).continuousWithinAt
  have hd (b) (hb : b ∈ R) : ContDiffAt ℝ 0 (fun x => f x * T x) b :=
    contDiffAt_zero.mpr ⟨R, hr.mem_nhds hb, hh⟩
  obtain ⟨he, hk, _⟩ := extend_zero hr hc hcr hz hd
  exact (integrable_indicator_iff hr.measurableSet).mp
    (he.continuous.integrable_of_hasCompactSupport hk)
end

private lemma parameter_green {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
    (f g : D → ℝ) (X Y : D → D) (T U : D → ℝ) {R C : Set D}
    (hr : IsOpen R) (hc : IsCompact C) (hcr : C ⊆ R)
    (hf : ∀ b ∈ R, ContDiffAt ℝ 1 f b) (hg : ∀ b ∈ R, ContDiffAt ℝ 1 g b)
    (hx : ∀ b ∈ R, ContDiffAt ℝ 1 X b) (hy : ∀ b ∈ R, ContDiffAt ℝ 1 Y b)
    (ht : ∀ b ∈ R, LinearMap.trace ℝ D (fderiv ℝ X b).toLinearMap = T b)
    (hu : ∀ b ∈ R, LinearMap.trace ℝ D (fderiv ℝ Y b).toLinearMap = U b)
    (he : ∀ b ∈ R, fderiv ℝ f b (Y b) = fderiv ℝ g b (X b))
    (hs : ∀ b ∈ R, b ∉ C → g b = 0) (hz : ∀ b ∈ R, b ∉ C → Y b = 0) :
    IntegrableOn (fun b => f b * U b) R ∧ IntegrableOn (fun b => g b * T b) R ∧
      (∫ b in R, f b * U b) = ∫ b in R, g b * T b := by
  have h₁ := green_integrable f Y U hr hc hcr hf hy hu
    (fun _ hb hn => Or.inr (zero_off hr hc hz hb hn))
  have h₂ := green_integrable g X T hr hc hcr hg hx ht
    (fun b hb hn => Or.inl (hs b hb hn))
  refine ⟨h₁, h₂, ?_⟩
  let Z := fun b => f b • Y b - g b • X b
  have hd (b) (hb : b ∈ R) : ContDiffAt ℝ 1 Z b :=
    ((hf b hb).smul (hy b hb)).sub ((hg b hb).smul (hx b hb))
  have hZ (b) (hb : b ∈ R) (hn : b ∉ C) : Z b = 0 := by
    simp [Z, hs b hb hn, hz b hb hn]
  have hdiv := chart_divergence hr hc hcr hZ hd
  apply sub_eq_zero.mp
  rw [← integral_sub h₁ h₂]
  refine Eq.trans (setIntegral_congr_fun hr.measurableSet ?_) hdiv
  intro b hb
  dsimp only [Z]
  rw [fderiv_fun_sub ((hf b hb).differentiableAt_one.fun_smul (hy b hb).differentiableAt_one)
    ((hg b hb).differentiableAt_one.fun_smul (hx b hb).differentiableAt_one)]
  rw [ContinuousLinearMap.toLinearMap_sub, _root_.map_sub,
    flux_trace f Y b (hf b hb).differentiableAt_one (hy b hb).differentiableAt_one,
    flux_trace g X b (hg b hb).differentiableAt_one (hx b hb).differentiableAt_one,
    he b hb, ht b hb, hu b hb, add_sub_add_right_eq_sub]

/-- Apply compact divergence to the antisymmetric flux. Vanishing
of the second composite forces its tangent field to vanish locally,
even when the ambient test has a nonzero normal derivative. -/
theorem native_disc_marking_integral : nativeDiscMarkingIntegralContract := by
  intro E _ _ _ S U x h
  let : MeasurableSpace E := borel E
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  obtain ⟨j, K, t, μ, v, hj, hK, hu, hx, ht, hf, ha, hm, ho, hl, O, W, G, P, hc, hs⟩ := h
  refine ⟨j, K, t, μ, v, hj, hK, hu, hx, ht, hf, ha, hm, ho, hl, O, W, G, P, hc, ?_⟩
  intro a
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hY, h₈⟩ := hs a
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hY, ?_, h₈⟩
  intro R J Q
  let A := fderiv ℝ (G a)
  have hG (b) (hb : b ∈ R) := (h₇ b hb.1).1.restrict_scalars ℝ
  have hr : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    exact inter_mem (h₂.mem_nhds hb.1) ((hG b hb).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds hb.2))
  refine ⟨hr, ?_⟩
  intro f g hF hH hsupport
  obtain ⟨C, hC, hcr, hcg⟩ := hsupport
  obtain ⟨X, hX⟩ := hY.2 f
  obtain ⟨Y, hY'⟩ := hY.2 g
  have hxf (b) (hb : b ∈ R) := hX b hb.1 (interior_subset hb.2) (hF b hb)
  have hyg (b) (hb : b ∈ R) := hY' b hb.1 (interior_subset hb.2) (hH b hb)
  have hj' (b) (hb : b ∈ R) : ContDiffAt ℝ 1 J b := (hY.1 b hb.1).1
  have hz (b) (hb : b ∈ R) (hn : b ∉ C) : (g ∘ G a) b = 0 :=
    Classical.byContradiction fun hne => hn (hcg b hb hne)
  refine parameter_green (f ∘ G a) (g ∘ G a) (fun b => J b • X b) (fun b => J b • Y b)
    (fun b => J b * nativeDiscPlaneTrace v f (G a b))
    (fun b => J b * nativeDiscPlaneTrace v g (G a b)) hr hC hcr
    (fun b hb => ((hF b hb).comp b (hG b hb)).of_le (by decide))
    (fun b hb => ((hH b hb).comp b (hG b hb)).of_le (by decide))
    (fun b hb => (hj' b hb).smul (hxf b hb).1) (fun b hb => (hj' b hb).smul (hyg b hb).1)
    (fun b hb => (hxf b hb).2.2) (fun b hb => (hyg b hb).2.2) ?_ hz ?_
  · intro b hb
    have hd := (hG b hb).differentiableAt (by decide)
    rw [fderiv_comp b ((hF b hb).differentiableAt (by decide)) hd,
      fderiv_comp b ((hH b hb).differentiableAt (by decide)) hd,
      _root_.map_smul, _root_.map_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← (hxf b hb).2.1, ← (hyg b hb).2.1, real_inner_comm]
  intro b hb hn
  have he := (zero_off hr hC hz hb hn).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp b ((hH b hb).differentiableAt (by decide))
    ((hG b hb).differentiableAt (by decide)), fderiv_const_apply] at he
  have hzero : A b (Y b) = 0 := by
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    exact ((hyg b hb).2.1 (Y b)).trans (DFunLike.congr_fun he _)
  have hi : Function.Injective (A b) := by
    unfold A
    rw [((h₇ b hb.1).1.differentiableAt (by decide)).fderiv_restrictScalars ℝ]
    exact (h₇ b hb.1).2.2.1
  rw [hi (hzero.trans (_root_.map_zero _).symm), smul_zero]

end DifferentialGeometry.PDE.RicciFlow
end
