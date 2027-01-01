/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameWeakRegularity
import RicciFlow.Analysis.Sobolev.SmoothRepresentative

/-!
# Actual smooth differential forms from weak Hodge solutions

All-order regularity of the actual measured coefficients reconstructs a smooth
form in the original geometric L2 class, using the exact reciprocal-factorial
coframe synthesis. For a full or constrained weak Hodge solution with smooth
forcing, the proved Sobolev bootstrap supplies these all-order coefficients.
Injectivity of the actual H1 value map then identifies the smooth form with
the original weak solution in H1, not only in measured L2.

There is no inner-product assumption on the manifold model and no assumed
smoothness of the unknown. The full and constrained results retain positive
form degree and positive dimension. No estimate uniform under collapse is
claimed by this qualitative smoothness theorem.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Analysis.Laplacian Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

private theorem l2_reconstruction {k : ℕ} (u : FormL2 g k) :
    (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
      scalarMultiplyL2 g (coefficientRepresenter g X k v)
        ((zeroFormL2LpEquiv g).symm (coefficientValueLp g X hframe horth k v u)) = u := by
  let R : FormL2 g k →L[ℝ] FormL2 g k := (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
    (scalarMultiplyL2 g (coefficientRepresenter g X k v)).comp
      ((zeroFormL2LpEquiv g).symm.toLinearIsometry.toContinuousLinearMap.comp
        (coefficientValueLp g X hframe horth k v))
  suffices R u = u by
    simpa only [R, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] using this
  refine (toFormL2_denseRange g k).induction ?_ (isClosed_eq R.continuous continuous_id) u
  rintro _ ⟨α, rfl⟩
  simp only [R, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  change (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
    scalarMultiplyL2 g (coefficientRepresenter g X k v)
      ((zeroFormL2LpEquiv g).symm
        (coefficientValueLp g X hframe horth k v (toFormL2 g k α))) = _
  have hc (v : Fin k → ι) :
      (zeroFormL2LpEquiv g).symm
        (coefficientValueLp g X hframe horth k v (toFormL2 g k α)) =
      toFormL2 g 0 (zeroFormLinearEquiv.symm (formCoefficient X α v)) := by
    rw [coefficientValueLp_smooth, ← zeroFormL2ToLp_smooth]
    exact (zeroFormL2LpEquiv g).symm_apply_apply _
  simp only [hc, scalarMultiplyL2_smooth, ← _root_.map_sum, ← map_smul]
  rw [sum_coefficients_coframe g X hframe horth]

/-- Actual all-order coefficients reconstruct a smooth form in the original geometric L2 class. -/
theorem exists_smooth_form_of_coefficient_all_orders [NeZero (Module.finrank ℝ E)]
    {k : ℕ} (u : FormL2 g k)
    (hu : ∀ m : ℕ, ∀ v : Fin k → ι, MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth k v u : M → ℝ)) :
    ∃ α : DifferentialForm I M k, toFormL2 g k α = u := by
  classical
  have hf (v : Fin k → ι) : ∃ f : M → ℝ, And (ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
      (f =ᵐ[riemannianVolumeMeasure I M g] coefficientValueLp g X hframe horth k v u) :=
    exists_smooth_representative_of_all_even_orders g
      (Lp.stronglyMeasurable _).measurable (fun m => hu (2 * m) v)
  choose f hs hae using hf
  let φ (v : Fin k → ι) : C^∞⟮I, M; ℝ⟯ := ⟨f v, hs v⟩
  let α : DifferentialForm I M k := (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
    scalarMultiply (φ v) (coefficientRepresenter g X k v)
  have hclass (v : Fin k → ι) :
      (zeroFormL2LpEquiv g).symm (coefficientValueLp g X hframe horth k v u) =
        toFormL2 g 0 (zeroFormLinearEquiv.symm (φ v)) := by
    apply (zeroFormL2LpEquiv g).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change coefficientValueLp g X hframe horth k v u =
      zeroFormL2ToLp g (toFormL2 g 0 (zeroFormLinearEquiv.symm (φ v)))
    apply Lp.ext
    have hz := zeroFormL2ToLp_smooth_ae g (zeroFormLinearEquiv.symm (φ v))
    simpa only [LinearEquiv.apply_symm_apply] using (hae v).symm.trans hz.symm
  refine ⟨α, ?_⟩
  rw [← l2_reconstruction g X hframe horth u]
  simp only [hclass, scalarMultiplyL2_smooth, α, map_smul, _root_.map_sum]

private theorem smooth_coefficient_mem {k m : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) :
    MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth k v (toFormL2 g k α) : M → ℝ) := by
  have he : (coefficientValueLp g X hframe horth k v (toFormL2 g k α) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure I M g] formCoefficient X α v := by
    rw [coefficientValueLp_smooth, ← zeroFormL2ToLp_smooth]
    simpa only [LinearEquiv.apply_symm_apply] using
      zeroFormL2ToLp_smooth_ae g (zeroFormLinearEquiv.symm (formCoefficient X α v))
  apply (MemWkpChart_congr_chartPushed_ae (by norm_num) (fun a =>
    chartPushed_aeEq_of_ae_eq_riemannianMeasure g a (Lp.stronglyMeasurable _).measurable
      (formCoefficient X α v).contMDiff.continuous.measurable he)).mpr
  exact memWkpChart_of_contMDiff_k (by norm_num) m (formCoefficient X α v).contMDiff

variable [NeZero (Module.finrank ℝ E)]
  (D : CovariantDerivative I E (TangentSpace I))
  (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
  (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)

/-- Smooth actual forcing gives a genuinely smooth full weak Hodge solution in its H1 class. -/
theorem exists_smooth_form_of_hodge_weak {k : ℕ}
    (F : DifferentialForm I M (k + 1)) (u : FrameH1 g X (k + 1))
    (hu : ∀ β : DifferentialForm I M (k + 1),
      ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1) u,
        FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1)
          (toFrameH1 g X (k + 1) β)⟫_ℝ =
        ⟪toFormL2 g (k + 1) F, toFormL2 g (k + 1) β⟫_ℝ) :
    ∃ α : DifferentialForm I M (k + 1), toFrameH1 g X (k + 1) α = u := by
  obtain ⟨α, hα⟩ := exists_smooth_form_of_coefficient_all_orders g X hframe horth
    (FrameH1.value g X (k + 1) u) (fun m v =>
      ((coefficient_memWkpChart_add_two_of_hodge_weak g X hframe horth D hD ht hT
        (m := m) (toFormL2 g (k + 1) F) u
        (fun w => smooth_coefficient_mem g X hframe horth F w) hu v).1).le_of_le (by omega))
  refine ⟨α, FrameH1.value_injective g D X hframe horth hD ht hT (k + 1) ?_⟩
  simpa only [FrameH1.value_toFrameH1] using hα

/-- Smooth actual forcing gives a smooth constrained mean-zero weak Hodge solution. -/
theorem exists_smooth_form_of_meanZero_hodge_weak {k : ℕ}
    (F : DifferentialForm I M (k + 1)) (u : meanZeroFrameH1 g X hframe horth (k + 1))
    (hu : ∀ w : meanZeroFrameH1 g X hframe horth (k + 1),
      meanZeroHodgeBilinear g D X hframe horth hD ht hT (k + 1) u w =
        ⟪toFormL2 g (k + 1) F, FrameH1.value g X (k + 1) w⟫_ℝ) :
    ∃ α : DifferentialForm I M (k + 1), toFrameH1 g X (k + 1) α = u := by
  obtain ⟨α, hα⟩ := exists_smooth_form_of_coefficient_all_orders g X hframe horth
    (FrameH1.value g X (k + 1) u) (fun m v =>
      ((coefficient_memWkpChart_add_two_of_meanZero_hodge_weak g X hframe horth D hD ht hT
        (m := m) (toFormL2 g (k + 1) F) u
        (fun w => smooth_coefficient_mem g X hframe horth F w) hu v).1).le_of_le (by omega))
  refine ⟨α, FrameH1.value_injective g D X hframe horth hD ht hT (k + 1) ?_⟩
  simpa only [FrameH1.value_toFrameH1] using hα
end DifferentialGeometry.Geometry.Hodge.Frame
