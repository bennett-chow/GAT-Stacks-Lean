import IndexTheory.Index.HermitianSectionL2Overlap
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RealCoefficientL2
open MeasureTheory Filter Set
open scoped Topology
/-! Real-scalar counterpart of the canonical complex L2 field multiplier.
Needed for actual real/imaginary extraction from the original C4/C6 carriers.
The same ordinary Lp norm, measure and almost-everywhere representatives remain. -/
section Multiplier
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
  (B : ℝ) (hB : ∀ᵐ x ∂μ, ‖A x‖ ≤ B)

include hA hB in
/-- A measurable uniformly bounded field acts on actual L2 classes. -/
lemma multiplier_memLp (f : Lp E 2 μ) : MemLp (fun x => A x (f x)) 2 μ := by
  apply (Lp.memLp f).of_le_mul
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.prodMk (Lp.aestronglyMeasurable f))
  · filter_upwards [hB] with x hx
    exact (A x).le_opNorm (f x) |>.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Multiplication by the supplied actual operator field, as a real-linear map. -/
def multiplier : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ where
  toFun f := (multiplier_memLp A hA B hB f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(multiplier_memLp A hA B hB (f + g)).coeFn_toLp,
      (multiplier_memLp A hA B hB f).coeFn_toLp,
      (multiplier_memLp A hA B hB g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((multiplier_memLp A hA B hB f).toLp _)
        ((multiplier_memLp A hA B hB g).toLp _)] with x hfg hf hg hsum hresult
    rw [hresult, Pi.add_apply, hfg, hf, hg, hsum, Pi.add_apply, map_add]
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [(multiplier_memLp A hA B hB (z • f)).coeFn_toLp,
      (multiplier_memLp A hA B hB f).coeFn_toLp,
      Lp.coeFn_smul z f,
      Lp.coeFn_smul z ((multiplier_memLp A hA B hB f).toLp _)] with x hzf hf hsmul hresult
    simp only [RingHom.id_apply]
    rw [hresult, Pi.smul_apply, hzf, hf, hsmul, Pi.smul_apply, map_smul]

/-- The operator-field bound gives the corresponding actual L2 bound. -/
lemma multiplier_norm_le (f : Lp E 2 μ) : ‖multiplier A hA B hB f‖ ≤ B * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(multiplier_memLp A hA B hB f).coeFn_toLp, hB] with x hx hbx
  change ‖((multiplier_memLp A hA B hB f).toLp _) x‖ ≤ _
  rw [hx]
  exact (A x).le_opNorm (f x) |>.trans (mul_le_mul_of_nonneg_right hbx (norm_nonneg _))

/-- The bounded field multiplier on ordinary L2, with continuity proved. -/
def multiplierCLM : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  (multiplier A hA B hB).mkContinuous B (multiplier_norm_le A hA B hB)

/-- The multiplier has its expected almost-everywhere representative. -/
lemma multiplierCLM_ae (f : Lp E 2 μ) :
    multiplierCLM A hA B hB f =ᵐ[μ] (fun x => A x (f x)) :=
  (multiplier_memLp A hA B hB f).coeFn_toLp

end Multiplier

section Compact
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (μ : Measure X) (A : X → V →L[ℝ] W)
  (hA : Continuous A) (hc : HasCompactSupport A)
/-- Compact continuous coefficients construct their own uniform bound. -/
def compactMultiplier : Lp V 2 μ →L[ℝ] Lp W 2 μ :=
  multiplierCLM A hA.aestronglyMeasurable
    (hc.exists_bound_of_continuous hA).choose
    (Eventually.of_forall (hc.exists_bound_of_continuous hA).choose_spec)

/-- The constructed compact coefficient operator has the exact AE action. -/
theorem compactMultiplier_ae (u : Lp V 2 μ) :
    compactMultiplier μ A hA hc u =ᵐ[μ] (fun x => A x (u x)) :=
  multiplierCLM_ae A hA.aestronglyMeasurable _ _ u
end Compact
end IndexTheory.Index.RealCoefficientL2
#print axioms IndexTheory.Index.RealCoefficientL2.compactMultiplier_ae
#lint- only unusedArguments simpNF synTaut
