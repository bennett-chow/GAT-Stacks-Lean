import DifferentialGeometry.Analysis.Sobolev.Euclidean.Density
import Mathlib.Tactic.Linter

noncomputable section
namespace IndexTheory.Index.OrderedWordNorm
open MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ContDiff ENNReal

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A finite ordered word of actual vector derivatives. The first index is
innermost; no permutation or mixed-derivative commutation occurs. -/
def orderedPartial : ∀ (j : ℕ), (Fin j → Fin d) → (E → F) → E → F
  | 0, _, f => f
  | j + 1, α, f => orderedPartial j (fun i : Fin j => α i.succ)
      (fun x => fderiv ℝ f x (EuclideanSpace.single (α 0) 1))

/-- Every finite actual ordered derivative of a smooth function is smooth. -/
theorem contDiff_orderedPartial : ∀ j (α : Fin j → Fin d) {f : E → F},
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ (orderedPartial j α f) := by
  intro j
  induction j with
  | zero => intro α f hf; exact hf
  | succ j ih =>
    intro α f hf
    exact ih _ ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

/-- Differentiating in fixed directions never enlarges the compact support. -/
theorem hasCompactSupport_orderedPartial : ∀ j (α : Fin j → Fin d) {f : E → F},
    HasCompactSupport f → HasCompactSupport (orderedPartial j α f) := by
  intro j
  induction j with
  | zero => intro α f hf; exact hf
  | succ j ih =>
    intro α f hf
    exact ih _ (hf.fderiv_apply ℝ (EuclideanSpace.single (α 0) 1))

/-- Actual smooth compact ordered derivatives belong to ordinary Euclidean L2. -/
theorem memLp_orderedPartial (j : ℕ) (α : Fin j → Fin d) {f : E → F}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemLp (orderedPartial j α f) 2 volume :=
  (contDiff_orderedPartial j α hf).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_orderedPartial j α hc)

/-- A fixed real continuous linear functional commutes with the actual ordered
word, in exactly the order used by the pinned scalar weak Sobolev definition. -/
theorem classicalPartial_comp (L : F →L[ℝ] ℝ) :
    ∀ j (α : Fin j → Fin d) {f : E → F}, ContDiff ℝ ∞ f →
      iterClassicalPartial j α (fun x => L (f x)) =
        fun x => L (orderedPartial j α f x) := by
  intro j
  induction j with
  | zero => intro α f hf; rfl
  | succ j ih =>
    intro α f hf
    rw [iterClassicalPartial_succ]
    have hd : (fun x => fderiv ℝ (fun y => L (f y)) x (EuclideanSpace.single (α 0) 1)) =
        fun x => L (fderiv ℝ f x (EuclideanSpace.single (α 0) 1)) := by
      funext x
      exact congrArg (fun T => T (EuclideanSpace.single (α 0) 1))
        ((L.hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt).fderiv)
    rw [hd]
    exact ih _ ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

/-- The chosen scalar weak word agrees AE with the fixed projection of the
same actual vector word. Smooth compactness produces the weak membership. -/
theorem weakPartial_comp_ae (L : F →L[ℝ] ℝ) (j : ℕ) (α : Fin j → Fin d)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    iterWeakPartial 2 j α (fun x => L (f x)) univ =ᵐ[volume]
      fun x => L (orderedPartial j α f x) := by
  have h := iterWeakPartial_smooth_ae_eq_iterClassicalPartial (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    isOpen_univ j α (L.contDiff.comp hf) (hc.comp_left L.map_zero) (subset_univ _)
  simp only [Measure.restrict_univ, Function.comp_def] at h
  rw [classicalPartial_comp L j α hf] at h
  exact h

/-- The scalar weak-word L2 norm is controlled by the ordinary vector-word L2
norm and the fixed functional norm, with no choice depending on the function. -/
theorem weakPartial_comp_eLpNorm_le (L : F →L[ℝ] ℝ) (j : ℕ) (α : Fin j → Fin d)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    eLpNorm (iterWeakPartial 2 j α (fun x => L (f x)) univ) 2 volume ≤
      ENNReal.ofReal ‖L‖ * eLpNorm (orderedPartial j α f) 2 volume := by
  rw [eLpNorm_congr_ae (weakPartial_comp_ae L j α hf hc)]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (L.continuous.comp_aestronglyMeasurable (memLp_orderedPartial j α hf hc).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => L.le_opNorm _) 2

/-- The finite ordinary-L2 ordered-jet sum, on the same vector-valued function. -/
def orderedJetNorm (k : ℕ) (f : E → F) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ∑ α : Fin j → Fin d, eLpNorm (orderedPartial j α f) 2 volume

/-- The actual scalar weak Sobolev norm is bounded by the finite vector-jet sum.
This is a smooth-input bridge, not a reverse maximal-domain characterization. -/
theorem weakSobolev_comp_le (L : F →L[ℝ] ℝ) (k : ℕ)
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemWkp k 2 (fun x => L (f x)) univ ∧
    iteratedWeakSobolevNorm k 2 (fun x => L (f x)) univ ≤
      ENNReal.ofReal ‖L‖ * orderedJetNorm k f := by
  refine ⟨MemWkp_of_smooth_compactSupport isOpen_univ (L.contDiff.comp hf)
    (hc.comp_left L.map_zero) (subset_univ _) (by norm_num) k, ?_⟩
  simp only [iteratedWeakSobolevNorm, orderedJetNorm, Measure.restrict_univ,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro α _
  exact weakPartial_comp_eLpNorm_le L j α hf hc


/-- The fourth word is the literal inner-first, outer-last derivative used by
original fourth-jet coordinates. This is definitional, without Schwarz symmetry. -/
theorem orderedPartial_four (α : Fin 4 → Fin d) (f : E → F) :
    orderedPartial 4 α f = fun x => fderiv ℝ (fun y => fderiv ℝ
      (fun z => fderiv ℝ (fun w => fderiv ℝ f w (EuclideanSpace.single (α 0) 1))
        z (EuclideanSpace.single (α 1) 1)) y (EuclideanSpace.single (α 2) 1))
      x (EuclideanSpace.single (α 3) 1) := rfl

/-- The inherited complex Euclidean norm is controlled by the finite real and
imaginary coordinate norms. No alternative norm on the fiber is introduced. -/
theorem complex_norm_le_sum_real_imag {m : ℕ} (z : EuclideanSpace ℂ (Fin m)) :
    ‖z‖ ≤ (∑ r, ‖(z r).re‖) + ∑ r, ‖(z r).im‖ := by
  have hz : z = ∑ r, z r • EuclideanSpace.single r (1 : ℂ) := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin m) ℂ).sum_repr z).symm
  calc
    ‖z‖ = ‖∑ r, z r • EuclideanSpace.single r (1 : ℂ)‖ := congrArg norm hz
    _ ≤ ∑ r, ‖z r • EuclideanSpace.single r (1 : ℂ)‖ := norm_sum_le _ _
    _ = ∑ r, ‖z r‖ := by simp only [norm_smul, PiLp.norm_single, norm_one, mul_one]
    _ ≤ ∑ r, (‖(z r).re‖ + ‖(z r).im‖) := Finset.sum_le_sum fun r _ =>
      Complex.norm_le_abs_re_add_abs_im _
    _ = _ := Finset.sum_add_distrib

/-- The ordinary complex-vector L2 seminorm is bounded by the finite real and
imaginary coordinate L2 seminorms on the same function. -/
theorem eLpNorm_complex_le_sum_real_imag {m : ℕ} {f : E → EuclideanSpace ℂ (Fin m)}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume ≤ (∑ r, eLpNorm (fun x => (f x r).re) 2 volume) +
      ∑ r, eLpNorm (fun x => (f x r).im) 2 volume := by
  have hr (r : Fin m) : AEStronglyMeasurable (fun x => (f x r).re) volume :=
    (Complex.reCLM.comp ((EuclideanSpace.proj r).restrictScalars ℝ)).continuous.comp_aestronglyMeasurable hf
  have hi (r : Fin m) : AEStronglyMeasurable (fun x => (f x r).im) volume :=
    (Complex.imCLM.comp ((EuclideanSpace.proj r).restrictScalars ℝ)).continuous.comp_aestronglyMeasurable hf
  calc
    _ ≤ eLpNorm (fun x => (∑ r, ‖(f x r).re‖) + ∑ r, ‖(f x r).im‖) 2 volume :=
      eLpNorm_mono_real hf fun x => complex_norm_le_sum_real_imag (f x)
    _ ≤ eLpNorm (fun x => ∑ r, ‖(f x r).re‖) 2 volume +
        eLpNorm (fun x => ∑ r, ‖(f x r).im‖) 2 volume := eLpNorm_add_le (by norm_num)
    _ ≤ (∑ r, eLpNorm (fun x => ‖(f x r).re‖) 2 volume) +
        ∑ r, eLpNorm (fun x => ‖(f x r).im‖) 2 volume := by
      apply add_le_add
      · simpa only [Finset.sum_fn] using
          (eLpNorm_sum_le (μ := (volume : Measure E)) (p := 2)
            (f := fun r : Fin m => fun x => ‖(f x r).re‖) (s := Finset.univ) (by norm_num))
      · simpa only [Finset.sum_fn] using
          (eLpNorm_sum_le (μ := (volume : Measure E)) (p := 2)
            (f := fun r : Fin m => fun x => ‖(f x r).im‖) (s := Finset.univ) (by norm_num))
    _ = _ := by simp_rw [eLpNorm_norm _ (hr _), eLpNorm_norm _ (hi _)]

/-- Conversely each genuine ordered complex-vector jet is bounded by the
chosen scalar weak jets in the identical word order. -/
theorem orderedPartial_eLpNorm_le_weak_components {m : ℕ} (j : ℕ) (α : Fin j → Fin d)
    {f : E → EuclideanSpace ℂ (Fin m)} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    eLpNorm (orderedPartial j α f) 2 volume ≤
      (∑ r, eLpNorm (iterWeakPartial 2 j α (fun x => (f x r).re) univ) 2 volume) +
      ∑ r, eLpNorm (iterWeakPartial 2 j α (fun x => (f x r).im) univ) 2 volume := by
  have hr (r : Fin m) := weakPartial_comp_ae
    (Complex.reCLM.comp ((EuclideanSpace.proj r).restrictScalars ℝ)) j α hf hc
  have hi (r : Fin m) := weakPartial_comp_ae
    (Complex.imCLM.comp ((EuclideanSpace.proj r).restrictScalars ℝ)) j α hf hc
  convert eLpNorm_complex_le_sum_real_imag (memLp_orderedPartial j α hf hc).aestronglyMeasurable using 1
  congr 1
  · apply Finset.sum_congr rfl
    intro r _
    exact eLpNorm_congr_ae (hr r)
  · apply Finset.sum_congr rfl
    intro r _
    exact eLpNorm_congr_ae (hi r)


/-- The reverse finite-sum bound uses all real and imaginary components of the
same smooth compact complex-vector function. -/
theorem orderedJetNorm_le_weakSobolev_components {m : ℕ} (k : ℕ)
    {f : E → EuclideanSpace ℂ (Fin m)} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    orderedJetNorm k f ≤
      (∑ r, iteratedWeakSobolevNorm k 2 (fun x => (f x r).re) univ) +
      ∑ r, iteratedWeakSobolevNorm k 2 (fun x => (f x r).im) univ := by
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), ∑ α : Fin j → Fin d,
        ((∑ r, eLpNorm (iterWeakPartial 2 j α (fun x => (f x r).re) univ) 2 volume) +
        ∑ r, eLpNorm (iterWeakPartial 2 j α (fun x => (f x r).im) univ) 2 volume) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro α _
      exact orderedPartial_eLpNorm_le_weak_components j α hf hc
    _ = _ := by
      simp only [iteratedWeakSobolevNorm, Measure.restrict_univ, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]

end IndexTheory.Index.OrderedWordNorm
#lint- only unusedArguments simpNF synTaut
