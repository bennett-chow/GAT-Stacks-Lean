import IndexTheory.Index.OrderedWordNorm

/-!
# Vanishing of L2 limits of ordered jets

If smooth compactly supported functions `f n` tend to zero in `L²` and the actual ordered
derivatives `orderedPartial j w (f n)` form an `L²` Cauchy sequence, then these ordered
derivatives also tend to zero in `L²`. The proof identifies the `L²` limit weakly: pairing with
a test function and integrating by parts `j` times moves every derivative onto the test function.
-/

noncomputable section
namespace IndexTheory.Index.WeakJetVanishing
open MeasureTheory Filter Topology
open IndexTheory.Index.OrderedWordNorm
open scoped ContDiff ENNReal InnerProductSpace

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

section Adjoint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One directional integration by parts against a smooth compactly supported scalar weight,
for a smooth compactly supported vector function. -/
theorem integral_smul_fderiv_eq_neg {ψ : E → ℝ} {f : E → F} (hψ : ContDiff ℝ ∞ ψ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (v : E) :
    ∫ x, ψ x • fderiv ℝ f x v = - ∫ x, fderiv ℝ ψ x v • f x := by
  have hψ' : Continuous fun x => fderiv ℝ ψ x v :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hf' : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable ?_ ?_ ?_
    (fun x _ => (hψ.differentiable (by simp)) x) (fun x _ => (hf.differentiable (by simp)) x)
  · exact (hψ'.smul hf.continuous).integrable_of_hasCompactSupport hfc.smul_left
  · exact (hψ.continuous.smul hf').integrable_of_hasCompactSupport
      (hfc.fderiv_apply ℝ v).smul_left
  · exact (hψ.continuous.smul hf.continuous).integrable_of_hasCompactSupport hfc.smul_left

/-- Iterated integration by parts: pairing an ordered word with a fixed test function equals
pairing the undifferentiated function with a smooth compactly supported adjoint test function,
which depends only on the word and the test function. -/
theorem exists_orderedPartial_adjoint : ∀ (j : ℕ) (α : Fin j → Fin d) {φ : E → ℝ},
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      ∀ f : E → F, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∫ x, φ x • orderedPartial j α f x = ∫ x, ψ x • f x := by
  intro j
  induction j with
  | zero => intro α φ hφ hφc; exact ⟨φ, hφ, hφc, fun _ _ _ => rfl⟩
  | succ j ih =>
    intro α φ hφ hφc
    obtain ⟨ψ, hψ, hψc, hψe⟩ := ih (fun i : Fin j => α i.succ) hφ hφc
    refine ⟨fun x => -fderiv ℝ ψ x (EuclideanSpace.single (α 0) 1), ?_, ?_, ?_⟩
    · exact ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).neg
    · exact (hψc.fderiv_apply ℝ _).comp_left neg_zero
    · intro f hf hfc
      have hf' : ContDiff ℝ ∞ (fun x => fderiv ℝ f x (EuclideanSpace.single (α 0) 1)) :=
        (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      change ∫ x, φ x • orderedPartial j (fun i : Fin j => α i.succ)
        (fun x => fderiv ℝ f x (EuclideanSpace.single (α 0) 1)) x = _
      rw [hψe _ hf' (hfc.fderiv_apply ℝ _), integral_smul_fderiv_eq_neg hψ hf hfc,
        ← integral_neg]
      simp only [neg_smul]

end Adjoint

section Limit

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- A smooth compactly supported scalar test function times a fixed vector is in `L²`. -/
theorem memLp_smul_const {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (c : F) :
    MemLp (fun x => φ x • c) 2 volume :=
  (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hφc.smul_right

/-- Pairing an `L²` class with a test function times a fixed vector computes the inner product
of that vector with the weighted integral of the class. -/
theorem inner_toLp_smul_const {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (c : F) (g : Lp F 2 (volume : Measure E)) :
    ⟪(memLp_smul_const hφ hφc c).toLp (fun x => φ x • c), g⟫_ℝ =
      ⟪c, ∫ x, φ x • g x⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, ← integral_inner
    (((Lp.memLp g).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc)]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_smul_const hφ hφc c).coeFn_toLp] with x hx
  rw [hx, real_inner_smul_left, real_inner_smul_right]

/-- An `L²` class orthogonal to every test function times every vector vanishes. -/
theorem eq_zero_of_inner_test_eq_zero (g : Lp F 2 (volume : Measure E))
    (h : ∀ φ : E → ℝ, ∀ (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (c : F),
      ⟪(memLp_smul_const hφ hφc c).toLp (fun x => φ x • c), g⟫_ℝ = 0) :
    g = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hg := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp g).locallyIntegrable (by norm_num)) fun φ hφ hφc => by
      have hc := h φ hφ hφc (∫ x, φ x • g x)
      rwa [inner_toLp_smul_const, inner_self_eq_zero] at hc
  filter_upwards [hg] with x hx
  simpa using hx

/-- If the `L²` classes of the ordered jets of `f n` converge to `g` while `f n → 0` in `L²`,
then the limit `g` is zero. -/
theorem limit_eq_zero_of_tendsto (f : ℕ → E → F) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hc : ∀ n, HasCompactSupport (f n))
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 volume) atTop (𝓝 0))
    (j : ℕ) (w : Fin j → Fin d) (g : Lp F 2 (volume : Measure E))
    (hg : Tendsto (fun n => (memLp_orderedPartial j w (hf n) (hc n)).toLp
      (orderedPartial j w (f n))) atTop (𝓝 g)) :
    g = 0 := by
  have hm (n : ℕ) : MemLp (f n) 2 volume := (hf n).continuous.memLp_of_hasCompactSupport (hc n)
  have hf0 : Tendsto (fun n => (hm n).toLp (f n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [Lp.norm_toLp]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
  refine eq_zero_of_inner_test_eq_zero g fun φ hφ hφc c => ?_
  obtain ⟨ψ, hψ, hψc, hψe⟩ := exists_orderedPartial_adjoint (F := F) j w hφ hφc
  have hlim := (tendsto_const_nhds (x := (memLp_smul_const hφ hφc c).toLp
    (fun x => φ x • c))).inner (𝕜 := ℝ) hg
  have hlim' := (tendsto_const_nhds (x := (memLp_smul_const hψ hψc c).toLp
    (fun x => ψ x • c))).inner (𝕜 := ℝ) hf0
  rw [inner_zero_right] at hlim'
  refine tendsto_nhds_unique (hlim.congr fun n => ?_) hlim'
  have h1 : ∫ x, φ x • ((memLp_orderedPartial j w (hf n) (hc n)).toLp
      (orderedPartial j w (f n))) x = ∫ x, φ x • orderedPartial j w (f n) x :=
    integral_congr_ae (by
      filter_upwards [(memLp_orderedPartial j w (hf n) (hc n)).coeFn_toLp] with x hx
      rw [hx])
  have h2 : ∫ x, ψ x • ((hm n).toLp (f n)) x = ∫ x, ψ x • f n x :=
    integral_congr_ae (by
      filter_upwards [(hm n).coeFn_toLp] with x hx
      rw [hx])
  rw [inner_toLp_smul_const hφ hφc, inner_toLp_smul_const hψ hψc, h1, h2, hψe _ (hf n) (hc n)]

/-- **Weak jet vanishing, vector version.** For smooth compactly supported functions with
values in a real Hilbert space, `L²` convergence of `f n` to zero and the `L²` Cauchy property of
an ordered jet force that ordered jet to converge to zero in `L²`. -/
theorem tendsto_orderedPartial_eLpNorm_zero_of_innerProductSpace (f : ℕ → E → F)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (h0 : Tendsto (fun n => eLpNorm (f n) 2 volume) atTop (𝓝 0))
    (j : ℕ) (w : Fin j → Fin d)
    (hC : CauchySeq (fun n => (memLp_orderedPartial j w (hf n) (hc n)).toLp
      (orderedPartial j w (f n)))) :
    Tendsto (fun n => eLpNorm (orderedPartial j w (f n)) 2 volume) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  obtain rfl := limit_eq_zero_of_tendsto f hf hc h0 j w g hg
  have h1 := (continuous_enorm.tendsto (0 : Lp F 2 (volume : Measure E))).comp hg
  rw [enorm_zero] at h1
  refine Tendsto.congr (fun n => ?_) h1
  exact Lp.enorm_toLp _

end Limit

/-- **Weak jet vanishing.** If smooth compactly supported real functions `f n` tend to zero in
`L²` and an actual ordered derivative word of them is `L²` Cauchy, then that ordered derivative
tends to zero in `L²`. -/
theorem tendsto_orderedPartial_eLpNorm_zero {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hc : ∀ n, HasCompactSupport (f n))
    (h0 : Filter.Tendsto (fun n => eLpNorm (f n) 2 volume) Filter.atTop (nhds 0))
    (j : ℕ) (w : Fin j → Fin d)
    (hC : CauchySeq (fun n =>
      (memLp_orderedPartial j w (hf n) (hc n)).toLp (orderedPartial j w (f n)))) :
    Filter.Tendsto (fun n => eLpNorm (orderedPartial j w (f n)) 2 volume) Filter.atTop (nhds 0) :=
  tendsto_orderedPartial_eLpNorm_zero_of_innerProductSpace f hf hc h0 j w hC

end IndexTheory.Index.WeakJetVanishing

#lint- only unusedArguments simpNF checkType synTaut
